#!/usr/bin/env python3
# Copyright (c) 2026 Benjamin Stanley Frohman. Licensed under the Apache License, Version 2.0.
"""Build, audit, replay and package the machine-written kernel certificate."""
import hashlib, json, os, pathlib, re, shutil, subprocess, sys, tempfile, tomllib, datetime
from pathlib import Path

ROOT = Path.cwd()
OUT = Path(os.environ.get("CERT_OUT", "cert-out")).resolve()
LIB = ".lake/build/lib/lean"
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
CHECKER_SHA = "0531c5e62c6bbc21af6c8b4adc2a16d201bf8b65"
L4L_SHA = "4faf51403bc4cb35cf6666d91fc9c938ae46d3aa"
GATE_SHA = "9e9c2c7ca3d7e25983e8029137b197efecb66e1beb144a1b285c7a46bd3ca523"

def fail(msg):
    print("FAIL: " + msg, flush=True)
    raise SystemExit(1)

def sha(p):
    h = hashlib.sha256()
    with open(p, "rb") as f:
        for b in iter(lambda: f.read(1024 * 1024), b""):
            h.update(b)
    return h.hexdigest()

def capture(args, cwd=None, check=True):
    r = subprocess.run([str(a) for a in args], cwd=cwd or ROOT, text=True,
                       stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    if check and r.returncode:
        print(r.stdout + r.stderr, flush=True)
        fail(f"command failed ({r.returncode}): {' '.join(map(str,args))}")
    return r.stdout

def run(args, log, cwd=None, env=None):
    OUT.mkdir(parents=True, exist_ok=True)
    args = [str(a) for a in args]
    with open(OUT / log, "a", encoding="utf-8") as f:
        f.write("$ " + " ".join(args) + "\n")
        f.flush()
        p = subprocess.Popen(args, cwd=cwd or ROOT, env=env, stdout=subprocess.PIPE,
                             stderr=subprocess.STDOUT, text=True, errors="replace")
        for line in p.stdout:
            f.write(line); f.flush()
            print(line, end="", flush=True)
        rc = p.wait()
        f.write(f"exit code: {rc}\n")
    if rc:
        fail(f"command failed ({rc}): {' '.join(args)}; see {log}")

def tracked():
    raw = subprocess.check_output(["git", "ls-files", "-z"], cwd=ROOT)
    return sorted(x.decode() for x in raw.split(b"\0") if x)

def sources():
    result = {}
    for f in tracked():
        if f.endswith(".lean"):
            result[f[:-5].replace("/", ".")] = Path(f)
    if not result:
        fail("no tracked Lean files")
    return result

def modules():
    p = OUT / "built-modules.txt"
    if not p.is_file():
        fail("missing built-modules.txt")
    ms = [x for x in p.read_text().splitlines() if x]
    if not ms:
        fail("empty built-module list")
    return ms

def olean(m):
    return ROOT / LIB / (m.replace(".", "/") + ".olean")

def record():
    OUT.mkdir(parents=True, exist_ok=True)
    commit = capture(["git", "rev-parse", "HEAD"]).strip()
    data = {
        "repository": os.environ.get("GITHUB_REPOSITORY", "local"),
        "commit": commit,
        "git_tree": capture(["git", "rev-parse", "HEAD^{tree}"]).strip(),
        "github_sha": os.environ.get("GITHUB_SHA"),
        "github_event": os.environ.get("GITHUB_EVENT_NAME"),
        "run_id": os.environ.get("GITHUB_RUN_ID"),
        "run_attempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
        "job": os.environ.get("GITHUB_JOB"),
        "generated_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "lean_toolchain": (ROOT / "lean-toolchain").read_text().strip(),
        "lean_version": capture(["lean", "--version"]).strip(),
        "lake_version": capture(["lake", "--version"]).strip(),
        "sha256": {f: sha(ROOT / f) for f in ["lean-toolchain", "lake-manifest.json", "lakefile.toml"]},
    }
    expected = os.environ.get("EXPECTED_COMMIT")
    if expected and commit != expected:
        fail(f"checked out {commit}, expected {expected}")
    if data["lean_toolchain"] != "leanprover/lean4:v4.22.0":
        fail("the pinned checker commits are configured for leanprover/lean4:v4.22.0")
    if sha(Path(__file__).with_name("lean_replay_coverage.py")) != GATE_SHA:
        fail("coverage gate checksum mismatch")
    (OUT / "environment.json").write_text(json.dumps(data, indent=2) + "\n")
    (OUT / "commit.txt").write_text(commit + "\n")
    for f in ["lean-toolchain", "lake-manifest.json", "lakefile.toml"]:
        shutil.copyfile(ROOT / f, OUT / f)
    (OUT / "environment-inputs.sha256").write_text(
        "".join(f"{v}  {k}\n" for k, v in data["sha256"].items()))
    print(json.dumps(data, indent=2))

def strip_comments(s):
    """Remove nested comments, preserving strings and newlines."""
    out = []; i = 0; depth = 0
    while i < len(s):
        if depth:
            if s.startswith("/-", i):
                depth += 1; out.extend("  "); i += 2
            elif s.startswith("-/", i):
                depth -= 1; out.extend("  "); i += 2
            else:
                out.append("\n" if s[i] == "\n" else " "); i += 1
        elif s.startswith("/-", i):
            depth = 1; out.extend("  "); i += 2
        elif s.startswith("--", i):
            while i < len(s) and s[i] != "\n":
                out.append(" "); i += 1
        elif s[i] == '"':
            out.append(s[i]); i += 1
            while i < len(s):
                out.append(s[i])
                if s[i] == "\\" and i + 1 < len(s):
                    out.append(s[i + 1]); i += 2; continue
                if s[i] == '"':
                    i += 1; break
                i += 1
        else:
            out.append(s[i]); i += 1
    return "".join(out)

def scan():
    OUT.mkdir(parents=True, exist_ok=True)
    pat = re.compile(
        r"\b(sorry|admit|native_decide|sorryAx|axiom|unsafe|partial|implemented_by|extern)\b"
        r"|skipKernelTC|ofReduceBool|ofReduceNat|trustCompiler|Lean\.ofReduce")
    hits = []
    src = sources()
    for m, f in src.items():
        text = strip_comments((ROOT / f).read_text(encoding="utf-8"))
        for n, line in enumerate(text.splitlines(), 1):
            if pat.search(line):
                hits.append(f"{f}:{n}: {(ROOT / f).read_text(encoding='utf-8').splitlines()[n-1].strip()}")
    for log in [OUT / "build.log"]:
        if log.exists():
            for line in log.read_text(errors="replace").splitlines():
                if re.search(r"declaration uses .sorry.|sorryAx", line):
                    hits.append(f"build.log: {line}")
    msg = "\n".join(hits) if hits else f"PASS: 0 forbidden tokens in {len(src)} tracked Lean files"
    (OUT / "sorry-scan.log").write_text(msg + "\n")
    print(msg)
    if hits:
        fail("forbidden Lean tokens found")

def build():
    OUT.mkdir(parents=True, exist_ok=True)
    run(["lake", "build"], "build.log")
    cfg = tomllib.loads((ROOT / "lakefile.toml").read_text())
    libs = []
    for lib in cfg.get("lean_lib", []):
        name = lib["name"]
        run(["lake", "build", name], "build.log")
        libs.extend(lib.get("roots", [name]))
        libs.append(name)
    src = sources()
    report = []
    for m, f in src.items():
        out = olean(m)
        if not out.is_file():
            in_lib = any(m == l or m.startswith(l + ".") for l in libs)
            if in_lib:
                # A declared library file must be a real Lake build target.
                run(["lake", "build", "+" + m], "build.log")
                kind = "Lake library module"
            else:
                # Standalone axiom-audit commands are executed and compiled here.
                out.parent.mkdir(parents=True, exist_ok=True)
                run(["lake", "env", "lean", "-o", str(out.relative_to(ROOT)), str(f)], "build.log")
                kind = "standalone audit module compiled with lake env lean"
        else:
            kind = "Lake build"
        if not out.is_file():
            fail(f"no compiled module for {f}")
        report.append(f"{m}: {kind}")
    built = sorted(
        str(p.relative_to(ROOT / LIB).with_suffix("")).replace("/", ".")
        for p in (ROOT / LIB).rglob("*.olean")
    )
    extra = sorted(set(built) - set(src))
    if extra:
        fail("compiled modules without tracked source: " + ", ".join(extra))
    (OUT / "built-modules.txt").write_text("\n".join(built) + "\n")
    (OUT / "module-build.log").write_text("\n".join(report) + "\n")
    print("\n".join(report))
    record_oleans()

def record_oleans():
    base = ROOT / LIB
    files = sorted(p for p in base.rglob("*") if p.is_file() and ".olean" in p.suffixes) if base.exists() else []
    (OUT / "oleans.sha256").write_text("".join(
        f"{sha(p)}  {p.relative_to(ROOT).as_posix()}\n" for p in files))

HEADER = """/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Generated by ci/certificate.py.
-/
import Lean
"""

def lean_name(m):
    return ".".join(x if x.isdigit() else x if all(c.isalnum() or c in "_'" for c in x) and x else "«" + x + "»" for x in m.split("."))

def audit():
    ms = modules()
    imports = "".join(f"import {lean_name(m)}\n" for m in ms)
    names = ", ".join("`" + lean_name(m) for m in ms)
    code = HEADER + imports + """
open Lean Elab Command

elab "#certificate_audit" : command => do
  let env ← getEnv
  let mods : Array Name := #[""" + names + """]
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  for m in mods do
    match env.getModuleIdx? m with
    | none => logError m!"MODULE NOT LOADED {m}"
    | some i =>
      for ci in (env.header.moduleData[i.toNat]!).constants do
        let n := ci.name
        let ax ← liftCoreM <| collectAxioms n
        let kind := match ci with
          | .thmInfo _ => "theorem"
          | .defnInfo _ => "definition"
          | .axiomInfo _ => "axiom"
          | .opaqueInfo _ => "opaque"
          | .inductInfo _ => "inductive"
          | .ctorInfo _ => "constructor"
          | .recInfo _ => "recursor"
          | .quotInfo _ => "quotient"
        let axs := ",".intercalate (ax.toList.map toString)
        let user := Lean.privateToUserName n
        IO.println s!"CERT\t{m}\t{kind}\t{n}\t{user}\t{axs}"
        for a in ax do
          if !allowed.contains a then
            logError m!"FAIL: nonstandard axiom {a} in {n}"

#certificate_audit
"""
    with tempfile.TemporaryDirectory() as td:
        p = Path(td) / "CertificateAudit.lean"
        p.write_text(code, encoding="utf-8")
        run(["lake", "env", "lean", p], "axioms-raw.log")
        rows = []
        for line in (OUT / "axioms-raw.log").read_text().splitlines():
            if line.startswith("CERT\t"):
                parts = line.split("\t")
                if len(parts) != 6:
                    fail("malformed axiom output: " + line)
                _, m, kind, n, user, axs = parts
                ax = [a for a in axs.split(",") if a]
                if kind == "axiom" or not set(ax) <= STANDARD:
                    fail(f"nonstandard axioms in {n}: {ax}")
                rows.append((m, kind, n, user, ax))
        if not rows:
            fail("axiom audit produced no declarations")

        # Every theorem or lemma written in the project sources must be represented.
        missing = []
        declared = []
        for m, f in sources().items():
            text = strip_comments((ROOT / f).read_text(encoding="utf-8"))
            for match in re.finditer(r"(?<![\w.])(?:theorem|lemma)\s+([^\s:(\[\{]+)", text):
                short = match.group(1)
                declared.append((m, str(f), short))
                if not any(r[0] == m and r[1] == "theorem" and
                           (r[3] == short or r[3].endswith("." + short)) for r in rows):
                    missing.append(f"{f}: {short}")
        if missing:
            fail("source theorems missing from axiom audit: " + "; ".join(missing))

        # Independent built-in #print axioms for every theorem declaration that is public.
        public = []
        for m, f, short in declared:
            for r in rows:
                if r[0] == m and r[1] == "theorem" and not r[2].startswith("_private.") and (r[2] == short or r[2].endswith("." + short)):
                    if r[2] not in public:
                        public.append(r[2])
        if not public:
            fail("no public theorems found for #print axioms")
        commands = []
        for n in public:
            commands.append("#print axioms _root_." + lean_name(n))
        q = Path(td) / "CertificatePrintAxioms.lean"
        q.write_text(HEADER + imports + "\n" + "\n".join(commands) + "\n", encoding="utf-8")
        run(["lake", "env", "lean", q], "print-axioms.log")

    text = (OUT / "print-axioms.log").read_text()
    text = re.sub(r",\s*\n\s*", ", ", text)
    printed = {}
    for line in text.splitlines():
        mt = re.fullmatch(r"'(.+)' depends on axioms: \[(.*)\]", line.strip())
        none = re.fullmatch(r"'(.+)' does not depend on any axioms", line.strip())
        if mt:
            printed[mt.group(1)] = {a.strip() for a in mt.group(2).split(",") if a.strip()}
        elif none:
            printed[none.group(1)] = set()
    byname = {r[2]: set(r[4]) for r in rows}
    for n in public:
        if n not in printed:
            fail(f"missing #print axioms output for {n}")
        if printed[n] != byname[n] or not printed[n] <= STANDARD:
            fail(f"axiom mismatch for {n}")
    lines = ["# Axiom table (generated by CI)", "",
             "All compiled declarations in every project module, including private and generated declarations.", "",
             "| Module | Declaration | Kind | Axioms |", "|---|---|---|---|"]
    for m, kind, n, user, ax in sorted(rows):
        lines.append(f"| `{m}` | `{n}` | {kind} | {', '.join(ax) if ax else '(none)'} |")
    (OUT / "axiom-table.md").write_text("\n".join(lines) + "\n", encoding="utf-8")
    nt = sum(1 for r in rows if r[1] == "theorem")
    msg = (f"PASS: {len(rows)} declarations ({nt} compiled theorems) in {len(ms)} modules use only "
           f"propext, Classical.choice, Quot.sound; {len(declared)} source theorem declarations found; "
           f"{len(public)} matched by #print axioms")
    (OUT / "axiom-audit.log").write_text(msg + "\n")
    print(msg)

def install(kind):
    if kind == "lean4checker":
        url = "https://github.com/leanprover/lean4checker"
        pin = CHECKER_SHA
    elif kind == "lean4lean":
        url = "https://github.com/digama0/lean4lean"
        pin = L4L_SHA
    else:
        fail("unknown checker")
    d = Path(tempfile.mkdtemp(prefix=kind + "-", dir=os.environ.get("RUNNER_TEMP", "/tmp")))
    capture(["git", "init", "-q", d])
    capture(["git", "remote", "add", "origin", url], cwd=d)
    run(["git", "fetch", "--depth", "1", "origin", pin], kind + "-build.log", cwd=d)
    capture(["git", "checkout", "-q", "--detach", "FETCH_HEAD"], cwd=d)
    verify_checker(d, pin)
    run(["lake", "build", kind], kind + "-build.log", cwd=d)
    verify_checker(d, pin)
    binary = d / ".lake/build/bin" / kind
    info = {"checker": kind, "repository": url, "commit": pin, "modified": False,
            "toolchain": (d / "lean-toolchain").read_text().strip(),
            "binary_sha256": sha(binary), "source_dir": str(d), "binary": str(binary)}
    (OUT / (kind + ".json")).write_text(json.dumps(info, indent=2) + "\n")
    print(json.dumps(info, indent=2))
    return info

def verify_checker(d, pin):
    if capture(["git", "rev-parse", "HEAD"], cwd=d).strip() != pin:
        fail(f"checker commit mismatch in {d}")
    if capture(["git", "status", "--porcelain", "--untracked-files=no"], cwd=d).strip():
        fail(f"checker has modified source: {d}")

def gate():
    return str(Path(__file__).with_name("lean_replay_coverage.py"))

def check_coverage(log, output):
    run([sys.executable, gate(), ROOT, OUT / log, "--built-list", OUT / "built-modules.txt"], output)
    text = (OUT / output).read_text()
    if "PASS: every module built by Lake was replayed" not in text:
        fail("coverage gate did not print PASS")
    if re.search(r"^(skipped|exempt)", text, re.M):
        fail("coverage gate reported an unreplayed module")
    actual = set(re.findall(r"^replaying (\S+)", (OUT / log).read_text(), re.M))
    missing = set(modules()) - actual
    if missing:
        fail("modules not replayed: " + ", ".join(sorted(missing)))

def replay():
    info = install("lean4checker")
    if info["toolchain"] != (ROOT / "lean-toolchain").read_text().strip():
        fail("lean4checker toolchain differs from project")
    for m in modules():
        run([sys.executable, gate(), "--replay", m, OUT / "replay-memory.log", "--",
             "lake", "env", info["binary"], "-v", m], "replay-driver.log")
    shutil.copyfile(OUT / "replay-memory.log", OUT / "lean4checker-stock.log")
    verify_checker(Path(info["source_dir"]), CHECKER_SHA)
    check_coverage("lean4checker-stock.log", "replay-coverage.log")
    record_oleans()

def bundle(directory):
    d = Path(directory)
    d.mkdir(parents=True, exist_ok=True)
    sums = d / "SHA256SUMS"
    files = sorted(p for p in d.rglob("*") if p.is_file() and p != sums)
    sums.write_text("".join(f"{sha(p)}  {p.relative_to(d).as_posix()}\n" for p in files))
    r = subprocess.run(["sha256sum", "-c", "SHA256SUMS"], cwd=d, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, text=True)
    print(r.stdout, end="")
    if r.returncode:
        fail("bundle checksum verification failed")
    print(f"{sha(sums)}  SHA256SUMS")

def main():
    if len(sys.argv) < 2:
        fail("usage: certificate.py record|scan|build|audit|replay|bundle|oleans")
    cmd = sys.argv[1]
    if cmd == "bundle":
        bundle(sys.argv[2] if len(sys.argv) > 2 else OUT)
    else:
        table = {"record": record, "scan": scan, "build": build, "audit": audit,
                 "replay": replay, "oleans": record_oleans}
        if cmd not in table:
            fail("unknown command " + cmd)
        table[cmd]()

if __name__ == "__main__":
    main()
