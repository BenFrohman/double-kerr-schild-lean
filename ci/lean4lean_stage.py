#!/usr/bin/env python3
# Copyright (c) 2026 Benjamin Stanley Frohman. Licensed under the Apache License, Version 2.0.
"""Independent lean4lean replay.

Upstream lean4lean has no commit for Lean v4.22.0. This stage rebuilds the
unchanged Lean sources in a separate clone with the pinned Lean and Mathlib
v4.23.0, then runs unmodified lean4lean pinned by full commit, following the pattern of
gray-4cycle-q2-lean. The original checkout is not changed.
"""
import json, os, pathlib, re, shutil, subprocess, sys
from pathlib import Path
import certificate as c

def main():
    c.record()
    c.scan()
    root = c.ROOT
    original_commit = c.capture(["git", "rev-parse", "HEAD"]).strip()
    work = Path(os.environ.get("RUNNER_TEMP", "/tmp")) / "lean4lean-project"
    if work.exists():
        c.fail(f"working directory already exists: {work}")
    c.capture(["git", "clone", "-q", "--no-hardlinks", str(root), str(work)])
    c.capture(["git", "checkout", "-q", "--detach", original_commit], cwd=work)

    lake = (work / "lakefile.toml").read_text()
    new, count = re.subn(r'(?m)^rev\s*=\s*"v4\.22\.0"\s*$', 'rev = "v4.23.0"', lake)
    if count != 1:
        c.fail("expected exactly one Mathlib v4.22.0 requirement in lakefile.toml")
    (work / "lakefile.toml").write_text(new)
    (work / "lean-toolchain").write_text("leanprover/lean4:v4.23.0\n")
    shutil.copyfile(root / "ci/lean4lean-lake-manifest.json", work / "lake-manifest.json")

    before = {str(f): c.sha(root / f) for f in c.sources().values()}
    after = {str(f): c.sha(work / f) for f in c.sources().values()}
    if before != after:
        c.fail("Lean sources differ in the independent rebuild")

    c.ROOT = work
    c.run(["elan", "toolchain", "install", "leanprover/lean4:v4.23.0"], "lean4lean-setup.log")
    c.run(["lake", "exe", "cache", "get"], "cache-get.log")
    c.run(["lake", "build"], "build.log")
    # c.build runs lake build again; Lake reuses the completed build.
    c.build()

    manifest = root / "ci/lean4lean-lake-manifest.json"
    if c.sha(work / "lake-manifest.json") != c.sha(manifest):
        c.fail("independent rebuild changed its pinned dependency manifest")

    c.audit()
    info = c.install("lean4lean")
    if info["toolchain"] != "leanprover/lean4:v4.23.0":
        c.fail("lean4lean toolchain mismatch")
    (c.OUT / "lean4lean-environment.json").write_text(json.dumps({
        "commit": original_commit,
        "mode": "unchanged Lean sources rebuilt under Lean and Mathlib v4.23.0",
        "lean_version": c.capture(["lean", "--version"]).strip(),
        "lean_sources_sha256": before,
        "sha256": {f: c.sha(work / f) for f in ["lean-toolchain", "lake-manifest.json", "lakefile.toml"]},
    }, indent=2) + "\n")
    shutil.copyfile(work / "lake-manifest.json", c.OUT / "lean4lean-lake-manifest.json")

    ms = c.modules()
    log = c.OUT / "replay-memory.log"
    for m in ms:
        c.run([sys.executable, c.gate(), "--replay", m, log, "--",
               "lake", "env", info["binary"], "-v", m], "lean4lean-driver.log")
    c.check_coverage("replay-memory.log", "lean4lean-coverage.log")

    # One fresh replay, from an empty environment, checks every module and every
    # import, including Mathlib. The generated root only imports the project modules.
    um = "ZZKernelCertificateFresh"
    if um in ms:
        c.fail("generated fresh-replay module name conflicts with a project module")
    up = work / (um + ".lean")
    up.write_text(c.HEADER + "".join(f"import {c.lean_name(m)}\n" for m in ms), encoding="utf-8")
    c.run(["lake", "env", "lean", "-o", str(Path(c.LIB) / (um + ".olean")), up.name], "lean4lean-fresh-root.log")
    fresh = c.OUT / "lean4lean-fresh.log"
    c.run([sys.executable, c.gate(), "--replay", um, fresh, "--",
           "lake", "env", info["binary"], "-v", "--fresh", um], "lean4lean-driver.log")

    combined = log.read_text(errors="replace") + "\n" + fresh.read_text(errors="replace")
    if re.search(r"lean4lean found a problem|uncaught exception", combined):
        c.fail("lean4lean reported a problem")
    if not re.search(r"^replaying " + um + r" with --fresh$", fresh.read_text(), re.M):
        c.fail("fresh replay did not report its root")
    c.verify_checker(Path(info["source_dir"]), c.L4L_SHA)
    msg = (f"PASS: lean4lean replayed {len(ms)}/{len(ms)} modules individually; "
           f"fresh replay of {um} checked all of them and their imports\n")
    (c.OUT / "lean4lean-fresh-coverage.log").write_text(msg)
    with open(log, "a") as f:
        for line in fresh.read_text().splitlines():
            if line.startswith(("memory budget", "peak RSS", "exit code", "FAIL:")):
                f.write(line + "\n")
    print(msg)
    c.record_oleans()

if __name__ == "__main__":
    main()
