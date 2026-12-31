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

    if re.search(r"lean4lean found a problem|uncaught exception", log.read_text(errors="replace")):
        c.fail("lean4lean reported a problem")
    c.verify_checker(Path(info["source_dir"]), c.L4L_SHA)
    # The pinned v4.23.0 lean4lean fails in --fresh mode on Init.Core itself:
    # "initial import (Init.Core) didn't initialize quotient module".
    # Every project module is therefore replayed individually above.
    msg = (f"PASS: lean4lean replayed {len(ms)}/{len(ms)} modules individually "
           "(imported modules are assumed correct by this per-module replay)\n")
    print(msg, end="")
    c.record_oleans()

if __name__ == "__main__":
    main()
