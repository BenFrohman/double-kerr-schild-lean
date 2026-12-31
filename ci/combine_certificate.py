#!/usr/bin/env python3
# Copyright (c) 2026 Benjamin Stanley Frohman. Licensed under the Apache License, Version 2.0.
"""Combine the independently produced certificate artifacts into one hashed bundle."""
import json, os, pathlib, subprocess, sys
from pathlib import Path
import certificate as c

def main():
    d = Path(sys.argv[1])
    d.mkdir(parents=True, exist_ok=True)
    problems = []
    results = {j: os.environ.get("RESULT_" + j.upper().replace("-", "_"), "missing")
               for j in ["kernel-certificate", "independent-kernel-lean4lean"]}
    commits = set()
    for job, sub in [("kernel-certificate", "stock"), ("independent-kernel-lean4lean", "lean4lean")]:
        if results[job] != "success":
            problems.append(f"{job}: {results[job]}")
        p = d / sub
        if not (p / "SHA256SUMS").is_file():
            problems.append(f"{sub}: missing artifact or SHA256SUMS")
            continue
        r = subprocess.run(["sha256sum", "-c", "SHA256SUMS"], cwd=p, text=True,
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if r.returncode:
            problems.append(f"{sub}: checksum verification failed: {r.stdout}")
        if (p / "commit.txt").is_file():
            commits.add((p / "commit.txt").read_text().strip())
        else:
            problems.append(f"{sub}: missing commit")
        for f in ["olean", "oleans.sha256"]:
            if f == "oleans.sha256" and (not (p / f).is_file() or not (p / f).read_text().strip()):
                problems.append(f"{sub}: missing olean hashes")
    expected = os.environ["EXPECTED_COMMIT"]
    if commits != {expected}:
        problems.append(f"artifact commits {sorted(commits)} do not equal {expected}")
    for f in ["stock/replay-coverage.log", "lean4lean/lean4lean-coverage.log",
              "stock/axiom-audit.log"]:
        p = d / f
        if not p.is_file() or "PASS:" not in p.read_text(errors="replace"):
            problems.append(f"{f}: missing PASS")
    data = {
        "commit": expected,
        "run_id": os.environ.get("GITHUB_RUN_ID"),
        "run_attempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
        "jobs": results,
        "result": "FAIL" if problems else "PASS",
        "problems": problems,
        "integrity": "SHA256SUMS; no signing key or stored secret is used",
    }
    (d / "PROVENANCE.md").write_bytes((c.ROOT / "docs" / "PROVENANCE.md").read_bytes())
    (d / "certificate.json").write_text(json.dumps(data, indent=2) + "\n")
    print(json.dumps(data, indent=2))
    c.bundle(d)

if __name__ == "__main__":
    main()
