# Kernel certificate

Copyright (c) 2026 Benjamin Stanley Frohman. Licensed under the Apache License, Version 2.0.

The Kernel certificate workflow (.github/workflows/kernel-certificate.yml) writes a machine-generated certificate for the checked-out commit. Pull request runs check out the pull request's head commit. Both checker jobs record that commit, and the combined bundle passes only if both jobs succeeded on the same commit.

## Pinned environment

- lean-toolchain: Lean v4.22.0.
- lake-manifest.json: exact dependency commits, including Mathlib v4.22.0.
- ci/setup-elan.sh: Elan v4.5.0 for Linux x86_64, verified against a SHA-256 checksum.
- ci/lean_replay_coverage.py: shared coverage gate and live memory watchdog, SHA-256 9e9c2c7ca3d7e25983e8029137b197efecb66e1beb144a1b285c7a46bd3ca523.
- lean4checker v4.22.0: 0531c5e62c6bbc21af6c8b4adc2a16d201bf8b65, unmodified.
- lean4lean: 4faf51403bc4cb35cf6666d91fc9c938ae46d3aa, unmodified; pinned by full commit following the pattern of BenFrohman/gray-4cycle-q2-lean.

The Dockerfile and .devcontainer/devcontainer.json use an Ubuntu 24.04 image pinned by digest. The same commands run on Ubuntu 24.04 x86_64 with Python 3.11 or later, Git, curl and GNU time.

## Reproduce locally

```bash
git clone https://github.com/BenFrohman/double-kerr-schild-lean.git
cd double-kerr-schild-lean
# Skip this command if Elan is already installed.
bash ci/setup-elan.sh
export PATH="/opt/elan/bin:$HOME/.elan/bin:$PATH"
export REPLAY_MEMORY_BUDGET_MB=12000
python3 ci/certificate.py record
python3 ci/certificate.py scan
python3 ci/test_lean_replay_coverage.py
lake exe cache get
python3 ci/certificate.py build
python3 ci/certificate.py scan
python3 ci/certificate.py audit
python3 ci/certificate.py replay
python3 ci/certificate.py bundle cert-out
(cd cert-out && sha256sum -c SHA256SUMS)
```

The build runs lake build and builds every declared library. Standalone audit files are not Lake libraries, so the certificate also compiles them directly and replays them. Any file that fails to compile fails the certificate.

## Independent checker

Upstream lean4lean has no commit pinned to Lean v4.22.0. The independent job creates a separate clone of the same commit and rebuilds the byte-identical Lean sources with Lean and Mathlib v4.23.0, using ci/lean4lean-lake-manifest.json. Only the toolchain, Mathlib requirement and dependency manifest change in that separate clone. lean4lean then replays every project module individually, assuming imported modules are correct. The stock lean4checker job replays the v4.22.0 compiled files directly.

```bash
CERT_OUT="$PWD/cert-out-lean4lean" python3 ci/lean4lean_stage.py
```

This job does not run lean4lean --fresh: the pinned v4.23.0 lean4lean fails in that mode with "initial import (Init.Core) didn't initialize quotient module".

## Docker

```bash
docker build -t double-kerr-schild-lean .
docker run --rm double-kerr-schild-lean
```

## Artifacts

The final artifact is kernel-certificate-bundle. The intermediate artifacts are kernel-certificate-stock and kernel-certificate-lean4lean. All are uploaded even when a job fails. Each contains logs and SHA256SUMS; successful checker bundles also contain oleans.sha256 and commit and environment records. The bundles are hashed and are not signed. certificate.json records FAIL if either checker job did not succeed.
