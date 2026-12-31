# Copyright (c) 2026 Benjamin Stanley Frohman. Licensed under the Apache License, Version 2.0.
set -euo pipefail
ROOT_DIR="$PWD"
TMP_DIR=$(mktemp -d)
cd "$TMP_DIR"
curl -sSfL -o elan.tar.gz https://github.com/leanprover/elan/releases/download/v4.5.0/elan-x86_64-unknown-linux-gnu.tar.gz
echo "797beeb1244d07a6887942f85b32b5c03339c5a69adbb24ffa6ca747eb6bd5e4  elan.tar.gz" | sha256sum -c -
tar -xzf elan.tar.gz
cd "$ROOT_DIR"
"$TMP_DIR/elan-init" -y --no-modify-path --default-toolchain none
ELAN_BIN="$HOME/.elan/bin"
if [ -n "${ELAN_HOME:-}" ]; then ELAN_BIN="$ELAN_HOME/bin"; fi
"$ELAN_BIN/elan" --version
"$ELAN_BIN/elan" toolchain install "$(cat lean-toolchain)"
if [ -n "${GITHUB_PATH:-}" ]; then echo "$ELAN_BIN" >> "$GITHUB_PATH"; fi
