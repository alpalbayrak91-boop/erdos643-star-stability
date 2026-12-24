#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "${BASH_SOURCE}")"

echo "[1/3] Checking SHA256SUMS.txt..."
sha256sum -c SHA256SUMS.txt

LEAN_BIN="${LEAN_BIN:-$(command -v lean || echo "${HOME}/.elan/bin/lean")}"
echo "[2/3] Compiling pure-Init Lean 4 files with ${LEAN_BIN}..."
for f in   lean/e643_theorem30.lean   lean/e643_theorem30_d1_witness.lean   lean/e643_theorem31.lean; do
  echo "  -> $f"
  out="$("$LEAN_BIN" -j 1 "$f" 2>&1)"
  echo "$out"
  if echo "$out" | grep -q "sorryAx"; then
    echo "FAIL: sorryAx detected in $f" >&2
    exit 1
  fi
done

echo "[3/3] Running Python independent verification..."
python3 verify_theorem30.py

echo "ALL CHECKS PASSED."
