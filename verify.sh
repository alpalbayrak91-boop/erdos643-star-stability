#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "${BASH_SOURCE[0]}")"

echo "[1/4] Checking SHA256SUMS.txt..."
sha256sum -c SHA256SUMS.txt

LEAN_BIN="${LEAN_BIN:-$(command -v lean || echo "${HOME}/.elan/bin/lean")}"
if [ ! -x "$LEAN_BIN" ]; then
  echo "FAIL: Lean 4 binary not found at $LEAN_BIN" >&2
  exit 1
fi

echo "[2/4] Static audit of Lean 4 sources (no sorry/admit/decide tactic/native_decide/custom axioms/unsafe)..."
python3 - << 'PY'
import pathlib, re, sys

files = [
    pathlib.Path("lean/e643_theorem32_unconditional.lean"),
    pathlib.Path("lean/e643_theorem30_d1_witness.lean"),
]
forbidden = [
    ("sorry", r"\bsorry\b"),
    ("admit", r"\badmit\b"),
    ("decide tactic", r"\bdecide\b(?!\s*\()"),
    ("native_decide", r"\bnative_decide\b"),
    ("axiom", r"(?m)^\s*(?:private\s+|protected\s+)?axiom\b"),
    ("unsafe", r"\bunsafe\b"),
    ("implemented_by", r"\bimplemented_by\b"),
    ("extern", r"@\[[^\]]*\bextern\b"),
]

def strip_comments(src: str) -> str:
    out = []
    i, n, depth = 0, len(src), 0
    while i < n:
        if depth == 0 and src[i:i+2] == "--":
            j = src.find("\n", i)
            if j == -1:
                break
            out.append("\n")
            i = j + 1
        elif src[i:i+2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and src[i:i+2] == "-/":
            depth -= 1
            i += 2
        elif depth == 0:
            out.append(src[i])
            i += 1
        else:
            if src[i] == "\n":
                out.append("\n")
            i += 1
    return "".join(out)

for f in files:
    code = strip_comments(f.read_text(encoding="utf-8"))
    for name, pat in forbidden:
        m = re.search(pat, code)
        if m:
            line = code[:m.start()].count("\n") + 1
            print(f"FAIL: forbidden token '{name}' found in {f} around line {line}", file=sys.stderr)
            sys.exit(1)
    print(f"  OK static scan: {f}")
PY

echo "[3/4] Compiling pure-Init Lean 4 files with ${LEAN_BIN} (-DwarningAsError=true) & auditing #print axioms..."
declare -A EXPECTED_THEOREMS=(
  ["lean/e643_theorem32_unconditional.lean"]="AlpLab.E643.Furedi1984.theorem32_furedi_1984_bound,AlpLab.E643.Teorem32.theorem32A_unconditional_quadratic_star_stability_all_n,AlpLab.E643.Teorem32.theorem32B_unconditional_global_heavy_count_all_n"
  ["lean/e643_theorem30_d1_witness.lean"]="AlpLab.E643.Teorem30.D1Witness.theorem30_d1_boundary_witness"
)

for f in lean/e643_theorem32_unconditional.lean lean/e643_theorem30_d1_witness.lean; do
  echo "  -> $f"
  out="$("$LEAN_BIN" -j 1 -DwarningAsError=true "$f" 2>&1)"
  echo "$out"
  python3 - "$f" "${EXPECTED_THEOREMS[$f]}" "$out" << 'PY'
import re, sys

fname = sys.argv[1]
expected_thms = [t.strip() for t in sys.argv[2].split(",") if t.strip()]
text = sys.argv[3].strip()
if not text:
    print(f"FAIL: empty #print axioms output for {fname}", file=sys.stderr)
    sys.exit(1)

allowed = {"propext", "Classical.choice", "Quot.sound"}
blocks = re.findall(r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]", text, flags=re.S)
no_ax = re.findall(r"'([^']+)'\s+does not depend on any axioms", text)
seen = {}
for thm, body in blocks:
    axs = [a.strip() for a in body.split(",") if a.strip()]
    if not axs:
        print(f"FAIL: malformed empty axiom list for {thm} in {fname}", file=sys.stderr)
        sys.exit(1)
    bad = [a for a in axs if a not in allowed]
    if bad:
        print(f"FAIL: disallowed axioms {bad} for {thm} in {fname}", file=sys.stderr)
        sys.exit(1)
    seen[thm] = axs
for thm in no_ax:
    seen[thm] = []

missing = [t for t in expected_thms if t not in seen]
if missing:
    print(f"FAIL: missing expected #print axioms targets {missing} in {fname}; saw {sorted(seen.keys())}", file=sys.stderr)
    sys.exit(1)
print(f"  OK axioms ({len(seen)} blocks, all {len(expected_thms)} required targets verified in allowlist): {fname}")
PY
done

echo "[4/4] Running independent Python verification (verify_theorem30.py)..."
python3 verify_theorem30.py

echo "ALL CHECKS PASSED."
