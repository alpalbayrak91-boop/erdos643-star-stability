#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"

if [ $# -lt 1 ]; then
  echo "Usage: $0 <path_to_e643_v2_package> [--out DIR] [--lta-repo DIR] [--lean-bin PATH] [--jobs N]" >&2
  exit 2
fi

PKG_DIR="$1"
shift

exec python3 "${SCRIPT_DIR}/e643_trust_kit.py" verify --package "${PKG_DIR}" "$@"
