#!/usr/bin/env bash
# Run from any directory. Use --cached after fetching Mathlib once.
set -euo pipefail
cd "$(dirname "$0")/.."
case "${1:-}" in
  "") lake exe cache get $(awk '/^import Mathlib\./ {print $2}' NoisyRCS/*.lean | sort -u) ;;
  --cached) ;;
  *) echo "Usage: bash scripts/verify.sh [--cached]" >&2; exit 2 ;;
esac
python3 scripts/check.py
lake --wfail build
lake env lean -t 0 scripts/Audit.lean
