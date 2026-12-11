#!/usr/bin/env bash
set -euo pipefail

REPO="${1:-.}"
if [ ! -d "$REPO" ]; then
  echo "Usage: $0 <path-to-protocol-repo>"
  exit 1
fi

cd "$REPO"
SRC_DIR="src"
[ -d "contracts" ] && [ ! -d "src" ] && SRC_DIR="contracts"

echo "=== Repo: $(pwd) | Commit: $(git rev-parse --short HEAD 2>/dev/null || echo 'n/a') ==="
echo ""
echo "=== Top 20 Production Solidity Files by LOC (excluding test/mock) ==="
find "$SRC_DIR" -name "*.sol" ! -path "*test*" ! -path "*mock*" ! -path "*Mock*" -exec wc -l {} + 2>/dev/null | sort -nr | head -n 21

echo ""
echo "=== High-Risk Pattern Density (assembly / unchecked / tstore / delegatecall / mulDiv) ==="
for pat in "assembly" "unchecked" "tstore\|tload" "delegatecall" "mulDiv\|RoundingUp"; do
  cnt=$(grep -rn "$pat" "$SRC_DIR" --include="*.sol" --exclude-dir="test" 2>/dev/null | wc -l || true)
  printf "  %-24s : %s matches\n" "$pat" "$cnt"
done
