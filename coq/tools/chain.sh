#!/bin/bash
# Compile the given theories in order (names without .v), stopping at the first error.
cd "$(dirname "$0")/.."
for f in "$@"; do
  out=$(coqc -R theories IGTT theories/$f.v 2>&1)
  if [ $? -ne 0 ]; then echo "FAIL $f"; echo "$out" | grep -v "^ \|^[A-Za-z0-9_']* :" | tail -12; exit 1; fi
done
echo "OK $*"
