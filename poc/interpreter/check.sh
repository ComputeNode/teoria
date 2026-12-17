#!/bin/sh
# Compiles the proof of concept, file by file, in the order of _CoqProject. Needs Rocq 9 (`rocq`) on the path.
set -e
cd "$(dirname "$0")"
for f in $(grep '\.v$' _CoqProject); do
  rocq compile -q -Q Poc Poc "$f"
done
