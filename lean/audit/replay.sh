#!/bin/sh
# Run from the Lean project root after lake build, using lake env sh.
set -eu
while IFS= read -r name
do
  leanchecker -v "$name" </dev/null
done < audit/modules.txt
lean audit/Declarations.lean
