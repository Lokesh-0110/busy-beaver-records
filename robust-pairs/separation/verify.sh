#!/bin/sh
set -eu
cd "$(dirname "$0")"
unset LEAN_PATH
if grep -nE '(^|[^[:alnum:]_])(sorry|admit|axiom|native_decide|unsafe)([^[:alnum:]_]|$)' \
  Separation.lean Separation/*.lean Audit.lean ../lean/Robust.lean ../lean/Robust/*.lean; then
  echo 'Unexpected proof placeholder, assumption, or unsafe declaration' >&2
  exit 1
fi
lake build
lake env lean --trust=0 -DwarningAsError=true Audit.lean
