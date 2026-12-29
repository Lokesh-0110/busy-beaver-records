#!/bin/sh
set -eu
cd "$(dirname "$0")"
unset LEAN_PATH
if grep -nE '(^|[^[:alnum:]_])(sorry|admit|axiom|native_decide|unsafe)([^[:alnum:]_]|$)' Robust.lean Robust/*.lean Robust/Coding/*.lean; then
  echo 'Unexpected proof placeholder, assumption, or unsafe declaration' >&2
  exit 1
fi
lake build
lake env lean --trust=0 -DwarningAsError=true Audit.lean
