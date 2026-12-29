#!/bin/sh
set -eu
cd "$(dirname "$0")"
unset LEAN_PATH
./verify.sh
lake build Separation.ClassicImage
lake env lean --trust=0 -DwarningAsError=true ImageAudit.lean
