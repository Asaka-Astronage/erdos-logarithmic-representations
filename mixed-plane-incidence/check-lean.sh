#!/bin/sh
set -eu
cd "$(dirname "$0")"
here=$PWD
cd ..
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
export LEAN_PATH="$tmp${LEAN_PATH:+:$LEAN_PATH}"
for module in LogBoundCore Counting Parabolas; do
  lean -j 2 -DwarningAsError=true -o "$tmp/$module.olean" "$module.lean"
done
lean -j 2 -DwarningAsError=true "$here/checks/MixedPlane.lean"
