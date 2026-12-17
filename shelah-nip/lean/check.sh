#!/bin/sh
# 在 Lean 4.36.0 和 Mathlib v4.36.0 下运行。临时目录只放此次编译出的 olean。
set -eu
cd "$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)"
LEAN=${LEAN:-lean}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/d2-check.XXXXXXXX")
trap 'rm -rf -- "$tmp"' EXIT
export LEAN_PATH="$tmp${LEAN_PATH:+:$LEAN_PATH}"
modules='Base Means Majority Kummer TraceAlgebra TraceHit AffineSampling AffineMoments AffineCollision Affine Breadth RingBuild Combine Constants DefinLogic DefinSemantics Definable Descent EntranceAS EntranceConstants Entrance Patterns Interpolate ASLocal DirectCore Transfer CoordinatesAS HenselFinite HenselSplit HenselNormal Hensel Shelah'
"$LEAN" --version
for m in $modules; do
  printf 'Checking %s.lean\n' "$m"
  "$LEAN" -j2 -o "$tmp/$m.olean" "$m.lean"
done
if [ "${REPLAY:-0}" = 1 ]; then
  export LEAN_NUM_THREADS=2
  for m in $modules; do
    printf 'Replaying %s\n' "$m"
    "${LEANCHECKER:-leanchecker}" "$m"
  done
fi
printf 'PASS D2.shelah_positive\n'
