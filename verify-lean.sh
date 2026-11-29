#!/bin/sh
set -eu
source_dir=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
cd "$source_dir"
build_dir=$(mktemp -d "${TMPDIR:-/tmp}/erdos-log-bound.XXXXXX")
trap 'rm -rf "$build_dir"' EXIT
export LEAN_PATH="$build_dir${LEAN_PATH:+:$LEAN_PATH}"

lean --version
for module in LogBoundCore Counting Parabolas Triangular TableCount Moments \
    ProjectionCount ProjectionMoments FiberGeometry Coordinates GoodCoordinates \
    BlockTables LiveGeometry ChooseBlocks FiniteStage Digits ModularCount \
    IntegerLift BarrierOne IntegerStage StageSequence SequenceBounds TheoremL Corollary TriangularThree OrderThree StrongNeg Thin Erdos10
 do
    lean -j 2 -o "$build_dir/$module.olean" "$module.lean"
 done

leanexport TheoremL Corollary TriangularThree OrderThree StrongNeg Thin Erdos10 -- \
    LogBound.r_eq_orderedPairs LogBound.theorem_L_positive \
    LogBound.ratio_tendsto_zero TriangularThree.extend_cover TriangularThree.extend_bound \
    OrderThree.two_old_identity OrderThree.from_finite_blocks OrderThree.weighted13_hole strong_conjecture_false \
    LogBound.theorem_L_thin erdos_1989_10_false > "$build_dir/proofs.export"
leanchecker --from-export "$build_dir/proofs.export"
