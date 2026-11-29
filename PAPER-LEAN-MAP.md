# Theorem L manuscript and Lean correspondence

The manuscript spells out the finite counting proof in the repository. The entries below identify the declarations that prove each assertion or the corresponding steps when several declarations are combined. The prose proofs may package related Lean lemmas together. [English manuscript](THEOREM-L.pdf) · [LaTeX source](THEOREM-L.tex) · [Reproduction and formal scope](FORMALIZATION.md)

| Manuscript | Lean declarations |
|---|---|
| Theorem L | [`theorem_L_positive`](TheoremL.lean#L113), [`theorem_L`](TheoremL.lean#L130), [`r_eq_orderedPairs`](TheoremL.lean#L22) |
| 1.1 · Vanishing ratio | [`ratio_tendsto_zero`](Corollary.lean#L8) |
| 1.2 · Thin witness | [`theorem_L_thin`](Thin.lean#L89), [`erdos_1989_10_false`](Erdos10.lean#L16) |
| 2.1 · Three parabolas | [`three_parabolas`](Parabolas.lean#L52), [`row_reps`](Parabolas.lean#L131), [`row_card`](BlockTables.lean#L60), [`LogBoundCore.line_branches`](LogBoundCore.lean#L103) |
| 2.2 · Tables and lines | [`triangular_reps`](Triangular.lean#L33), [`paths_line`](LiveGeometry.lean#L11) |
| 3.1 · Choice of coordinates | [`projection_one`](ProjectionCount.lean#L46), [`projection_two`](ProjectionCount.lean#L58), [`mean_energy`](ProjectionMoments.lean#L43), [`mean_triples`](ProjectionMoments.lean#L79), [`simultaneous_means`](Moments.lean#L34), [`good_moments`](Coordinates.lean#L56) |
| 3.2 · Fiber bounds | [`good_coordinates`](GoodCoordinates.lean#L21), [`fiber_card_of_triples`](FiberGeometry.lean#L80), [`onLine_of_no_triples`](FiberGeometry.lean#L12), [`reflected_fiber`](LiveGeometry.lean#L48), [`reflected_line`](LiveGeometry.lean#L66) |
| 4.1 · One block for every target | [`accepting_offsets`](BlockTables.lean#L69), [`live_block_count`](BlockTables.lean#L99), [`row_mean`](BlockTables.lean#L112), [`table_tail`](TableCount.lean#L17), [`choose_table`](TableCount.lean#L45), [`choose_block`](ChooseBlocks.lean#L10) |
| 4.2 · Prefix bound | [`first_four`](LiveGeometry.lean#L78), [`mass_bound`](ChooseBlocks.lean#L30), [`early_budget`](ChooseBlocks.lean#L43), [`advance`](ChooseBlocks.lean#L57), [`choose_prefix`](FiniteStage.lean#L18) |
| 4.3 · Terminal bound | [`terminal_cap`](FiniteStage.lean#L41), [`choose_full`](FiniteStage.lean#L60) |
| 4.4 · Finite stage | [`pullback_reps`](FiniteStage.lean#L99), [`mixed_count`](FiniteStage.lean#L108), [`bad_pair_count`](FiniteStage.lean#L146), [`finite_stage`](FiniteStage.lean#L163) |
| 5.1 · Digits and modular counts | [`encode_add`](Digits.lean#L44), [`labels_cover`](Digits.lean#L59), [`corrected_reps`](ModularCount.lean#L10) |
| 5.2 · Lifting to integers | [`mem_lift`](IntegerLift.lean#L21), [`lift_covers`](IntegerLift.lean#L46), [`lift_reps_le`](IntegerLift.lean#L79) |
| 5.3 · Integer stage | [`finite_size`](ModularCount.lean#L65), [`integer_stages`](IntegerStage.lean#L25), [`StageSpec`](IntegerStage.lean#L17) |
| 6.1 · Stage sequence | [`exists_sequence`](StageSequence.lean#L31), [`Sequence`](StageSequence.lean#L24) |
| 6.2 · Coverage and active stages | [`scale_upper`](SequenceBounds.lean#L32), [`union_covers`](SequenceBounds.lean#L39), [`active_of_stage`](SequenceBounds.lean#L57), [`active_card`](SequenceBounds.lean#L69) |
| 6.3 · Counting the union | [`stageSummands_card`](TheoremL.lean#L47), [`charge`](TheoremL.lean#L59), [`growth_bounds`](SequenceBounds.lean#L101), [`union_reps`](TheoremL.lean#L84) |
| 7.1 · Common-translation lemma | [`common_profile`](IntegerLift.lean#L104), [`all_profiles`](BarrierOne.lean#L21), [`common_peak`](BarrierOne.lean#L43), [`weighted_profile`](BarrierOne.lean#L58) |

The independently stated negations use separate ordered pair counts. The 1989 equation (2) is represented by [`strong_conjecture_false`](StrongNeg.lean#L11). The thin-basis assertion (10) is represented by [`erdos_1989_10_false`](Erdos10.lean#L16). The manuscript deduces its consequences for (11) and (12) from Corollary 1.2.
