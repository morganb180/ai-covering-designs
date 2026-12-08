# Manuscript-to-Lean cross-reference

Each path is relative to the release root. The dependency table gives each project constant occurring transitively in the elaborated type or value of each individual target. Some supporting lemmas below express the same intermediate mathematical claim without occurring as named constants in every target.

## Abstract and §1, simultaneous normalized optimum

Target.

- `ThreeCases.exact_values` in `proofs/orders4-5/ThreeCases.lean`
- `ThreeCases.exact14` in `proofs/orders4-5/ThreeCases.lean`
- `ExactValues.exact_L22` in `proofs/orders4-5/ExactValues.lean`
- `ExactValues.exact_L32` in `proofs/orders4-5/ExactValues.lean`

## §1, normalization and at-most-label matching bounds

Model and corollaries.

- `ExactValues.Exact` in `proofs/orders4-5/ExactValues.lean`
- `ExactValues.covers` in `proofs/orders4-5/ExactValues.lean`
- `RepeatIncidence.load` in `proofs/orders4-5/RepeatIncidence.lean`
- `MatchingValues.pad` in `proofs/orders4-5/MatchingValues.lean`
- `MatchingValues.bound_of_exact` in `proofs/orders4-5/MatchingValues.lean`
- `ThreeCases.unit14` in `proofs/orders4-5/ThreeCases.lean`
- `MatchingValues.order4` in `proofs/orders4-5/MatchingValues.lean`
- `MatchingValues.order5` in `proofs/orders4-5/MatchingValues.lean`

## §1 table and §2 attaining covering

Integer consequences and witness.

- `FractionalCover14.integer_lower` in `proofs/orders4-5/L14.lean`
- `FractionalCover14.integer_upper` in `proofs/orders4-5/L14.lean`
- `Step3Witness.witness_certificate` in `proofs/orders4-5/Witness.lean`
- `FractionalCover14.upper_attained` in `proofs/orders4-5/L14.lean`

## §2 support reduction and basic inequalities

Supporting.

- `Step3Active.reduce_normalized_14` in `proofs/orders4-5/ActiveReduction.lean`
- `L14Incidences.low_card_bounds` in `proofs/orders4-5/Incidences.lean`
- `FractionalCover14.universal_lower` in `proofs/orders4-5/L14.lean`
- `FractionalCover14.reduced_impossible` in `proofs/orders4-5/L14.lean`

## §2 fewer high types

Supporting.

- `L14Incidences.exclude_no_high` in `proofs/orders4-5/Incidences.lean`
- `L14Incidences.exclude_twelve_one` in `proofs/orders4-5/Incidences.lean`
- `L14RankFree13.exclude_13_1_rank_free` in `proofs/orders4-5/RankFree13.lean`

## §2 twelve lows and two highs

Supporting.

- `L14TwoHigh.exclude_twelve_two` in `proofs/orders4-5/TwoHigh.lean`
- `FractionalCover14.exact_L14` in `proofs/orders4-5/L14.lean`

## §3 common setup and Appendix A

Supporting.

- `ActivePreprocess.to_config` in `proofs/orders4-5/ActivePreprocess.lean`
- `RepeatIncidence.weighted_row` in `proofs/orders4-5/RepeatIncidence.lean`
- `RepeatIncidence.local_deficit` in `proofs/orders4-5/RepeatIncidence.lean`
- `RepeatGraphScalar.degree_at_most_two` in `proofs/orders4-5/RepeatGraphScalar.lean`
- `RepeatGraphScalar.edge_pays` in `proofs/orders4-5/RepeatGraphScalar.lean`
- `RepeatGraphScalar.odd_cycle_pays` in `proofs/orders4-5/RepeatGraphScalar.lean`
- `RepeatCover.weighted_cover` in `proofs/orders4-5/RepeatCover.lean`
- `RepeatCover.weighted_integral_bound` in `proofs/orders4-5/RepeatCover.lean`
- `RepeatCover.Sharp.one_edge` in `proofs/orders4-5/RepeatCover.lean`
- `LinearSeed.linear_seed` in `proofs/orders4-5/LinearSeed.lean`

## §3 case reductions and Appendix B counting step

Supporting.

- `ReconstructionAnchor.crowded_anchor_tight` in `proofs/orders4-5/ReconstructionAnchor.lean`
- `ReconstructionGeometry.private_labels` in `proofs/orders4-5/ReconstructionGeometry.lean`
- `ReconstructionGeometry.ordinary_unique_class` in `proofs/orders4-5/ReconstructionGeometry.lean`
- `ReconstructionCounting.exact_card_from_classes` in `proofs/orders4-5/ReconstructionCounting.lean`
- `AnchorBridge.anchor_min_lows` in `proofs/orders4-5/AnchorBridge.lean`
- `AnchorBridge.low_only_large` in `proofs/orders4-5/AnchorBridge.lean`
- `AnchorBridge.order4_linear_seed` in `proofs/orders4-5/AnchorBridge.lean`
- `OrderFive.order5_linear_seed` in `proofs/orders4-5/OrderFive.lean`

## §3 fixed-ground-set completion

Supporting.

- `CompletionCounts.find_deficit` in `proofs/orders4-5/CompletionStep.lean`
- `CompletionCounts.insert_deficit` in `proofs/orders4-5/CompletionStep.lean`
- `CompletionCounts.complete_fixed` in `proofs/orders4-5/CompletionStep.lean`

## §3 fitting the seed

Supporting.

- `CompletionCounts.full_pencil` in `proofs/orders4-5/CompletionFit.lean`
- `CompletionCounts.fit_seed` in `proofs/orders4-5/CompletionFit.lean`
- `CompletionCounts.complete_seed` in `proofs/orders4-5/CompletionFit.lean`
- `CompletionBridge.seed_plane` in `proofs/orders4-5/CompletionBridge.lean`
- `CompletionBridge.order4_completed` in `proofs/orders4-5/CompletionBridge.lean`
- `CompletionBridge.order5_completed` in `proofs/orders4-5/CompletionBridge.lean`

## §3 geometric pricing

Supporting.

- `Specials.special_rows` in `proofs/orders4-5/Specials.lean`
- `PlaneHits.Plane.forced_collinear` in `proofs/orders4-5/PlaneHits.lean`
- `AffinePrice.direction_deficit` in `proofs/orders4-5/AffinePrice.lean`
- `AffinePrice.price_from_deficit` in `proofs/orders4-5/AffinePrice.lean`
- `AffinePrice.price_sum` in `proofs/orders4-5/AffinePrice.lean`
- `AffinePrice.bound_active` in `proofs/orders4-5/AffinePrice.lean`
- `ClosedBounds.order4_active_bound` in `proofs/orders4-5/ClosedBounds.lean`
- `ClosedBounds.order5_active_bound` in `proofs/orders4-5/ClosedBounds.lean`

## §3 universal lower loads and sharp constructions

Directions and integer results.

- `ClosedBounds.universal_mass` in `proofs/orders4-5/ClosedBounds.lean`
- `ClosedBounds.order4_mass` in `proofs/orders4-5/ClosedBounds.lean`
- `ClosedBounds.order5_mass` in `proofs/orders4-5/ClosedBounds.lean`
- `ClosedBounds.normalize` in `proofs/orders4-5/ClosedBounds.lean`
- `ClosedBounds.L22_lower` in `proofs/orders4-5/ClosedBounds.lean`
- `ClosedBounds.L32_lower` in `proofs/orders4-5/ClosedBounds.lean`
- `Q4Witness.witness_covers` in `proofs/orders4-5/Q4Witness.lean`
- `Q4Witness.witness_rational_normalized` in `proofs/orders4-5/Q4Witness.lean`
- `Q5Witness.witness_covers` in `proofs/orders4-5/Q5Witness.lean`
- `ExactValues.b4` in `proofs/orders4-5/ExactValues.lean`
- `ExactValues.b5` in `proofs/orders4-5/ExactValues.lean`
- `ExactValues.w5` in `proofs/orders4-5/ExactValues.lean`
- `ExactValues.integer_lower22` in `proofs/orders4-5/ExactValues.lean`
- `ExactValues.integer_lower32` in `proofs/orders4-5/ExactValues.lean`
- `ExactValues.integer_witness22` in `proofs/orders4-5/ExactValues.lean`
- `ExactValues.integer_witness32` in `proofs/orders4-5/ExactValues.lean`

## Appendix B, generalized deletion and reconstruction

Separate supporting theorem, outside all three value closures.

- `ReconstructionTheorem.reconstruct_plane` in `audit/reconstruction/ReconstructionTheorem.lean`

## Handwritten claims

- §1: identification with the named hypergraph invariant, merging duplicate supports, reciprocal interpretation, and transfer to real weights by rational approximation or finite rational LP. Rational scaling and padding are formalized in MatchingValues.
- §1: historical priority, citations and external conjecture identification are editorial.
- Appendix B: geometric reversal in prose must be read with the exact hypotheses and conclusions of the separate v008 declaration. Its real-weight extension is handwritten.
- Appendix A: the cycle/path exposition and its real-weight extension are handwritten. The rational kernel proof uses a different induction. §3: the general geometric recipe describes the construction; the formal targets verify the concrete finite instances.
