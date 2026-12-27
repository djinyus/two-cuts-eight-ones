import GapRepair
import Descent
import LockExample
import R2PriceReduction
import Eighteen
import NineToTwo
import Peaks
import Insertion
import OddOffset
import BinaryLayers
import Shuttle
import Fourfold
import UniformGaps
import Midpoint
import TwelveRuns
import Forced
import Projection
import RunReduction

#print axioms HalfZero.h1_iff
#print axioms HalfZero.h1_geometry
#print axioms HalfZero.touching_iff
#print axioms HalfZero.h1_twelve
#print axioms HalfZero.h1_long
#print axioms HalfZero.antipodal
#print axioms HalfZero.rich_step
#print axioms HalfZero.Boundary.obstruction
#print axioms HalfZero.Boundary.example_counts
#print axioms HalfZero.Boundary.example_passes
#print axioms HalfZero.h1_window
#print axioms HalfZero.Orbit.circular_test
#print axioms HalfZero.Orbit.sample_counts
#print axioms HalfZero.Orbit.sharp
#print axioms HalfZero.Flex.choose_once
#print axioms HalfZero.Flex.interchange
#print axioms HalfZero.Flex.homogeneous
#print axioms HalfZero.Flex.unrestricted_cuts
#print axioms HalfZero.Flex.any_scale
#print axioms HalfZero.Flex.rescale
#print axioms HalfZero.Flex.odd_stretch
#print axioms HalfZero.Flex.even_stretch
#print axioms HalfZero.Flex.two_choices
#print axioms HalfZero.Flex.integer_test
#print axioms HalfZero.Flex.front_test
#print axioms HalfZero.Flex.front_obstruction
#print axioms HalfZero.Strips.swap_outer
#print axioms HalfZero.Strips.put_first
#print axioms HalfZero.Strips.fifteen
#print axioms HalfZero.h1_fourteen
#print axioms HalfZero.Strips.four_types
#print axioms HalfZero.Strips.seventeen
#print axioms HalfZero.h1_sixteen
#print axioms HalfZero.Projection.odd_square
#print axioms HalfZero.Projection.parity_table
#print axioms HalfZero.Projection.test_table
#print axioms HalfZero.Projection.alternative
#print axioms HalfZero.Projection.increase
#print axioms HalfZero.Projection.family
#print axioms HalfZero.Projection.square_family
#print axioms HalfZero.Runs.grow
#print axioms HalfZero.Runs.grow_cuts
#print axioms HalfZero.Runs.extend_price
#print axioms HalfZero.Runs.extend_square
#print axioms HalfZero.Runs.smaller
#print axioms HalfZero.Runs.compress
#print axioms HalfZero.Runs.first_transfer
#print axioms HalfZero.Runs.second_transfer
#print axioms HalfZero.Runs.finite_pairs
#print axioms HalfZero.Runs.bounded
#print axioms HalfZero.Runs.subset_order
#print axioms HalfZero.Runs.h1_bounded
#print axioms HalfZero.Arcs.flat
#print axioms HalfZero.Arcs.small_runs
#print axioms HalfZero.Arcs.paired_six
#print axioms HalfZero.Arcs.twelve_runs
#print axioms HalfZero.Arcs.h1_twelve_runs
#print axioms HalfZero.Fixed.full_iff
#print axioms HalfZero.Fixed.simultaneously
#print axioms HalfZero.Fixed.ordinary_iff
#print axioms HalfZero.Fixed.price_iff
#print axioms HalfZero.Fixed.obstruction
#print axioms HalfZero.Midpoint.choose
#print axioms HalfZero.Midpoint.join
#print axioms HalfZero.Midpoint.interior
#print axioms HalfZero.Midpoint.middle
#print axioms HalfZero.Midpoint.finish
#print axioms HalfZero.Midpoint.cyclic
#print axioms HalfZero.Midpoint.local_rotation
#print axioms HalfZero.Midpoint.comparable
#print axioms HalfZero.Midpoint.comparable_word
#print axioms HalfZero.Pad.uniform
#print axioms HalfZero.Pad.robust
#print axioms HalfZero.Pad.round_prefix
#print axioms HalfZero.Pad.delete
#print axioms HalfZero.Pad.fill
#print axioms HalfZero.Pad.descend
#print axioms HalfZero.Pad.h1_sparse
#print axioms HalfZero.Pad.h1_remaining
#print axioms HalfZero.Four.triple
#print axioms HalfZero.Four.repair
#print axioms HalfZero.Four.extend
#print axioms HalfZero.Four.linear
#print axioms HalfZero.Four.circular
#print axioms HalfZero.Four.circular_word
#print axioms HalfZero.Links.Route.thenDo
#print axioms HalfZero.Links.Route.close
#print axioms HalfZero.Links.rotate
#print axioms HalfZero.Links.first_mix
#print axioms HalfZero.Links.last_mix
#print axioms HalfZero.Links.first_counts
#print axioms HalfZero.Links.singleton
#print axioms HalfZero.Links.pairs
#print axioms HalfZero.Masks.Dense.safe
#print axioms HalfZero.Masks.Edges.safe
#print axioms HalfZero.Masks.Safe.left
#print axioms HalfZero.Masks.Safe.right
#print axioms HalfZero.Masks.six
#print axioms HalfZero.Masks.ends
#print axioms HalfZero.Masks.classify
#print axioms HalfZero.Masks.safe_iff
#print axioms HalfZero.Masks.sharp
#print axioms HalfZero.Masks.ten_exception
#print axioms HalfZero.Offset.descend
#print axioms HalfZero.Offset.project_seam
#print axioms HalfZero.Offset.rotate_back
#print axioms HalfZero.Offset.strict_four
#print axioms HalfZero.Offset.strict_four_word
#print axioms HalfZero.Offset.trail_square
#print axioms HalfZero.Offset.lead_square
#print axioms HalfZero.Offset.same_cuts
#print axioms HalfZero.Offset.both_squares
#print axioms HalfZero.Offset.small_squares
#print axioms HalfZero.Noise.Extra.soft
#print axioms HalfZero.Noise.Soft.shrink
#print axioms HalfZero.Noise.reverse_pieces
#print axioms HalfZero.Noise.arbitrary
#print axioms HalfZero.Noise.fixed_word
#print axioms HalfZero.Noise.aligned
#print axioms HalfZero.Noise.h1_aligned
#print axioms HalfZero.Noise.anywhere
#print axioms HalfZero.Noise.descend
#print axioms HalfZero.Noise.allowed_iff
#print axioms HalfZero.Noise.h1_isolated
#print axioms HalfZero.Peaks.fixed_word
#print axioms HalfZero.Peaks.no_odd_triple
#print axioms HalfZero.Peaks.no_even_triple
#print axioms HalfZero.Peaks.alternating
#print axioms HalfZero.Peaks.filled_square
#print axioms HalfZero.Peaks.ordinary
#print axioms HalfZero.Peaks.h1_peaks
#print axioms HalfZero.Nine.narrow
#print axioms HalfZero.Nine.room
#print axioms HalfZero.Nine.meet
#print axioms HalfZero.Nine.both_sides
#print axioms HalfZero.Nine.circular
#print axioms HalfZero.Nine.circular_word
#print axioms HalfZero.Nine.strict
#print axioms HalfZero.Nine.strict_word

#print axioms OMA.R_shuffle_square_two_cuts_R2_H1_R1.main
#print axioms HalfZero.h1_eighteen
#print axioms HalfZero.restrict_twenty
#print axioms HalfZero.Projection.family_eighteen
#print axioms HalfZero.Projection.square_family_eighteen
#print axioms HalfZero.Offset.squares_eighteen
#print axioms HalfZero.LockExample.locked
#print axioms HalfZero.LockExample.neither_site
#print axioms HalfZero.LockExample.half_split
#print axioms HalfZero.LockExample.repaired
#print axioms HalfZero.Descent.repair_iff
#print axioms HalfZero.Descent.repair_single
#print axioms HalfZero.Descent.all_scales
#print axioms HalfZero.Descent.tie_of_failure
#print axioms HalfZero.Descent.separated
#print axioms HalfZero.Descent.modular
#print axioms HalfZero.Descent.parity
#print axioms HalfZero.Descent.third_loss
#print axioms HalfZero.Descent.trailing
#print axioms HalfZero.Descent.trailing_modular
#print axioms HalfZero.Descent.single_remaining
