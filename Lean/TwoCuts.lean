import Many
import Examples
import CutAudit
import Double

/-! # Main results and their logical dependencies

The first five declarations are independent of the conjecture. The final
equivalence records precisely what would be required to solve it.
-/

#print axioms Shuf.Gaps.at_most_six
#print axioms Shuf.Gaps.minimum_ones
#print axioms Shuf.goal_ten
#print axioms Shuf.Potential.sharp_cone
#print axioms Shuf.Potential.abundant

namespace Shuf
open OMA.S_shuffle_square_two_cuts OMA.R_shuffle_square_two_cuts_R2

/-- All the currently open conditions, assembled in one statement. -/
theorem conjecture_iff : Conjecture ↔ H1 ∧ H2 :=
  ⟨Audit.converse, fun h => OMA.R_shuffle_square_two_cuts_R2.main h.1 h.2⟩

#print axioms conjecture_iff
end Shuf
