import Marks
import Negative

/-!
Sharp minimum number of ones in a shuffle anti-square.

The witness below is Vamshi Jandhyala's U₀, from
"Shuffle anti-squares of every even length from 24", Theorem 2.
Source: https://hexagonmath.org/pdf/2612.02602v1
The lower bound addresses Remark 5. All rotations, including the
empty cut, are checked against the same definition in the statement.
-/
namespace Shuf.Gaps

def example8 : Bin :=
  [0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,1,0,0,1,0,1,1,1]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem eight_work : ¬ RotOK example8 :=
  Check.sound (by decide +kernel)

def Anti (w : Bin) : Prop := (∀ a, Even (w.count a)) ∧ ¬ RotOK w

theorem example8_anti : Anti example8 := by
  refine ⟨?_,eight_work⟩
  intro a
  fin_cases a <;> rw [Nat.even_iff] <;> decide +kernel

/-- The minimum over all lengths is exactly eight. -/
theorem minimum_ones :
    IsLeast {k : ℕ | ∃ w : Bin, Anti w ∧ w.count 1 = k} 8 := by
  constructor
  · exact ⟨example8,example8_anti,by decide +kernel⟩
  · rintro k ⟨w,⟨he,h⟩,rfl⟩
    exact anti_lb he h

#print axioms example8_anti
#print axioms minimum_ones
end Shuf.Gaps
