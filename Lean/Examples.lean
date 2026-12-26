import Minimum

/-! Further obstructions with only two circular runs longer than two. -/
namespace Shuf.Gaps

def obstruction1 : Bin :=
  [0,0,0,0,0,0,1,1,0,0,1,1,0,1,0,0,0,0,0,0,0,0,0,0,1,0,1,1,0,0,1,1]

def obstruction2 : Bin :=
  [0,0,0,0,0,0,0,0,0,0,1,0,0,1,1,0,0,1,1,0,0,0,0,0,1,1,0,0,1,1,0,1]

set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem example1_anti : Anti obstruction1 := by
  refine ⟨?_,Check.sound (by decide +kernel)⟩
  intro a
  fin_cases a <;> rw [Nat.even_iff] <;> decide +kernel

theorem example2_anti : Anti obstruction2 := by
  refine ⟨?_,Check.sound (by decide +kernel)⟩
  intro a
  fin_cases a <;> rw [Nat.even_iff] <;> decide +kernel

#print axioms example1_anti
#print axioms example2_anti
end Shuf.Gaps
