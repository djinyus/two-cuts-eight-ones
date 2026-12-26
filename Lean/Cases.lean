import Arithmetic
namespace Shuf.Gaps
variable {s a b c d e : ℕ}

theorem no_dom (hp : (s+a+b+c+d+e)%2 = 0) (h : ¬ RotOK (six s a b c d e)) :
    s < c+(a-d)+(d-a)+(b-e)+(e-b) := by
  by_contra! h'
  exact h (Dom hp h')

/-- Three consecutive gaps strictly exceed their opposites. Reflect if
necessary so the first of the three smaller gaps does not exceed the last. -/
theorem ordered (hp : (s+a+b+c+d+e)%2 = 0)
    (hs : c < s) (ha : d < a) (hb : e < b) (hce : c ≤ e) :
    RotOK (six s a b c d e) := by
  by_contra ht
  have t₀ := ht
  rw [rot6] at ht
  have t₁ := ht
  rw [rot6] at ht
  have t₂ := ht
  have j₀ := no_dom hp t₀
  have j₁ := no_dom (by omega) t₁
  have j₂ := no_dom (by omega) t₂
  by_cases k : e ≤ a+s+c
  · apply t₂
    apply Fold <;> omega
  by_cases g : d ≤ s
  · rw [rot6] at t₂
    apply t₂
    apply Fold <;> omega
  · rw [refl6] at t₁
    apply t₁
    apply Fold <;> omega

theorem trio (hp : (s+a+b+c+d+e)%2 = 0)
    (hs : c < s) (ha : d < a) (hb : e < b) : RotOK (six s a b c d e) := by
  rcases le_total c e with g|g
  · exact ordered hp hs ha hb g
  · rw [rot6,rot6,refl6]
    exact ordered (by omega) hb ha hs g

/-- In the alternating case sort the three smaller gaps by a dihedral move. -/
theorem small_ordered (hp : (s+a+b+c+d+e)%2 = 0) (hs : c < s) (ha : a < d)
    (hb : e < b) (hac : a ≤ c) (hce : c ≤ e) : RotOK (six s a b c d e) := by
  by_contra ht
  have t₂ := ht
  rw [rot6,rot6] at t₂
  have j₂ := no_dom (by omega) t₂
  apply ht
  apply Fold <;> omega

theorem alternate (hp : (s+a+b+c+d+e)%2 = 0)
    (hs : c < s) (ha : a < d) (hb : e < b) : RotOK (six s a b c d e) := by
  have h : (a ≤ c ∧ c ≤ e) ∨ (e ≤ c ∧ c ≤ a) ∨ (c ≤ e ∧ e ≤ a) ∨
      (a ≤ e ∧ e ≤ c) ∨ (e ≤ a ∧ a ≤ c) ∨ (c ≤ a ∧ a ≤ e) := by omega
  rcases h with g|g|g|g|g|g
  · exact small_ordered hp hs ha hb g.1 g.2
  · rw [refl6]
    apply small_ordered <;> omega
  · rw [rot6,rot6]
    apply small_ordered <;> omega
  · rw [rot6,rot6,refl6]
    apply small_ordered <;> omega
  · rw [rot6,rot6,rot6,rot6]
    apply small_ordered <;> omega
  · rw [rot6,rot6,rot6,rot6,refl6]
    apply small_ordered <;> omega

theorem all_six (hp : (s+a+b+c+d+e)%2 = 0) : RotOK (six s a b c d e) := by
  by_contra ht
  have t0 := ht
  have j0 := no_dom (by omega) t0
  rw [rot6] at ht
  have t1 := ht
  have j1 := no_dom (by omega) t1
  rw [rot6] at ht
  have t2 := ht
  have j2 := no_dom (by omega) t2
  rw [rot6] at ht
  have t3 := ht
  have j3 := no_dom (by omega) t3
  rw [rot6] at ht
  have t4 := ht
  have j4 := no_dom (by omega) t4
  rw [rot6] at ht
  have t5 := ht
  have j5 := no_dom (by omega) t5
  have nt : s ≠ c ∧ a ≠ d ∧ b ≠ e := by omega
  clear j0 j1 j2 j3 j4 j5
  rcases lt_or_gt_of_ne nt.1 with h₀|h₀ <;>
    rcases lt_or_gt_of_ne nt.2.1 with h₁|h₁ <;>
    rcases lt_or_gt_of_ne nt.2.2 with h₂|h₂
  · exact t3 (trio (by omega) (by omega) (by omega) (by omega))
  · exact t2 (trio (by omega) (by omega) (by omega) (by omega))
  · exact t1 (alternate (by omega) (by omega) (by omega) (by omega))
  · exact t1 (trio (by omega) (by omega) (by omega) (by omega))
  · exact t4 (trio (by omega) (by omega) (by omega) (by omega))
  · exact t0 (alternate (by omega) (by omega) (by omega) (by omega))
  · exact t5 (trio (by omega) (by omega) (by omega) (by omega))
  · exact t0 (trio (by omega) (by omega) (by omega) (by omega))

#print axioms all_six
end Shuf.Gaps
