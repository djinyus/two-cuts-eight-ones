import FourLink

namespace Shuf.Gaps
open OMA.S_shuffle_square_two_cuts
variable {q s a b c d : ℕ}

lemma turn4 (q s a b c : ℕ) :
    Buffer q (four s a b c) ↔ Buffer q (four a b c s) := by
  let p := z s [1]
  let r := z a (1::z b (1::z c [1]))
  have g : Buffer q (p++r) ↔ Buffer q (r++p) := ⟨Buffer.turn,Buffer.turn⟩
  simpa only [four,p,r,z,List.append_assoc,List.nil_append,List.cons_append] using g

lemma four_miss (hp : (s+q+a+b+c)%2 = 0) (h : ¬ Buffer q (four s a b c)) :
    ¬ (a+b+c ≤ s+q+2*a ∧ a+b+c ≤ s+q+2*c ∧ q+c ≤ s+a+b) := by
  intro hc
  have g := inside4 (b:=a) (c:=b) (d:=c) (min a c) b (by omega) (by omega) le_rfl
  exact h (g.toBuffer (s:=s) (by omega) (by omega) (by omega))

def min4 (s a b c : ℕ) : ℕ := min (min s a) (min b c)

theorem interval_four (hp : (s+q+a+b+c)%2 = 0)
    (hq : q+2*min4 s a b c ≤ s+a+b+c) : Buffer q (four s a b c) := by
  by_contra ht
  have b0 := four_miss (by omega) ht
  rw [turn4] at ht
  have b1 := four_miss (by omega) ht
  rw [turn4] at ht
  have b2 := four_miss (by omega) ht
  rw [turn4] at ht
  have b3 := four_miss (by omega) ht
  unfold min4 at hq
  omega

theorem four_tail (hp : (s+a+b+c+d+q)%2 = 0)
    (hq : q+2*min4 (d+s) a b c ≤ s+a+b+c+d) :
    Buffer q (four s a b c ++ List.replicate d 0) := by
  have ptr : Buffer q (four (d+s) a b c) := interval_four (by omega) (by omega)
  apply Buffer.turn
  simpa only [four,z,List.replicate_add,List.append_assoc] using ptr

#print axioms interval_four
end Shuf.Gaps
