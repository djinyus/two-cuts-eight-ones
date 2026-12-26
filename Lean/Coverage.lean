import Region

/-! No execution oracle is used. Each of the five inequality regions
is checked by Lean. The choice of where to start is made by minimizing
the sum of two adjacent gaps. -/
namespace Shuf.Gaps
variable {q s a b c d e : ℕ}

def Miss (q s a b c d e : ℕ) : Prop :=
  ¬ DC q s a b c d e ∧ ¬ FC q s a b c d e ∧ ¬ GC q s a b c d e

theorem miss (hp : (s+q+a+b+c+d+e)%2 = 0) (h : ¬ Buffer q (six s a b c d e)) :
    Miss q s a b c d e :=
  ⟨fun g => h (useD hp g),fun g => h (useF hp g),fun g => h (useG hp g)⟩

theorem regions (hs : q+d+e ≤ s+a+b+c ∧ d+e ≤ s+a ∧ d+e ≤ a+b ∧ d+e ≤ b+c ∧ e ≤ c ∧ d ≤ s)
    (b0 : Miss q s a b c d e)
    (b1 : Miss q a b c d e s)
    (b2 : Miss q b c d e s a)
    (b3 : Miss q c d e s a b)
    (b4 : Miss q d e s a b c)
    (b5 : Miss q e s a b c d) : False := by
  have split : (d ≤ a ∧ e ≤ b ∧ c < s) ∨
      (d ≤ a ∧ e ≤ b ∧ s = c) ∨
      (d ≤ a ∧ e ≤ b ∧ s < c) ∨
      (a ≤ d ∧ e ≤ b) ∨
      (d ≤ a ∧ b ≤ e) := by omega
  rcases split with h | h | h | h | h
  · exact sectionc₁ hs h b0.1 b2.2.1 b1.2.1 b2.2.2 b4.2.1 b5.2.2
  · exact sectionc₂ hs h b1.1 b2.1 b0.1
  · exact sectionc₃ hs h b4.2.1 b3.2.1 b3.1 b1.1 b2.2.2 b0.1
  · exact sectionc₄ hs h b2.2.2 b4.2.1 b3.1 b2.1 b0.1
  · exact sectionc₅ hs h b1.1 b3.1 b1.2.1 b0.1 b5.2.2

def minGap (s a b c d e : ℕ) : ℕ :=
  min (s+a) (min (a+b) (min (b+c) (min (c+d) (min (d+e) (e+s)))))

theorem minGap_spec (s a b c d e : ℕ) :
    let m := minGap s a b c d e
    (m ≤ s+a ∧ m ≤ a+b ∧ m ≤ b+c ∧ m ≤ c+d ∧ m ≤ d+e ∧ m ≤ e+s) ∧
    (m = d+e ∨ m = e+s ∨ m = s+a ∨ m = a+b ∨ m = b+c ∨ m = c+d) := by
  unfold minGap
  omega

theorem interval_six (hp : (s+q+a+b+c+d+e)%2 = 0)
    (hq : q + 2 * minGap s a b c d e ≤ s+a+b+c+d+e) :
    Buffer q (six s a b c d e) := by
  by_contra ht
  have b0 := miss (by omega) ht
  rw [turn6] at ht
  have b1 := miss (by omega) ht
  rw [turn6] at ht
  have b2 := miss (by omega) ht
  rw [turn6] at ht
  have b3 := miss (by omega) ht
  rw [turn6] at ht
  have b4 := miss (by omega) ht
  rw [turn6] at ht
  have b5 := miss (by omega) ht
  obtain ⟨hl,hm⟩ := minGap_spec s a b c d e
  rcases hm with hm|hm|hm|hm|hm|hm
  · exact regions (by omega) b0 b1 b2 b3 b4 b5
  · exact regions (by omega) b1 b2 b3 b4 b5 b0
  · exact regions (by omega) b2 b3 b4 b5 b0 b1
  · exact regions (by omega) b3 b4 b5 b0 b1 b2
  · exact regions (by omega) b4 b5 b0 b1 b2 b3
  · exact regions (by omega) b5 b0 b1 b2 b3 b4

theorem one_gap (hp : (s+q+a+b+c+d+e)%2 = 0)
    (hq : q ≤ s ∨ q ≤ a ∨ q ≤ b ∨ q ≤ c ∨ q ≤ d ∨ q ≤ e) :
    Buffer q (six s a b c d e) := by
  have hl := (minGap_spec s a b c d e).1
  apply interval_six hp
  omega

#print axioms interval_six
#print axioms one_gap
end Shuf.Gaps
