import TenSpec

namespace Shuf
open OMA.S_shuffle_square_two_cuts
namespace Gaps

variable {a b c d e f g h i j k : ℕ} {w : Bin}

theorem exceptional_both (hp : (a+d+e+f+g+h+k)%2=0) (ha : a%2=1) (hd : 0<d)
    (hle : d+e ≤ h+g) : Cut2 (ten a 0 0 d e f g h 0 0 k) := by
  rcases le_or_gt (d-1+e+f) (g+h+k) with le|gt
  · apply split_six (by omega) ha hd
    unfold min4
    omega
  · exact split_five hp ha hd hle gt

theorem exceptional (hp : (a+b+c+d+e+f+g+h+i+j+k)%2=0)
    (hl : bad4 a b c d) : Cut2 (ten a b c d e f g h i j k) := by
  obtain ⟨ha,rfl,rfl,hd⟩ := hl
  by_cases hr : bad4 k j i h
  · obtain ⟨hk,rfl,rfl,hh⟩ := hr
    rcases le_total (d+e) (h+g) with le|le
    · exact exceptional_both (by omega) ha hd le
    · exact ten_reverse (exceptional_both (by omega) hk hh le)
  rcases le_or_gt (i+max j h) (g+f+e+d+a) with le|gt
  · exact ten_reverse (ten_regular (by omega) hr (Or.inr ⟨rfl,rfl,le⟩))
  apply split_six (by omega) ha hd
  unfold min4
  omega

theorem all_ten (hp : (a+b+c+d+e+f+g+h+i+j+k)%2=0) :
    Cut2 (ten a b c d e f g h i j k) := by
  by_cases hl : bad4 a b c d
  · exact exceptional hp hl
  by_cases hr : bad4 k j i h
  · exact ten_reverse (exceptional (by omega) hr)
  rcases le_total (c+max b d) (i+max h j) with le|le
  · exact ten_regular hp hl (Or.inl le)
  · exact ten_reverse (ten_regular (by omega) hr (Or.inl (by omega)))

theorem exactly10 (h0 : w.count 1 = 10) (hp : w.count 0 % 2 = 0) : Cut2 w := by
  obtain ⟨a,v1,e1,h1⟩ := peel h0
  obtain ⟨b,v2,e2,h2⟩ := peel h1
  obtain ⟨c,v3,e3,h3⟩ := peel h2
  obtain ⟨d,v4,e4,h4⟩ := peel h3
  obtain ⟨e,v5,e5,h5⟩ := peel h4
  obtain ⟨f,v6,e6,h6⟩ := peel h5
  obtain ⟨g,v7,e7,h7⟩ := peel h6
  obtain ⟨h,v8,e8,h8⟩ := peel h7
  obtain ⟨i,v9,e9,h9⟩ := peel h8
  obtain ⟨j,v10,e10,h10⟩ := peel h9
  rw [e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,zeros h10] at hp ⊢
  simp [z] at hp
  have g : Cut2 (ten a b c d e f g h i j (v10.count 0)) := all_ten (by omega)
  simpa [ten,four,six,z] using g

end Gaps

theorem at_most_ten {w : Bin} (he : ∀ a, Even (w.count a)) (h : w.count 1 ≤ 10) :
    Cut2 w := by
  have hp := Nat.even_iff.mp (he 1)
  rcases eq_or_lt_of_le h with e|e
  · exact Gaps.exactly10 e (Nat.even_iff.mp (he 0))
  · exact at_most_eight he (by omega)

#print axioms at_most_ten
end Shuf
