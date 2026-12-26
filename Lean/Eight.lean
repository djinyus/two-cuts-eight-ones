import TwoMarks
import Marks

namespace Shuf
open OMA.S_shuffle_square_two_cuts
namespace Gaps

variable {a b c d e f g h i q : ℕ} {w : Bin}

theorem six_tail (hp : (c+d+e+f+g+h+i+q)%2 = 0)
    (hq : q ≤ h ∨ q ≤ 1) :
    Buffer q (six c d e f g h ++ List.replicate i 0) := by
  have t : Buffer q (six (i+c) d e f g h) :=
    one_gap (by omega) (by omega)
  apply Buffer.turn
  simpa only [six,z,List.replicate_add,List.append_assoc] using t

def eight (a b c d e f g h i : ℕ) : Bin :=
  two a b ++ (six c d e f g h ++ List.replicate i 0)

theorem eight_right (hp : (a+b+c+d+e+f+g+h+i)%2 = 0) (hle : b ≤ h) :
    Cut2 (eight a b c d e f g h i) := by
  unfold eight
  rcases le_total a b with hab|hab
  · exact right_buffer (two_forward hab) (six_tail (by omega) (by omega))
  · apply left_buffer (two_backward hab)
    have p : Buffer ((a-b)%2) (six i h g f e d ++ List.replicate c 0) :=
      six_tail (by omega) (by omega)
    simpa [six,z] using p

theorem all_eight (hp : (a+b+c+d+e+f+g+h+i)%2 = 0) :
    Cut2 (eight a b c d e f g h i) := by
  rcases le_total b h with hle|hle
  · exact eight_right hp hle
  · have g' : Cut2 (eight i h g f e d c b a) := eight_right (by omega) hle
    simpa [eight,six,two,z] using g'.reverse

theorem exactly8 (h0 : w.count 1 = 8) (hp : w.count 0 % 2 = 0) : Cut2 w := by
  obtain ⟨a,v1,e1,h1⟩ := peel h0
  obtain ⟨b,v2,e2,h2⟩ := peel h1
  obtain ⟨c,v3,e3,h3⟩ := peel h2
  obtain ⟨d,v4,e4,h4⟩ := peel h3
  obtain ⟨e,v5,e5,h5⟩ := peel h4
  obtain ⟨f,v6,e6,h6⟩ := peel h5
  obtain ⟨g,v7,e7,h7⟩ := peel h6
  obtain ⟨h,v8,e8,h8⟩ := peel h7
  rw [e1,e2,e3,e4,e5,e6,e7,e8,zeros h8] at hp ⊢
  simp [z] at hp
  have g : Cut2 (eight a b c d e f g h (v8.count 0)) := all_eight (by omega)
  simpa [eight,two,six,z] using g

end Gaps

theorem RotOK.cut {w : Bin} (h : RotOK w) : Cut2 w := by
  obtain ⟨a,b,rfl,h⟩ := h
  exact ⟨a,b,[],by simp,Or.inl (by simpa using h)⟩

theorem at_most_eight {w : Bin} (he : ∀ a, Even (w.count a)) (h : w.count 1 ≤ 8) :
    Cut2 w := by
  have hp := Nat.even_iff.mp (he 1)
  rcases eq_or_lt_of_le h with e|e
  · exact Gaps.exactly8 e (Nat.even_iff.mp (he 0))
  · exact (Gaps.at_most_six he (by omega)).cut

#print axioms at_most_eight
end Shuf
