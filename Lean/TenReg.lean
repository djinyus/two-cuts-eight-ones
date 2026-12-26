import FourLink

namespace Shuf.Gaps
open OMA.S_shuffle_square_two_cuts
variable {q a b c d e f g h i j k : ℕ}

theorem six_tail_bound (hp : (e+f+g+h+i+j+k+q)%2 = 0)
    (hq : q+2*minGap (k+e) f g h i j ≤ e+f+g+h+i+j+k) :
    Buffer q (six e f g h i j ++ List.replicate k 0) := by
  have t : Buffer q (six (k+e) f g h i j) :=
    interval_six (by omega) (by omega)
  apply Buffer.turn
  simpa only [six,z,List.replicate_add,List.append_assoc] using t

def ten (a b c d e f g h i j k : ℕ) : Bin :=
  four a b c d ++ (six e f g h i j ++ List.replicate k 0)

def bad4 (a b c d : ℕ) := a%2=1 ∧ b=0 ∧ c=0 ∧ 0<d

theorem ten_reverse (ht : Cut2 (ten k j i h g f e d c b a)) :
    Cut2 (ten a b c d e f g h i j k) := by
  simpa [ten,four,six,z] using ht.reverse

theorem ten_regular (hp : (a+b+c+d+e+f+g+h+i+j+k)%2=0)
    (hreg : ¬bad4 a b c d)
    (hle : c + max b d ≤ i + max h j ∨
      (i=0 ∧ j=0 ∧ c + max b d ≤ e+f+g+h+k)) :
    Cut2 (ten a b c d e f g h i j k) := by
  obtain ⟨q,hq,hb⟩ := four_link hreg
  have hpa := hq.parity
  simp [four,z] at hpa
  unfold ten
  rcases hq with hq|hq
  · apply right_buffer hq
    have hm := (minGap_spec (k+e) f g h i j).1
    apply six_tail_bound (by omega)
    omega
  · apply left_buffer hq
    have hm := (minGap_spec (e+k) j i h g f).1
    have hb' : Buffer q (six k j i h g f ++ List.replicate e 0) :=
      six_tail_bound (by omega) (by omega)
    simpa [six,z] using hb'

#print axioms ten_regular
end Shuf.Gaps
