import Gaps

/-! Explicit splits of the zero runs. In diagram order the marked ones
go to AAABBB or AABBAB for six marks, AABB for four, and AB for two.
Letters A and B label the two subsequences. -/
namespace Shuf.Gaps
open OMA.S_shuffle_square_two_cuts
variable {s a b c d e : ℕ}

theorem diagonal6 (m i j l r t u : ℕ)
    (hs : s = 2*m+l+r+c+t+u) (ha : a = i+l) (hb : b = j+r)
    (hd : d = t+i) (he : e = u+j) : RotOK (six s a b c d e) := by
  have g := addzeros (m+(l+(r+c))) m (red
    (addzeros i l (red
    (addzeros j r (red
    (addzeros 0 c (blue
    (addzeros t i (blue
    (addzeros u j (blue
    (addzeros 0 (t+u) .nil))))))))))))
  simp only [z_z,z_zero,Nat.zero_add] at g
  subst a b d e
  unfold six
  apply from_split (p:=m+(l+(r+c))+m) (q:=t+u) (x:=z (m+(l+(r+c)))
    (1::z i (1::z j (1::z (t+u) [])))) (by omega)
  simpa [z] using g

theorem folded6 (m A B u D E l r v w : ℕ)
    (hs : s = 2*m+l+r+E) (ha : a = A+l) (hb : b = B+r)
    (hc : c = u+A) (hd : d = D+v) (he : e = E+w)
    (hz : B+(u+D) = v+w) : RotOK (six s a b c d e) := by
  have g := addzeros (m+(l+r)) m (red
    (addzeros A l (red
    (addzeros B r (blue
    (addzeros u A (blue
    (addzeros D v (red
    (addzeros E w (blue
    (addzeros 0 E .nil))))))))))))
  simp only [z_z,z_zero,Nat.zero_add,hz] at g
  subst a b c d e
  unfold six
  apply from_split (p:=m+(l+r)+m) (q:=E) (x:=z (m+(l+r))
    (1::z A (1::z (v+w) (1::z E [])))) (by omega)
  simpa [z] using g

theorem diagonal4 (m i l t : ℕ)
    (hs : s = 2*m+l+b+t) (ha : a = i+l) (hc : c = t+i) :
    RotOK (four s a b c) := by
  have g := addzeros (m+(l+b)) m (red
    (addzeros i l (red
    (addzeros 0 b (blue
    (addzeros t i (blue
    (addzeros 0 t .nil))))))))
  simp only [z_z,z_zero,Nat.zero_add] at g
  subst a c
  unfold four
  apply from_split (p:=m+(l+b)+m) (q:=t) (x:=z (m+(l+b)) (1::z i (1::z t []))) (by omega)
  simpa [z] using g

theorem diagonal2 (m : ℕ) (hs : s = 2*m+a) : RotOK (two s a) := by
  have g := addzeros (m+a) m (red
    (addzeros 0 a (blue
    (addzeros 0 0 .nil))))
  simp only [z_z,z_zero,Nat.zero_add,Nat.add_zero] at g
  unfold two
  apply from_split (p:=m+a+m) (q:=0) (x:=z (m+a) [1]) (by omega)
  simpa [z] using g

end Shuf.Gaps
