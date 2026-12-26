import Gaps

/-! Rotations with prescribed initial queue. The inside five gaps
supply an interleaving with L excess zeros at one end and R at the
other. A cut through the remaining gap balances those two excesses
against the incoming queue of q zeros. -/
namespace Shuf
open OMA.S_shuffle_square_two_cuts
variable {α : Type} {x y w : List α}

theorem Weave.join {r s v : List α} (g : Weave x y w) (h : Weave r s v) :
    Weave (x++r) (y++s) (w++v) := by
  induction g with
  | nil => exact h
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih

theorem Weave.reverse (g : Weave x y w) :
    Weave x.reverse y.reverse w.reverse := by
  induction g with
  | nil => exact .nil
  | @left a _ _ _ _ ih =>
    rw [List.reverse_cons,List.reverse_cons]
    simpa using ih.join (Weave.left (a:=a) .nil)
  | @right a _ _ _ _ ih =>
    rw [List.reverse_cons,List.reverse_cons]
    simpa using ih.join (Weave.right (a:=a) .nil)

namespace Gaps

def Buffer (q : ℕ) (w : Bin) : Prop :=
  ∃ x y, w = x ++ y ∧ Run (List.replicate q 0) (y ++ x) []

variable {q s a b c d e L R : ℕ}

theorem Buffer.turn {u v : Bin} (g : Buffer q (u++v)) : Buffer q (v++u) := by
  obtain ⟨x,y,h,r⟩ := g
  rcases List.append_eq_append_iff.mp h with ⟨t,xt,bt⟩ | ⟨t,ha,yt⟩
  · subst x v
    exact ⟨t,y++u, by simp, by simpa using r⟩
  · subst u y
    exact ⟨v++x,t, by simp, by simpa using r⟩

lemma turn6 (q s a b c d e : ℕ) :
    Buffer q (six s a b c d e) ↔ Buffer q (six a b c d e s) := by
  let p := z s [1]
  let r := z a (1::z b (1::z c (1::z d (1::z e [1]))))
  have g : Buffer q (p++r) ↔ Buffer q (r++p) := ⟨Buffer.turn,Buffer.turn⟩
  simpa only [six,p,r,z,List.append_assoc,List.nil_append,List.cons_append] using g

def Inside (L R : ℕ) (w : Bin) : Prop :=
  ∃ x, Weave (x ++ List.replicate R 0) (z L x) w

theorem Inside.reverse {v : Bin} (h : Inside L R v) : Inside R L v.reverse := by
  obtain ⟨x,g⟩ := h
  exact ⟨x.reverse,by simpa [z] using g.reverse.flip⟩

theorem Inside.mirror (h : Inside L R (six 0 a b c d e)) :
    Inside R L (six 0 e d c b a) := by
  simpa [six,z] using h.reverse

theorem Inside.toBuffer {v : Bin} (h : Inside L R v)
    (hp : (s+q+L+R)%2=0) (lo : L+R ≤ s+q) (hi : q+R ≤ s+L) :
    Buffer q (z s v) := by
  obtain ⟨x,g⟩ := h
  let i := (s+L-(q+R))/2
  let j := (s+q-(L+R))/2
  have hs : s = R+(i+j) := by unfold i j; omega
  have he : j+L = q+i := by unfold i j; omega
  refine ⟨List.replicate R 0,z (i+j) v,?_,?_⟩
  · rw [hs,← z_z]
    rfl
  · have endw : Weave ([] : Bin) (List.replicate R 0) (List.replicate R 0) :=
      by simpa [z] using addzeros 0 R .nil
    have h' := (addzeros i j g).join endw
    simp only [List.append_nil,z_z,he] at h'
    apply finish (x:=z i (x++List.replicate R 0))
    simpa only [z,List.replicate_add,List.append_assoc] using h'

theorem top (i j l r t u : ℕ)
    (ha : a = i+l) (hb : b = j+r) (hd : d = t+i) (he : e = u+j) :
    Inside (l+(r+c)) (t+u) (six 0 a b c d e) := by
  have g := red (addzeros i l (red (addzeros j r (red (addzeros 0 c
    (blue (addzeros t i (blue (addzeros u j (blue .nil))))))))))
  simp only [z_z,Nat.zero_add] at g
  subst a b d e
  exact ⟨1::z i (1::z j [1]),by simpa [z,six] using g⟩

theorem fold (A B u D E l r v w : ℕ)
    (ha : a = A+l) (hb : b = B+r)
    (hc : c = u+A) (hd : d = D+v) (he : e = E+w)
    (hz : B+(u+D) = v+w) :
    Inside (l+r) E (six 0 a b c d e) := by
  have g := red (addzeros A l (red (addzeros B r (blue (addzeros u A
    (blue (addzeros D v (red (addzeros E w (blue .nil))))))))))
  simp only [z_z,hz] at g
  subst a b c d e
  exact ⟨1::z A (1::z (v+w) [1]),by simpa [z,six] using g⟩

end Gaps
end Shuf
