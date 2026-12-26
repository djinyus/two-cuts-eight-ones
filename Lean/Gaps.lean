import Ring

/-! A circular binary word with six marked letters is specified by its
six intervening zero counts. See V. Jandhyala, Shuffle anti-squares of
every even length from 24 (Hexagon 2612.02602v1), Remark 5. We construct
two particular forms of interleaving and prove that they suffice. -/

namespace Shuf.Gaps
open OMA.S_shuffle_square_two_cuts
variable {s a b c d e i j k l : ℕ}

def z (n : ℕ) (w : Bin) : Bin := List.replicate n 0 ++ w

def six (s a b c d e : ℕ) : Bin :=
  z s (1::z a (1::z b (1::z c (1::z d (1::z e [1])))))

def four (s a b c : ℕ) : Bin :=
  z s (1::z a (1::z b (1::z c [1])))

def two (s a : ℕ) : Bin := z s (1::z a [1])

lemma z_zero (w : Bin) : z 0 w = w := rfl
lemma z_z (m n : ℕ) (w : Bin) : z m (z n w) = z (m+n) w := by
  simp only [z,List.replicate_add,List.append_assoc]

lemma addzeros {x y w : Bin} (p q : ℕ) (h : Weave x y w) :
    Weave (z p x) (z q y) (z (p+q) w) := by
  rw [← z_z]
  induction p with
  | zero =>
    simp only [z_zero]
    induction q with
    | zero => exact h
    | succ q ih =>
      simp only [z,List.replicate_succ,List.cons_append] at *
      exact .right ih
  | succ p ih =>
    simp only [z,List.replicate_succ,List.cons_append] at *
    exact .left ih

lemma red {x y w : Bin} (h : Weave x y w) : Weave (1::x) y (1::w) := .left h
lemma blue {x y w : Bin} (h : Weave x y w) : Weave x (1::y) (1::w) := .right h

lemma rot6 (s a b c d e : ℕ) :
    RotOK (six s a b c d e) ↔ RotOK (six a b c d e s) := by
  let p := z s [1]
  let q := z a (1::z b (1::z c (1::z d (1::z e [1]))))
  have g : RotOK (p++q) ↔ RotOK (q++p) := ⟨RotOK.turn,RotOK.turn⟩
  simpa only [six,p,q,z,List.append_assoc,List.nil_append,List.cons_append] using g

lemma refl6 (s a b c d e : ℕ) :
    RotOK (six s a b c d e) ↔ RotOK (six s e d c b a) := by
  have swap (w : Bin) : RotOK w → RotOK w.reverse := by
    rintro ⟨x,y,rfl,h⟩
    refine ⟨y.reverse,x.reverse,by simp,?_⟩
    rw [square_iff_run] at h ⊢
    simpa using h.back
  have rev (a b c d e : ℕ) (h : RotOK (six s a b c d e)) :
      RotOK (six s e d c b a) := by
    have r := swap _ h
    let u : Bin := 1::z e (1::z d (1::z c (1::z b (1::z a [1]))))
    have ht : RotOK (u ++ List.replicate s 0) := by simpa [u,z,six] using r
    exact ht.turn
  exact ⟨rev a b c d e,rev e d c b a⟩

lemma rot4 (s a b c : ℕ) : RotOK (four s a b c) ↔ RotOK (four a b c s) := by
  let p := z s [1]
  let q := z a (1::z b (1::z c [1]))
  have g : RotOK (p++q) ↔ RotOK (q++p) := ⟨RotOK.turn,RotOK.turn⟩
  simpa only [four,p,q,z,List.append_assoc,List.nil_append,List.cons_append] using g

lemma rot2 (s a : ℕ) : RotOK (two s a) ↔ RotOK (two a s) := by
  let p := z s [1]
  let q := z a [1]
  have g : RotOK (p++q) ↔ RotOK (q++p) := ⟨RotOK.turn,RotOK.turn⟩
  simpa only [two,p,q,z,List.append_assoc,List.nil_append,List.cons_append] using g

lemma from_split {u x : Bin} {p q : ℕ} (e : s = p+q)
    (h : Weave x x (z p u ++ List.replicate q 0)) : RotOK (z s u) := by
  refine ⟨List.replicate q 0,z p u,?_,(square_iff_weave _).mpr ⟨_,h⟩⟩
  rw [e,Nat.add_comm,← z_z]
  rfl
end Shuf.Gaps
