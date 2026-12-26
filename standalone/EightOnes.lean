import Mathlib

/-!
# Eight ones are necessary and sufficient for an even binary shuffle anti-square

The conjectural case of six or fewer ones comes from V. Jandhyala,
Shuffle anti-squares of every even length from 24, Remark 5.
The example with eight ones is his U₀. We certify it independently.
Project account djinyus, developed with Codex (GPT-6).

A weave partitions a word into two subsequences in their original order.
The proof of at_most_six uses two interleavings of the ones, sorted by
comparisons between opposite zero gaps. The upper bound checks queues.
-/
namespace EightOnes
abbrev Bin := List (Fin 2)

section
variable {α : Type} {x y w : List α}

inductive Weave : List α → List α → List α → Prop
  | nil : Weave [] [] []
  | left {a : α} {x y w} : Weave x y w → Weave (a::x) y (a::w)
  | right {a : α} {x y w} : Weave x y w → Weave x (a::y) (a::w)

theorem Weave.flip (h : Weave x y w) : Weave y x w := by
  induction h with
  | nil => exact .nil
  | left _ ih => exact .right ih
  | right _ ih => exact .left ih

theorem Weave.size (h : Weave x y w) : w.length = x.length+y.length := by
  induction h <;> simp only [List.length_cons,List.length_nil] <;> omega

theorem Weave.rev (h : Weave x y w) : Weave x.reverse y.reverse w.reverse := by
  have snoc {u v t : List α} (g : Weave u v t) (b : α) : Weave (u++[b]) v (t++[b]) := by
    induction g with
    | nil => exact .left .nil
    | left _ ih => exact .left ih
    | right _ ih => exact .right ih
  induction h with
  | nil => exact .nil
  | @left a _ _ _ _ ih => simpa only [List.reverse_cons] using snoc ih a
  | @right a _ _ _ _ ih => simpa only [List.reverse_cons] using (snoc ih.flip a).flip

def RotOK (w : List α) : Prop :=
  ∃ x y : List α, w = x ++ y ∧ ∃ t, Weave t t (y ++ x)

theorem RotOK.turn {a b : List α} (g : RotOK (a++b)) : RotOK (b++a) := by
  obtain ⟨x,y,h,r⟩ := g
  rcases List.append_eq_append_iff.mp h with ⟨t,xt,bt⟩ | ⟨t,ha,yt⟩
  · subst x b
    exact ⟨t,y++a, by simp, by simpa using r⟩
  · subst a y
    exact ⟨b++x,t, by simp, by simpa using r⟩

end

/-! A circular binary word with six marked letters is specified by its
six intervening zero counts. See V. Jandhyala, Shuffle anti-squares of
every even length from 24 (Hexagon 2612.02602v1), Remark 5. We construct
two particular forms of interleaving and prove that they suffice. -/

namespace Gaps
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
    obtain ⟨t, ht⟩ := h
    exact ⟨t.reverse, by simpa using ht.rev⟩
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
  refine ⟨List.replicate q 0,z p u,?_,⟨_,h⟩⟩
  rw [e,Nat.add_comm,← z_z]
  rfl
end Gaps

/-! Explicit splits of the zero runs. In diagram order the marked ones
go to AAABBB or AABBAB for six marks, AABB for four, and AB for two.
Letters A and B label the two subsequences. -/
namespace Gaps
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

end Gaps

namespace Gaps
variable {s a b c d e : ℕ}

theorem Dom (hp : (s+a+b+c+d+e)%2 = 0)
    (h : c+(a-d)+(d-a)+(b-e)+(e-b) ≤ s) : RotOK (six s a b c d e) := by
  apply diagonal6 ((s-(c+(a-d)+(d-a)+(b-e)+(e-b)))/2)
    (min a d) (min b e) (a-d) (b-e) (d-a) (e-b) <;> omega

/-- Fill the two middle zero counts for the pattern AABBAB.
B and r split the second gap, D and v the fourth, E and w the fifth.
The unassigned part of the outside gap must be an even number. -/
theorem fill {t u : ℕ} (hbe : 0 < b+e) (hu : u ≤ d+e)
    (h₁ : b+u ≤ e+t+d) (h₂ : e ≤ b+u+t+d) (hp : (t+b+u+d+e)%2 = 0) :
    ∃ m B D E r v w : ℕ, t = 2*m+r+E ∧ b = B+r ∧ d = D+v ∧
      e = E+w ∧ B+(u+D) = v+w := by
  by_cases lo : e+d ≤ b+u
  · exact ⟨(t-(b+u-(e+d)))/2,e+d-u,0,0,b+u-(e+d),d,e,by omega⟩
  by_cases hi : b+u+d ≤ e
  · exact ⟨(t-(e-(b+u+d)))/2,b,d,e-(b+u+d),0,0,b+u+d,by omega⟩
  by_cases he : 0 < e
  · let D := (e+d-(b+u))/2
    exact ⟨t/2,b,D,t%2,0,d-D,e-t%2,by unfold D; omega⟩
  · let D := (e+d+1-(b+u))/2
    exact ⟨t/2,b-t%2,D,0,t%2,d-D,e,by unfold D; omega⟩

theorem Fold (hp : (s+a+b+c+d+e)%2 = 0) (hbe : 0 < b+e)
    (hl : a-c ≤ s) (hu : c-a ≤ d+e)
    (h₁ : b+(c-a)+(a-c) ≤ e+s+d) (h₂ : e+(a-c) ≤ b+(c-a)+s+d) :
    RotOK (six s a b c d e) := by
  obtain ⟨m,B,D,E,r,v,w,h₀,hb,hd,he,hz⟩ :=
    fill (t:=s-(a-c)) hbe hu (by omega) (by omega) (by omega)
  exact folded6 m (min a c) B (c-a) D E (a-c) r v w (by omega)
    (by omega) hb (by omega) hd he hz

theorem all_two (h : (s+a)%2 = 0) : RotOK (two s a) := by
  by_cases k : a ≤ s
  · exact diagonal2 ((s-a)/2) (by omega)
  · exact (rot2 _ _).mpr (diagonal2 ((a-s)/2) (by omega))

theorem all_four (h : (s+a+b+c)%2 = 0) : RotOK (four s a b c) := by
  have work {s a b c : ℕ} (hp : (s+a+b+c)%2 = 0)
      (g : b + (a-c) + (c-a) ≤ s) : RotOK (four s a b c) := by
    apply diagonal4 ((s-(b+(a-c)+(c-a)))/2) (min a c) (a-c) (c-a) <;> omega
  by_contra ht
  have f (p q r t : ℕ) (g : ¬ RotOK (four p q r t)) (hp : (p+q+r+t)%2 = 0) :
      p < r+(q-t)+(t-q) := by
    by_contra! h'
    exact g (work hp h')
  have d₀ := f _ _ _ _ ht h
  rw [rot4] at ht
  have d₁ := f _ _ _ _ ht (by omega)
  rw [rot4] at ht
  have d₂ := f _ _ _ _ ht (by omega)
  rw [rot4] at ht
  have d₃ := f _ _ _ _ ht (by omega)
  omega
end Gaps

namespace Gaps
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

end Gaps

/-! No even binary word with six or fewer ones can be a shuffle anti-square. -/
namespace Gaps
variable {w : Bin} {n : ℕ}

theorem peel (h : w.count 1 = n+1) : ∃ a v, w = z a (1::v) ∧ v.count 1 = n := by
  induction w with
  | nil => simp at h
  | cons d w ih =>
    fin_cases d
    · obtain ⟨a,v,hw,hv⟩ := ih (by simpa [List.count_cons] using h)
      exact ⟨a+1,v,by rw [hw]; simp [z,List.replicate_succ],hv⟩
    · exact ⟨0,w,rfl,by simpa [List.count_cons] using h⟩

theorem zeros (h : w.count 1 = 0) : w = List.replicate (w.count 0) 0 := by
  induction w with
  | nil => rfl
  | cons d w ih =>
    fin_cases d
    · have he := ih (by simpa [List.count_cons] using h)
      simpa [List.count_cons,List.replicate_succ] using congrArg (List.cons (0:Fin 2)) he
    · simp at h

theorem turn_tail {s t : ℕ} (h : RotOK (z (t+s) w)) :
    RotOK (z s w ++ List.replicate t 0) := by
  rw [← z_z] at h
  exact RotOK.turn (a:=List.replicate t 0) (b:=z s w) h

theorem exactly2 (h0 : w.count 1 = 2) (hp : w.count 0 % 2 = 0) : RotOK w := by
  obtain ⟨s,v1,e1,h1⟩ := peel h0
  obtain ⟨a,v2,e2,h2⟩ := peel h1
  rw [e1,e2,zeros h2] at hp ⊢
  simp [z] at hp
  have g : RotOK (two (v2.count 0+s) a) := all_two (by omega)
  unfold two at g
  simpa [z] using (turn_tail g)

theorem exactly4 (h0 : w.count 1 = 4) (hp : w.count 0 % 2 = 0) : RotOK w := by
  obtain ⟨s,v1,e1,h1⟩ := peel h0
  obtain ⟨a,v2,e2,h2⟩ := peel h1
  obtain ⟨b,v3,e3,h3⟩ := peel h2
  obtain ⟨c,v4,e4,h4⟩ := peel h3
  rw [e1,e2,e3,e4,zeros h4] at hp ⊢
  simp [z] at hp
  have g : RotOK (four (v4.count 0+s) a b c) := all_four (by omega)
  unfold four at g
  simpa [z] using (turn_tail g)

theorem exactly6 (h0 : w.count 1 = 6) (hp : w.count 0 % 2 = 0) : RotOK w := by
  obtain ⟨s,v1,e1,h1⟩ := peel h0
  obtain ⟨a,v2,e2,h2⟩ := peel h1
  obtain ⟨b,v3,e3,h3⟩ := peel h2
  obtain ⟨c,v4,e4,h4⟩ := peel h3
  obtain ⟨d,v5,e5,h5⟩ := peel h4
  obtain ⟨e,v6,e6,h6⟩ := peel h5
  rw [e1,e2,e3,e4,e5,e6,zeros h6] at hp ⊢
  simp [z] at hp
  have g : RotOK (six (v6.count 0+s) a b c d e) := all_six (by omega)
  unfold six at g
  simpa [z] using (turn_tail g)

theorem at_most_six (he : ∀ a, Even (w.count a)) (h : w.count 1 ≤ 6) : RotOK w := by
  have hp := Nat.even_iff.mp (he 0)
  have he₁ := Nat.even_iff.mp (he 1)
  have hc : w.count 1 = 0 ∨ w.count 1 = 2 ∨ w.count 1 = 4 ∨ w.count 1 = 6 := by omega
  rcases hc with h0|h2|h4|h6
  · have g := addzeros (w.count 0 / 2) (w.count 0 / 2)
        (Weave.nil (α:=Fin 2))
    have hg : w.count 0 / 2 + w.count 0 / 2 = w.count 0 := by omega
    rw [hg] at g
    refine ⟨[],w,rfl,z (w.count 0 / 2) [],?_⟩
    simpa only [z, List.append_nil, ← zeros h0] using g
  · exact exactly2 h2 hp
  · exact exactly4 h4 hp
  · exact exactly6 h6 hp

end Gaps

/-! A queue test for the upper bound. If a weave of x and q ++ x
is possible, the queue q must occur in the first |w| − |x| symbols. -/
section
variable {α : Type} {q w z x y : List α}

theorem Weave.right_sub (h : Weave x y w) : y.Sublist w := by
  induction h with
  | nil => exact .slnil
  | left _ ih => exact .cons _ ih
  | right _ ih => exact .cons_cons _ ih

lemma sublist_before (h : (q++z).Sublist w) :
    q.Sublist (w.take (w.length-z.length)) := by
  induction w generalizing q with
  | nil =>
    have := h.length_le
    simp at this
    simp [this.1]
  | cons a w ih =>
    cases q with
    | nil => simp
    | cons b q =>
      have e := h.length_le
      simp only [List.length_append,List.length_cons] at e
      rw [List.length_cons,show w.length + 1 - z.length = w.length - z.length + 1 by omega,
        List.take_succ_cons]
      rw [List.cons_append] at h
      cases h with
      | cons a h => exact .cons _ (ih h)
      | cons_cons a h => exact .cons_cons _ (ih h)

end

def moves (a : Fin 2) (w q : Bin) : List Bin :=
  (if (q ++ [a]).isSublist (w.take ((w.length+(q ++ [a]).length)/2))
   then [q ++ [a]] else []) ++
  (match q with
   | [] => []
   | b::t => if a == b then [t] else [])

def possible : Bin → List Bin → Bool
  | [], s => s.contains []
  | a::w, s => possible w (s.flatMap (moves a w)).dedup

theorem finds {q w x : Bin} {s : List Bin} (hs : q ∈ s) (h : Weave x (q++x) w) :
    possible w s = true := by
  induction w generalizing q s x with
  | nil =>
    have hz : q.length = 0 := by
      have hh := h.size
      simp only [List.length_append,List.length_nil] at hh
      omega
    rw [List.length_eq_zero_iff.mp hz] at hs
    simpa [possible] using hs
  | cons a w ih =>
    rw [possible]
    have push {v : Bin} (f : Weave v ((q ++ [a]) ++ v) w) :
        possible w (s.flatMap (moves a w)).dedup = true := by
      apply ih _ f
      apply List.mem_dedup.mpr
      refine List.mem_flatMap.mpr ⟨q,hs,?_⟩
      have he := f.size
      rw [List.length_append] at he
      have ok : (q ++ [a]).Sublist (w.take ((w.length+(q ++ [a]).length)/2)) := by
        rw [show (w.length+(q ++ [a]).length)/2 = w.length-v.length by omega]
        exact sublist_before f.right_sub
      unfold moves
      rw [List.mem_append]
      left
      rw [if_pos (List.isSublist_iff_sublist.mpr ok)]
      simp
    generalize hy : q++x = y at h
    cases h with
    | @left a x y w f =>
      subst y
      apply push (v:=x)
      simpa using f
    | @right a x y w f =>
      cases q with
      | nil =>
        simp only [List.nil_append] at hy
        subst x
        apply push (v:=y)
        simpa using f.flip
      | cons b q =>
        simp only [List.cons_append,List.cons.injEq] at hy
        obtain ⟨rfl,rfl⟩ := hy
        refine ih (q:=q) ?_ f
        apply List.mem_dedup.mpr
        exact List.mem_flatMap.mpr ⟨_,hs,by simp [moves]⟩

def nonrotating (w : Bin) : Bool :=
  (List.range (w.length+1)).all fun i => !(possible (w.drop i ++ w.take i) [[]])

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem minimum_ones :
    IsLeast {k : ℕ | ∃ w : Bin, (∀ a, Even (w.count a)) ∧ ¬RotOK w ∧ w.count 1 = k} 8 := by
  constructor
  · let u : Bin :=
      [0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,1,0,0,1,0,1,1,1]
    have check : nonrotating u = true := by unfold u; decide +kernel
    have sound {w : Bin} (h : nonrotating w = true) : ¬RotOK w := by
      rintro ⟨x,y,rfl,t,hxy⟩
      have hx := List.all_eq_true.mp h x.length
        (List.mem_range.mpr (by simp))
      have g : possible (y ++ x) [[]] = true :=
        finds (q:=[]) (x:=t) (by simp) hxy
      simp [g] at hx
    refine ⟨u,?_,sound check,by unfold u; decide +kernel⟩
    intro a
    fin_cases a <;> rw [Nat.even_iff] <;> unfold u <;> decide +kernel
  · rintro k ⟨w,he,hn,rfl⟩
    have hh : ¬ w.count 1 ≤ 6 := fun h₆ => hn (Gaps.at_most_six he h₆)
    have := Nat.even_iff.mp (he 1)
    omega

end EightOnes
