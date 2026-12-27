import R2H1
import R2PriceReduction

/-! # Eliminating prices from the one-zero repair question

A proof that the repair works is equivalent to descent from the doubled
zero scale. The property Single asks only about one prescribed half split.
All three statements remain open. -/

namespace HalfZero.Descent
open Flex OMA.R_shuffle_square_two_cuts_R2_H1_R1

def U (R B : ℕ → ℕ) (p : Price) (i : ℕ) := max (p (R i)) (-p (B i))

def Down : Prop := ∀ w : Word, Even (w.count 0) →
  Blocks Feasible (stretch 2 w) → Blocks Feasible w

section
variable (W : Word → Price → ℤ)
  (hn : ∀ p, W [] p = 0)
  (hs : ∀ v a p, W (v ++ [a]) p = W v p + if a = 0 then p (v.count 1) else 0)
include hn hs

lemma walk {w : Word} {e : Label} {L : Ledger} (h : Sweep (0,0) w e L) :
    ∃ R B : ℕ → ℕ, Monotone R ∧ Monotone B ∧ (∀ i, R i + B i = i) ∧
      R (w.count 1) = e.1 ∧ B (w.count 1) = e.2 ∧
      ∀ p, W w (U R B p) = total L p := by
  induction h with
  | start =>
    exact ⟨id,fun _ => 0,monotone_id,monotone_const,fun _ => rfl,rfl,rfl,fun _ => hn _⟩
  | @zero w e L h ih =>
    obtain ⟨R,B,hr,hb,ht,er,eb,ep⟩ := ih
    refine ⟨R,B,hr,hb,ht,by simpa,by simpa,fun p => ?_⟩
    rw [hs,ep,if_pos rfl,add_comm]
    simp [U,er,eb,total,revenue]
  | @first w e L h ih =>
    obtain ⟨R,B,hr,hb,ht,er,eb,ep⟩ := ih
    let n := w.count 1
    let S := fun k => R (min k n) + (k-n)
    let T := fun k => B (min k n)
    refine ⟨S,T,?_,?_,?_,?_,?_,fun p => ?_⟩
    · intro a b hab
      have := hr (show min a n ≤ min b n by omega)
      unfold S
      omega
    · intro a b hab
      have := hb (show min a n ≤ min b n by omega)
      unfold T
      omega
    · intro k
      have := ht (min k n)
      unfold S T
      omega
    · simp [S,n,er]
    · simp [T,n,eb]
    · rw [hs,if_neg (by decide),_root_.add_zero,← ep]
      apply weight_ext W hn hs
      intro i hi
      simp [U,S,T,n,min_eq_left hi,Nat.sub_eq_zero_of_le hi]
  | @second w e L h ih =>
    obtain ⟨R,B,hr,hb,ht,er,eb,ep⟩ := ih
    let n := w.count 1
    let S := fun k => R (min k n)
    let T := fun k => B (min k n) + (k-n)
    refine ⟨S,T,?_,?_,?_,?_,?_,fun p => ?_⟩
    · intro a b hab
      have := hr (show min a n ≤ min b n by omega)
      unfold S
      omega
    · intro a b hab
      have := hb (show min a n ≤ min b n by omega)
      unfold T
      omega
    · intro k
      have := ht (min k n)
      unfold S T
      omega
    · simp [S,n,er]
    · simp [T,n,eb]
    · rw [hs,if_neg (by decide),_root_.add_zero,← ep]
      apply weight_ext W hn hs
      intro i hi
      simp [U,S,T,n,min_eq_left hi,Nat.sub_eq_zero_of_le hi]

lemma twice (w : Word) (p : Price) :
    (stretch 2 w).count 1 = w.count 1 ∧ W (stretch 2 w) p = 2*W w p := by
  induction w using List.reverseRecOn with
  | nil => simp [stretch,hn]
  | append_singleton w a ih =>
    rw [stretch_append]
    rcases (show a = 0 ∨ a = 1 by fin_cases a <;> decide) with rfl|rfl
    · rw [show stretch 2 [0] = [0] ++ [0] from rfl,← List.append_assoc,hs,hs,hs]
      simp [ih.1,ih.2]
      ring
    · rw [show stretch 2 [1] = [1] from rfl,hs,hs]
      simp [ih.1,ih.2]

lemma paid {w : Word} (h : Feasible w) :
    ∃ R B : ℕ → ℕ, Monotone R ∧ Monotone B ∧ (∀ i, R i + B i = i) ∧
      R (w.count 1) = B (w.count 1) ∧ ∀ p, cheap p → 0 ≤ W w (U R B p) := by
  obtain ⟨k,L,g,hp⟩ := Flex.copy h
  obtain ⟨R,B,hr,hb,ht,er,eb,ep⟩ := walk W hn hs g
  exact ⟨R,B,hr,hb,ht,er.trans eb.symm,fun p h => by rw [ep]; exact hp p h⟩

lemma front (repair : H2) {a b c w : Word} {n m r t : ℕ}
    (hw : w = a ++ z n ++ b ++ z m ++ c) (he : Even (w.count 0))
    (hm' : 2*m = r+t)
    (h : Front (stretch 2 a) (stretch 2 b) (stretch 2 c) (2*n) r t) :
    Blocks Feasible w := by
  obtain ⟨i,j,hij,g⟩ := h
  let v := stretch 2 b ++ z r ++ stretch 2 a ++ z (i+t) ++ stretch 2 c
  have hh : Feasible (z j ++ v) := by
    simpa only [v,z_add,List.append_assoc] using g
  obtain ⟨R,B,hr,hb,ht,eq,hp⟩ := paid W hn hs hh
  have marks (u : Word) := (twice W hn hs u (fun _ => 0)).1
  have hc : (z j ++ v).count 1 = w.count 1 := by
    simp [v,hw,List.count_append,marks,z,run,List.count_replicate]
    omega
  rw [hc] at eq
  refine settle_front W hn hs (Blocks Feasible) (fun _ => Iff.rfl) R B hr hb ht
    (U R B) (fun _ _ => rfl) repair w a b c n m hw eq he ?_
  intro p hcheap
  let u := U R B p
  have h₁ : W (z j ++ v) u = W v u + (j:ℤ)*u 0 := by
    simpa only [z,run,List.nil_append,List.count_nil] using weight_insert W hn hs [] v j u
  have h₂ : W v u = 2*W (b++a++c) u + (r:ℤ)*u (b.count 1) +
      ((i:ℤ)+t)*u ((b++a).count 1) := by
    have e := weight_sites W hn hs (stretch 2 b) (stretch 2 a) (stretch 2 c) r (i+t) u
    rw [← stretch_append,← stretch_append,marks,marks,(twice W hn hs _ u).2,Nat.cast_add] at e
    exact e
  have h₃ := hp p hcheap
  change 0 ≤ W (z j ++ v) u at h₃
  rw [h₁,h₂] at h₃
  let A := u (b.count 1)
  let Y := u ((b++a).count 1)
  let Z := u 0
  have h₄ : (2:ℤ)*n = i+j := by exact_mod_cast hij
  have h₅ : (2:ℤ)*m = r+t := by exact_mod_cast hm'
  change 0 ≤ W (b++a++c) u + (m:ℤ)*max A Y + (n:ℤ)*max Z Y
  have h₆ : (r:ℤ)*A + t*Y ≤ (2*m:ℤ)*max A Y := by
    rw [h₅,add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
  have h₇ : (j:ℤ)*Z + i*Y ≤ (2*n:ℤ)*max Z Y := by
    rw [h₄,add_comm (i:ℤ),add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
  change 0 ≤ 2*W (b++a++c) u + (r:ℤ)*A + ((i:ℤ)+t)*Y + j*Z at h₃
  linarith only [h₃,h₆,h₇]

lemma prefix_down (repair : H2) {w : Word} (he : Even (w.count 0))
    (h : Prefix (stretch 2 w)) : Blocks Feasible w := by
  obtain ⟨a,b,c,hc,ht⟩ := h
  rw [List.append_assoc] at hc
  obtain ⟨p,q,e,i,j,_,hp,ha,hbc,hsum⟩ := inner_cut hc
  rcases List.append_eq_append_iff.mp hbc.symm with ⟨B,hb,hq⟩|⟨B,hb,hq⟩
  · obtain ⟨u,v,f,r,t,_,hv,hB,hc,hft⟩ := inner_cut hq
    have hg : Front (stretch 2 p) (stretch 2 u) (stretch 2 v) (2*e) r t := by
      refine ⟨i,j,hsum,?_⟩
      rw [ha,hb,hB,hc] at ht
      simpa only [List.append_assoc] using ht
    exact front W hn hs repair (by rw [hp,hv]; simp only [List.append_assoc]) he hft hg
  · obtain ⟨r,t,rfl,rfl,hj⟩ := zero_split hb
    rw [ha,hq] at ht
    have hg : Front (stretch 2 p) (stretch 2 []) (stretch 2 q) (2*e) 0 0 := by
      refine ⟨i+t,r,by omega,?_⟩
      rw [z_add]
      simpa only [show stretch 2 [] = [] from rfl,show z 0 = [] from rfl,
        List.append_nil,List.nil_append,List.append_assoc] using ht
    exact front W hn hs repair (m:=0) (by simpa [z,run] using hp) he (by decide) hg

end

lemma reflect {w : Word} (f : Blocks Feasible w.reverse) : Blocks Feasible w := by
  rw [classify,List.reverse_reverse] at f
  rw [classify]
  rcases f with t|t|⟨a,b,c,hw,hh⟩
  · exact Or.inr (Or.inl t)
  · exact Or.inl t
  · right; right
    refine ⟨c.reverse,b.reverse,a.reverse,?_,?_⟩
    · simpa [List.reverse_append,List.append_assoc] using congrArg List.reverse hw
    · simpa [List.reverse_append,List.append_assoc] using rev_feasible _ hh

theorem down (repair : H2) : Down := by
  intro w he h
  obtain ⟨W,hn,hs⟩ := OMA.R_shuffle_square_two_cuts_R2.weights_exist
  rw [classify,← stretch_rev] at h
  rcases h with g|g|g
  · exact prefix_down W hn hs repair he g
  · have f := prefix_down W hn hs repair (w:=w.reverse) (by simpa) g
    exact reflect f
  · exact (shrink (by decide : 0 < 2) g).cuts

section
variable (W : Word → Price → ℤ)
  (hn : ∀ p, W [] p = 0)
  (hs : ∀ v a p, W (v ++ [a]) p = W v p + if a = 0 then p (v.count 1) else 0)
include hn hs

lemma midpoint (R B : ℕ → ℕ) (w : Word) (i j : ℕ)
    (test : ∀ p, cheap p → 0 ≤ W w (U R B p) + max (U R B p i) (U R B p j))
    (left : ∃ p, cheap p ∧ W w (U R B p) = 0 ∧ U R B p i = -1 ∧ U R B p j = 1)
    (right : ∃ p, cheap p ∧ W w (U R B p) = 0 ∧ U R B p i = 1 ∧ U R B p j = -1)
    (p : Price) (hp : cheap p) :
    0 ≤ 2*W w (U R B p) + U R B p i + U R B p j := by
  let U₀ := U R B
  obtain ⟨f,hm,ho,hf,ht⟩ := price_levels
  let M := fun X : (ℕ → ℤ) → ℤ =>
    (∀ p : ℕ → ℤ, (∀ i, -1 ≤ p i ∧ p i ≤ 1) → -1 ≤ X p ∧ X p ≤ 1) ∧
    ∀ (p q : ℕ → ℤ) j, X (fun i => f j (2*p i+q i)) ≤ f j (2*X p+X q)
  let P := fun T : (ℕ → ℤ) → ℤ => ∀ (p q : ℕ → ℤ), (∀ i, -1 ≤ p i ∧ p i ≤ 1) →
    (∀ i, -1 ≤ q i ∧ q i ≤ 1) →
      ∑ j, T (fun i => f j (2*p i+q i)) ≤ 2*T p+T q
  have mdef : ∀ X, M X ↔
    (∀ p : ℕ → ℤ, (∀ i, -1 ≤ p i ∧ p i ≤ 1) → -1 ≤ X p ∧ X p ≤ 1) ∧
    ∀ (p q : ℕ → ℤ) j, X (fun i => f j (2*p i+q i)) ≤ f j (2*X p+X q) := fun _ => Iff.rfl
  have pdef : ∀ T, P T ↔ ∀ (p q : ℕ → ℤ), (∀ i, -1 ≤ p i ∧ p i ≤ 1) →
    (∀ i, -1 ≤ q i ∧ q i ≤ 1) →
      ∑ j, T (fun i => f j (2*p i+q i)) ≤ 2*T p+T q := fun _ => Iff.rfl
  have hm₁ (i) : M (fun p => U₀ p i) := by
    unfold U₀
    simp only [U]
    exact point_menu f hm ho M mdef _ _
  have pay : P (fun p => W w (U₀ p)) := weight_payments W hn hs P (payment_zero f P pdef)
    (fun hx hy => payment_add f P pdef hx hy) U₀
    (fun i => menu_payment f ht M P mdef pdef (hm₁ i)) w
  obtain ⟨q,hq,eq,xi,xj⟩ := left
  obtain ⟨r,hr,er,yi,yj⟩ := right
  have hh : ∀ s, cheap s → 0 ≤ 2*W w (U R B p)+W w (U R B s)+
      max (2*U R B p i+U R B s i) (2*U R B p j+U R B s j) := by
    intro s hs'
    simpa using average f hm hf ht M P mdef pdef (r:=1) pay (hm₁ i) (hm₁ j)
      (by simpa [U₀,cheap] using test) hp hs'
  have a := hh q hq
  have b := hh r hr
  rw [eq,xi,xj] at a
  rw [er,yi,yj] at b
  have hi : -1 ≤ U R B p i ∧ U R B p i ≤ 1 := (hm₁ i).1 p hp
  have hj : -1 ≤ U R B p j ∧ U R B p j ≤ 1 := (hm₁ j).1 p hp
  omega


lemma fixed (R B : ℕ → ℕ) (hr : Monotone R) (hb : Monotone B)
    (ht : ∀ i, R i + B i = i) (v : Word)
    (he : R (v.count 1) = B (v.count 1))
    (h : ∀ p, cheap p → 0 ≤ W v (U R B p)) : Feasible v := by
  obtain ⟨A,ha,hx,hy,hp⟩ := realize_marks W hn hs R B hr hb ht v
  refine ⟨A,ha,hx.trans (he.trans hy.symm),?_⟩
  intro p h₁
  have a := h p h₁
  exact a.trans_eq (hp p)

end

/-- Only one input orientation is needed. The witness on the left has
one copy of a doubled zero on each side of the middle block. -/
def Single : Prop := ∀ x y c : Word, Odd ((x++y++c).count 0) →
  Feasible (expand x ++ [0] ++ expand y ++ [0] ++ expand c) →
  Blocks Feasible (y ++ x ++ [0] ++ c)

lemma single_of_down (hd : Down) : Single := by
  intro x y c ho good
  apply hd
  · obtain ⟨k,hk⟩ := ho
    simp [List.count_append] at hk
    simp [List.count_append]
    exact ⟨k+1,by omega⟩
  · exact prefix_cut (a:=stretch 2 y) (b:=stretch 2 x ++ [0]) (c:=[0] ++ stretch 2 c)
      (by simp only [stretch_append,show stretch 2 [0] = [0] ++ [0] from rfl,List.append_assoc])
      (by simpa only [Flex.double,List.append_assoc] using good)

lemma repair_of_single (hd : Single) : H2 := by
  intro W hn hs x y c R B hr hb ht v l r u F unit he ho test left right w hw
  change Blocks Feasible w
  have marks (s : Word) := (twice W hn hs s (fun _ => 0)).1
  let t := stretch 2 x ++ [0] ++ stretch 2 y ++ [0] ++ stretch 2 c
  have eq : t.count 1 = v.count 1 := by simp [v,t,List.count_append,marks]
  have good : Feasible t := by
    refine fixed W hn hs R B hr hb ht t (by rw [eq]; exact he) ?_
    intro p hp
    have e := weight_sites W hn hs (stretch 2 x) (stretch 2 y) (stretch 2 c) 1 1 (U R B p)
    rw [← stretch_append,← stretch_append,marks,marks,(twice W hn hs _ _).2] at e
    change W t _ = _ at e
    rw [e,Nat.cast_one,one_mul,one_mul]
    exact midpoint W hn hs R B v l r test left right p hp
  simp only [t,Flex.double] at good
  rcases hw with rfl|rfl
  · exact hd x y c ho good
  · have f : Blocks Feasible (x ++ [0] ++ c ++ y).reverse := by
      have hh := hd c.reverse y.reverse x.reverse (by
        simp [v,List.count_append] at ho
        simpa [List.count_append,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using ho)
        (by simpa [expand_rev,List.reverse_append,List.append_assoc] using rev_feasible _ good)
      simpa [List.reverse_append,List.append_assoc] using hh
    exact reflect f

theorem repair_iff : H2 ↔ Down :=
  ⟨down,fun h => repair_of_single (single_of_down h)⟩

theorem repair_single : H2 ↔ Single :=
  ⟨fun h => single_of_down (down h),repair_of_single⟩

theorem all_scales : H2 ↔ ∀ (w : Word) (d : ℕ), Even (w.count 0) → 0 < d →
    (Blocks Feasible (stretch d w) ↔ Blocks Feasible w) := by
  rw [repair_iff]
  constructor
  · intro hd w d he hp
    constructor
    · intro h
      exact hd w he (rescale hp (Or.inr (by decide)) h)
    · intro h
      exact rescale (d:=1) (by decide) (Or.inl (by decide)) (by rw [stretch_one]; exact h)
  · intro h w he
    exact (h w 2 he (by decide)).mp

end HalfZero.Descent
