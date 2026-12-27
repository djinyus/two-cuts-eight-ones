import R2H1

/-! # Removing a forced half-integer

We use two integer coordinates, counting the zeros on the two strands
before each position. The letter 1 marks a contact between the strands.
-/

namespace HalfZero.Fixed
open OMA.R_shuffle_square_two_cuts_R2 OMA.S_shuffle_square_two_cuts Finset

def path (w : Word) (s : ℕ → Bool) (i : ℕ) :=
  (select s (w.take i)).count 0

def Unit (w : Word) (X Y : ℕ → ℕ) : Prop :=
  Monotone X ∧ Monotone Y ∧ ∀ i, X i + Y i = position w i

lemma step {w : Word} {i : ℕ} (s : ℕ → Bool) (h : i < w.length) :
    path w s (i+1) = path w s i + if w[i] = 0 ∧ s i then 1 else 0 := by
  rw [path,path,List.take_succ_eq_append_getElem h,select_extend,
    List.length_take,min_eq_left h.le]
  by_cases e : w[i] = 0 <;> cases t : s i <;> simp [e]

lemma path_mono (w : Word) (s : ℕ → Bool) : Monotone (path w s) := by
  apply monotone_nat_of_le_succ
  intro i
  by_cases h : i < w.length
  · rw [step s h]
    exact Nat.le_add_right _ _
  · unfold path
    rw [List.take_of_length_le (by omega : w.length ≤ i),
      List.take_of_length_le (by omega : w.length ≤ i+1)]

lemma from_choice (w : Word) (s : ℕ → Bool) :
    Unit w (path w s) (path w (blue s)) := by
  refine ⟨path_mono w _,path_mono w _,?_⟩
  intro i
  induction i with
  | zero => rfl
  | succ i ih =>
    by_cases h : i < w.length
    · rw [step s h,step (blue s) h,position_step h]
      by_cases he : w[i] = 0 <;> cases e : s i <;>
        simp [he,blue,e] <;> omega
    · unfold path position at ih ⊢
      rw [List.take_of_length_le (by omega : w.length ≤ i+1)]
      rw [List.take_of_length_le (by omega : w.length ≤ i)] at ih
      exact ih

variable {w : Word} {X Y : ℕ → ℕ}

lemma to_choice (hc : Unit w X Y) (f : ℕ → Bool) :
    ∃ s, (∀ i ∈ places w 1, s i = f i) ∧
      ∀ i ≤ w.length, path w s i = X i ∧ path w (blue s) i = Y i := by
  let s := fun i => if i ∈ places w 1 then f i else decide (X i < X (i+1))
  refine ⟨s,fun i hi => by simp [s,hi],?_⟩
  intro i hi
  have hh := (from_choice w s).2.2 i
  have ht := hc.2.2 i
  suffices h : path w s i = X i by exact ⟨h,by omega⟩
  clear hh ht
  induction i with
  | zero =>
    have h := hc.2.2 0
    have e : position w 0 = 0 := rfl
    exact (show path w s 0 = 0 from rfl).trans (by omega)
  | succ i ih =>
    have hl : i < w.length := hi
    have ha := hc.1 (Nat.le_succ i)
    have hb := hc.2.1 (Nat.le_succ i)
    change X i ≤ X (i+1) at ha
    change Y i ≤ Y (i+1) at hb
    have h₁ := hc.2.2 i
    have h₂ := hc.2.2 (i+1)
    rw [position_step hl] at h₂
    rw [step s hl,ih hl.le]
    by_cases he : w[i] = 0
    · have hnot : i ∉ places w 1 := by simp [places,hl,he]
      simp only [he,true_and,s,hnot,if_false,decide_eq_true_eq,if_true] at h₂ ⊢
      split <;> omega
    · simp only [he,false_and,if_false] at h₂ ⊢
      omega

end HalfZero.Fixed

namespace HalfZero.Fixed
open OMA.R_shuffle_square_two_cuts_R2 OMA.S_shuffle_square_two_cuts Finset

section
variable (H : Word → Price → ℤ)
    (hs : ∀ x a p, H (x ++ [a]) p =
      H x p + if a = 0 then p (x.count 1) else 0)

include hs in
lemma charge_zero (x : Word) (s : ℕ → Bool) (p : Price) :
    H ((select s (x ++ [0])).map complement) p =
    H ((select s x).map complement) p := by
  rw [select_extend]
  have e : complement 0 = 1 := rfl
  split <;> simp [List.map_append,hs,e]

include hs in
lemma tracking (w : Word) (s : ℕ → Bool) (p : Price) :
    H ((select s w).map complement) p -
      H ((select (blue s) w).map complement) p =
    ∑ i ∈ places w 1, cost p (path w s i) (path w (blue s) i) (s i) := by
  have aux (n) (h : n ≤ w.length) :
      H ((select s (w.take n)).map complement) p -
        H ((select (blue s) (w.take n)).map complement) p =
      ∑ i ∈ (places w 1).filter (· < n),
        cost p (path w s i) (path w (blue s) i) (s i) := by
    induction n with
    | zero => simp [select]
    | succ n ih =>
      have hl : n < w.length := h
      specialize ih hl.le
      have e : n ∈ places w 1 ↔ w[n] ≠ 0 := by
        have he : w[n] = 0 ∨ w[n] = 1 := by generalize w[n] = a; fin_cases a <;> simp
        simp [places,hl]
        rcases he with he|he <;> simp [he]
      have ht : n ∉ (places w 1).filter (· < n) := by simp
      rw [List.take_succ_eq_append_getElem hl,lt_step]
      by_cases hz : w[n] = 0
      · rw [hz,if_neg (mt e.mp (not_not.mpr hz)),charge_zero H hs,charge_zero H hs,ih]
      · have hone : w[n] = 1 := by
          generalize hx : w[n] = k at hz ⊢
          fin_cases k <;> first | rfl | contradiction
        rw [hone,if_pos (e.mpr hz),sum_insert ht,charge_mark H hs,charge_mark H hs]
        rw [← ih]
        rw [List.length_take,min_eq_left hl.le]
        unfold path cost blue
        cases e : s n <;> simp <;> ring
  have e : (places w 1).filter (· < w.length) = places w 1 :=
    filter_true_of_mem (fun _ hi => mem_range.mp (mem_filter.mp hi).1)
  simpa only [e,List.take_length] using aux w.length le_rfl


end

theorem full_iff (w : Word) : IsShuffleSquare w ↔
    ∃ X Y, Unit w X Y ∧ X w.length = Y w.length ∧ Exchange (places w 1) X Y := by
  obtain ⟨H,hn,hs⟩ := weights_exist
  rw [square_select]
  constructor
  · rintro ⟨s,e⟩
    change select s w = select (blue s) w at e
    refine ⟨_,_,from_choice w s,?_,s,?_⟩
    · simp only [path,List.take_length,e]
    · intro p
      rw [← tracking H hs w s p,e,sub_self]
  · rintro ⟨X,Y,h,he,f,hf⟩
    obtain ⟨s,hsf,hx⟩ := to_choice h f
    refine ⟨s,?_⟩
    have hc : (select s w).count 0 = (select (blue s) w).count 0 := by
      have h' := (hx w.length le_rfl).1.trans (he.trans (hx w.length le_rfl).2.symm)
      simpa only [path,List.take_length] using h'
    have hm : (select s w).map complement =
        (select (blue s) w).map complement := by
      apply equal_of_weights H hn hs _ _ (by rw [complement_count,complement_count,hc])
      intro p
      apply sub_eq_zero.mp
      rw [tracking H hs,← hf p]
      apply sum_congr rfl
      intro i hi
      have hl := (mem_range.mp (mem_filter.mp hi).1).le
      rw [(hx i hl).1,(hx i hl).2,hsf i hi]
    change select s w = select (blue s) w
    simpa only [invert] using congrArg (List.map complement) hm

end HalfZero.Fixed

namespace HalfZero.Fixed
open OMA.R_shuffle_square_two_cuts_R2 OMA.S_shuffle_square_two_cuts Finset

/-- We distinguish the earlier member of each pair. The scale of these
coordinates is twice the original scale, with a further factor d. -/
structure Sheet (w : Word) (σ : ℕ → ℕ) (d : ℕ) (X Y : ℕ → ℕ) : Prop where
  pos : 0 < d
  first : Monotone X
  second : Monotone Y
  sum : ∀ i, X i + Y i = d * (2 * position w i)
  ends : X w.length = Y w.length
  meets : ∀ i ∈ places w 1, i < σ i → X i = Y (σ i)

/-- Every potential odd contact can be avoided separately, keeping the pairing. -/
def Free (w : Word) (σ : ℕ → ℕ) :=
  (∃ X Y, Sheet w σ 1 X Y) ∧
  ∀ i ∈ places w 1, i < σ i → ∀ r : ℕ, ∃ X Y, Sheet w σ 1 X Y ∧ X i ≠ 2*r+1

variable {w : Word} {X Y U V σ : ℕ → ℕ} {d : ℕ}

lemma blend (h : Sheet w σ d X Y) (t : Sheet w σ 1 U V) (b : ℕ) :
    Sheet w σ (b*d+1) (fun i => b*X i + U i) (fun i => b*Y i + V i) where
  pos := by omega
  first := fun _ _ e => Nat.add_le_add (Nat.mul_le_mul_left b (h.first e)) (t.first e)
  second := fun _ _ e => Nat.add_le_add (Nat.mul_le_mul_left b (h.second e)) (t.second e)
  sum := by
    intro i
    rw [add_add_add_comm,← Nat.mul_add,h.sum,t.sum]
    ring
  ends := by rw [h.ends,t.ends]
  meets := by
    intro i hi he
    rw [h.meets i hi he,t.meets i hi he]

lemma digits {x y r a : ℕ} (hx : x ≤ d*a) (hy : y ≤ a)
    (e : (a+1)*x+y = ((a+1)*d+1)*r) : x = d*r ∧ y = r := by
  have hr : r ≤ a := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (a+1)*d+1 by omega)
    rw [← e,Nat.add_mul ((a+1)*d) 1,one_mul,Nat.mul_assoc]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ hx) hy
  rw [Nat.add_mul ((a+1)*d) 1,one_mul,Nat.mul_assoc] at e
  have he := congrArg (· % (a+1)) e
  simp only [Nat.add_mod,Nat.mul_mod_right,zero_add,
    Nat.mod_eq_of_lt (by omega : y < a+1),Nat.mod_eq_of_lt (by omega : r < a+1)] at he
  refine ⟨?_,he⟩
  rw [he] at e
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < a+1) (Nat.add_right_cancel e)

def base (w : Word) := 2 * position w w.length + 1

lemma recover {i r : ℕ} (hi : i ∈ places w 1) (h : Sheet w σ d X Y)
    (t : Sheet w σ 1 U V)
    (e : base w * X i + U i = (base w * d+1)*r) :
    X i = d*r ∧ U i = r := by
  have hl := (mem_range.mp (mem_filter.mp hi).1).le
  have hm := h.first hl
  have hn := t.first hl
  have h₁ := h.sum w.length
  have h₂ := t.sum w.length
  unfold base at e
  exact digits (by omega) (by omega) e

/-- Blend the separate witnesses in a base too large to allow a carry. -/
lemma simultaneously (h : Free w σ) (s : Finset ℕ) :
    ∃ d X Y, Sheet w σ d X Y ∧
      ∀ i ∈ s, i ∈ places w 1 → i < σ i → ∀ r, X i ≠ d*(2*r+1) := by
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨X,Y,hxy⟩ := h.1
    exact ⟨1,X,Y,hxy,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨d,X,Y,hs,hh⟩ := ih
    by_cases hex : i ∈ places w 1 ∧ i < σ i ∧ ∃ k, X i = d*(2*k+1)
    · obtain ⟨hi,hlt,k,hk⟩ := hex
      obtain ⟨U,V,ht,hne⟩ := h.2 i hi hlt k
      refine ⟨_,_,_,blend hs ht (base w),?_⟩
      intro j hj hp he r hr
      obtain ⟨h₁,h₂⟩ := recover hp hs ht hr
      rcases mem_insert.mp hj with rfl | hj
      · have hu := Nat.eq_of_mul_eq_mul_left hs.pos (h₁.symm.trans hk)
        exact hne (h₂.trans hu)
      · exact hh j hj hp he r h₁
    · refine ⟨d,X,Y,hs,?_⟩
      intro j hj hp he r hr
      rcases mem_insert.mp hj with rfl | hj
      · exact hex ⟨hp,he,r,hr⟩
      · exact hh j hj hp he r hr

end HalfZero.Fixed

namespace HalfZero.Fixed
open OMA.R_shuffle_square_two_cuts_R2 OMA.S_shuffle_square_two_cuts Finset

def up (d x : ℕ) := (x+d)/(2*d)
def down (d x : ℕ) := (x+d-1)/(2*d)

lemma rounded_sum {a b d n : ℕ} (hd : 0 < d) (he : a+b = d*(2*n)) :
    up d a + down d b = n := by
  have hp : 0 < 2*d := by omega
  have r := Nat.mod_add_div (a+d) (2*d)
  have s := Nat.mod_add_div (b+d-1) (2*d)
  have u := Nat.mod_lt (a+d) hp
  have v := Nat.mod_lt (b+d-1) hp
  rw [← Nat.mul_assoc,Nat.mul_comm d 2] at he
  unfold up down
  apply le_antisymm
  · by_contra! hlt
    have e := Nat.mul_le_mul_left (2*d) hlt
    rw [Nat.mul_succ,Nat.mul_add (2*d) ((a+d)/(2*d)) _] at e
    omega
  · by_contra! hlt
    have e := Nat.mul_le_mul_left (2*d) hlt
    rw [Nat.mul_succ,Nat.mul_add (2*d) ((a+d)/(2*d)) _] at e
    omega

lemma no_tie {a d : ℕ} (hd : 0 < d) (he : ∀ r, a ≠ d*(2*r+1)) :
    up d a = down d a := by
  apply le_antisymm
  · by_contra! hlt
    have e := Nat.mul_le_mul_left (2*d) hlt
    unfold up down at e
    rw [Nat.mul_succ] at e
    have r := Nat.mod_add_div (a+d) (2*d)
    have s := Nat.mod_add_div (a+d-1) (2*d)
    have v := Nat.mod_lt (a+d-1) (by omega : 0 < 2*d)
    apply he ((a+d-1)/(2*d))
    rw [Nat.mul_add d,← Nat.mul_assoc,Nat.mul_comm d 2,Nat.mul_one]
    omega
  · exact Nat.div_le_div_right (by omega : a+d-1 ≤ a+d)

variable {w : Word} {X Y σ : ℕ → ℕ} {d : ℕ}

lemma ordinary_of_free (he : Even (w.count 0))
    (hσ : Partners (places w 1) σ) (h : Free w σ) : IsShuffleSquare w := by
  obtain ⟨d,X,Y,t,hu⟩ := simultaneously h (places w 1)
  apply (full_iff w).mpr
  refine ⟨up d ∘ X,down d ∘ Y,⟨?_,?_,?_⟩,?_,?_⟩
  · intro i j hij
    exact Nat.div_le_div_right (Nat.add_le_add_right (t.first hij) d)
  · intro i j hij
    exact Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right (t.second hij) d) 1)
  · exact fun i => rounded_sum t.pos (t.sum i)
  · have hs := t.sum w.length
    rw [t.ends,position,List.take_length] at hs
    obtain ⟨k,hk⟩ := he
    have hy : Y w.length = d*(2*k) := by
      rw [hk,Nat.mul_add 2,Nat.mul_add d] at hs
      omega
    change up d (X w.length) = down d (Y w.length)
    rw [t.ends]
    apply no_tie t.pos
    intro r hr
    have := Nat.eq_of_mul_eq_mul_left t.pos (hy.symm.trans hr)
    omega
  · apply join_exchange
    refine ⟨σ,hσ,?_⟩
    intro i hi hlt
    change up d (X i) = down d (Y (σ i))
    rw [no_tie t.pos (hu i hi hi hlt),t.meets i hi hlt]

end HalfZero.Fixed

namespace HalfZero.Fixed
open OMA.R_shuffle_square_two_cuts_R2 OMA.S_shuffle_square_two_cuts Finset

/-- An ordinary solution supplies a single pairing on which every
contact value is even in the doubled coordinates. -/
lemma free_of_ordinary {w : Word} (h : IsShuffleSquare w) :
    Even (w.count 0) ∧ ∃ σ, Partners (places w 1) σ ∧ Free w σ := by
  obtain ⟨X,Y,⟨hx,hy,hs⟩,he,hc⟩ := (full_iff w).mp h
  obtain ⟨σ,hσ,hp⟩ := exchange_join hx hy hc
  let A := fun i => 2 * max (X i) (Y i)
  let B := fun i => 2 * min (X i) (Y i)
  have ht : Sheet w σ 1 A B := by
    refine ⟨by omega,?_,?_,?_,?_,?_⟩
    · exact fun _ _ e => Nat.mul_le_mul_left 2 (max_le_max (hx e) (hy e))
    · exact fun _ _ e => Nat.mul_le_mul_left 2 (min_le_min (hx e) (hy e))
    · intro i
      unfold A B
      have hh := hs i
      omega
    · simp [A,B,he]
    · intro i hi hlt
      exact congrArg (2*·) (hp i hi hlt)
  refine ⟨?_,σ,hσ,⟨A,B,ht⟩,?_⟩
  · have hh := hs w.length
    rw [position,List.take_length] at hh
    exact ⟨X w.length,by omega⟩
  · intro i _ _ r
    exact ⟨A,B,ht,by unfold A; omega⟩

theorem ordinary_iff (w : Word) :
    IsShuffleSquare w ↔
      Even (w.count 0) ∧ ∃ σ, Partners (places w 1) σ ∧ Free w σ := by
  refine ⟨free_of_ordinary,?_⟩
  rintro ⟨he,σ,hσ,h⟩
  exact ordinary_of_free he hσ h

theorem price_iff (w : Word) :
    Feasible w ↔ ∃ σ, Partners (places w 1) σ ∧ ∃ X Y, Sheet w σ 1 X Y := by
  rw [tracks_iff]
  constructor
  · rintro ⟨X,Y,⟨hx,hy,hs⟩,he,hc⟩
    obtain ⟨σ,hσ,hp⟩ := exchange_join hx hy hc
    refine ⟨σ,hσ,fun i => max (X i) (Y i),fun i => min (X i) (Y i),
      by omega,fun _ _ e => max_le_max (hx e) (hy e),
      fun _ _ e => min_le_min (hx e) (hy e),?_,by simp [he],hp⟩
    intro i
    have hh := hs i
    omega
  · rintro ⟨σ,hσ,X,Y,h⟩
    refine ⟨X,Y,⟨h.first,h.second,?_⟩,h.ends,join_exchange ⟨σ,hσ,h.meets⟩⟩
    intro i
    simpa using h.sum i

/-- The gap between the price and ordinary tests at a fixed word has
an exact obstruction for every feasible pairing of the ones. -/
theorem obstruction (w : Word) (he : Even (w.count 0)) :
    ¬IsShuffleSquare w ↔
    ∀ σ, Partners (places w 1) σ → (∃ X Y, Sheet w σ 1 X Y) →
      ∃ i ∈ places w 1, i < σ i ∧ ∃ r : ℕ, ∀ X Y, Sheet w σ 1 X Y → X i = 2*r+1 := by
  constructor
  · intro hn σ hs h
    by_contra! hnone
    exact hn (ordinary_of_free he hs ⟨h,hnone⟩)
  · intro hb ht
    obtain ⟨_,σ,hσ,h⟩ := free_of_ordinary ht
    obtain ⟨i,hi,hl,r,hr⟩ := hb σ hσ h.1
    obtain ⟨X,Y,hxy,hne⟩ := h.2 i hi hl r
    exact hne (hr X Y hxy)

end HalfZero.Fixed
