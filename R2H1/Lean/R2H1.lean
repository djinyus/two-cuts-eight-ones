import OMAReductions.R_shuffle_square_two_cuts_R2

/-! # Exact form of the price relaxation

The two copies of a doubled zero may be assigned independently. A compatible
permutation assigns each copy once, as either an incoming or an outgoing end.
The two assignments cancel for every price function simultaneously.
-/

namespace HalfZero
open OMA.R_shuffle_square_two_cuts_R2 OMA.S_shuffle_square_two_cuts Finset

abbrev Word := List (Fin 2)
abbrev Price := ℕ → ℤ

def cost (p : Price) (r b : ℕ) (red : Bool) : ℤ :=
  if red then p r else -p b

def Test (Z : Finset ℕ) (R B : ℕ → ℕ) : Prop :=
  ∀ p : Price, (∀ j, -1 ≤ p j ∧ p j ≤ 1) →
    0 ≤ ∑ i ∈ Z, max (p (R i)) (-p (B i))

def Balanced (Z : Finset ℕ) (R B : ℕ → ℕ) (f g : ℕ → Bool) : Prop :=
  ∀ p : Price, ∑ i ∈ Z, (cost p (R i) (B i) (f i) + cost p (R i) (B i) (g i)) = 0

lemma balanced_test {Z : Finset ℕ} {R B : ℕ → ℕ} {f g : ℕ → Bool}
    (h : Balanced Z R B f g) : Test Z R B := by
  intro p _
  let M := fun i => max (p (R i)) (-p (B i))
  have hi (i : ℕ) (t : Bool) : cost p (R i) (B i) t ≤ M i := by
    cases t
    · exact le_max_right _ _
    · exact le_max_left _ _
  have bound : 0 ≤ ∑ i ∈ Z, (M i + M i) := by
    rw [← h p]
    exact sum_le_sum (fun i _ => add_le_add (hi i _) (hi i _))
  rw [sum_add_distrib] at bound
  change 0 ≤ ∑ i ∈ Z, M i
  omega

lemma paired_price (p : ℕ → ℤ) (i j k : ℕ) :
    0 ≤ max (p i) (-p j) + max (p k) (-p i) := by omega

lemma same_gap_price (p : ℕ → ℤ) (i : ℕ) : 0 ≤ max (p i) (-p i) := by omega

lemma test_balanced {Z : Finset ℕ} {R B : ℕ → ℕ} (ht : Test Z R B) :
    ∃ f g, Balanced Z R B f g := by
  let r : ↥Z → ℕ := fun i => R i
  let b : ↥Z → ℕ := fun i => B i
  have eq (p : Price) :
      ∑ i, max (p (r i)) (-p (b i)) = ∑ i ∈ Z, max (p (R i)) (-p (B i)) :=
    sum_attach Z (fun i => max (p (R i)) (-p (B i)))
  obtain ⟨e,he⟩ := perm_of_unit (R:=r) (B:=b)
    (fun p hp => by rw [eq]; exact ht p hp)
  let a : ↥Z → Bool := fun i => decide (r i = b (e i))
  let f : ℕ → Bool := fun i => if h : i ∈ Z then a ⟨i,h⟩ else false
  let g : ℕ → Bool := fun i => if h : i ∈ Z then !(a (e.symm ⟨i,h⟩)) else false
  refine ⟨f,g,?_⟩
  intro p
  let u := fun i : ↥Z => cost p (r i) (b i) (f i)
  let v := fun i : ↥Z => cost p (r i) (b i) (g i)
  have heq (i : ↥Z) : u i + v (e i) = 0 := by
    have hf : f i = a i := by simp [f,i.property]
    have hg : g (e i) = !(a i) := by simp [g,(e i).property]
    dsimp only [u,v]
    rw [hf,hg]
    by_cases h : r i = b (e i)
    · simp [cost,a,h]
    · have h' := (he i).resolve_left h
      simp [cost,a,h,h']
  have hs : ∑ i, (u i + v (e i)) = 0 := sum_eq_zero (fun i _ => heq i)
  rw [sum_add_distrib,Equiv.sum_comp e v,← sum_add_distrib] at hs
  rw [← sum_attach]
  exact hs

end HalfZero

namespace HalfZero
open OMA.R_shuffle_square_two_cuts_R2 OMA.S_shuffle_square_two_cuts Finset

def places (w : Word) (x : Fin 2) : Finset ℕ :=
  (range w.length).filter fun i => w[i]? = some x

def rank (A : Finset ℕ) (i : ℕ) := (A.filter (· < i)).card

def Feasible (w : Word) : Prop :=
  ∃ A : Finset ℕ, A ⊆ places w 1 ∧ A.card = (places w 1 \ A).card ∧
    Test (places w 0) (rank A) (rank (places w 1 \ A))

def expand (w : Word) : Word :=
  w.flatMap fun a => if a = 0 then [0,0] else [1]

lemma expand_append (u v : Word) : expand (u ++ v) = expand u ++ expand v := by
  simp only [expand,List.flatMap_append]

def off (w : Word) (i : ℕ) := (expand (w.take i)).length

lemma block {w : Word} {n : ℕ} (h : n < w.length) :
    expand (w.take (n+1)) = expand (w.take n) ++
      (if w[n] = 0 then [0,0] else [1]) := by
  rw [List.take_succ_eq_append_getElem h,expand_append]
  simp [expand]

lemma earlier {w : Word} {i j : ℕ} (h : i < j) (hj : j ≤ w.length) :
    off w i + (if w[i]? = some 0 then 2 else 1) ≤ off w j := by
  have hi : i < w.length := h.trans_le hj
  have hs : off w i + (if w[i]? = some 0 then 2 else 1) = off w (i+1) := by
    unfold off
    rw [block hi,List.getElem?_eq_getElem hi]
    by_cases hz : w[i] = 0 <;> simp [hz]
  rw [hs]
  have hi' : i+1 ≤ j := h
  clear h
  induction j, hi' using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    apply le_trans (ih (by omega))
    unfold off
    rw [block (show k < w.length by omega), List.length_append]
    omega

def select (s : ℕ → Bool) (x : Word) : Word :=
  ((List.range x.length).filter s).filterMap fun i => x[i]?

lemma select_extend (s : ℕ → Bool) (x : Word) (a : Fin 2) :
    select s (x ++ [a]) = if s x.length then select s x ++ [a] else select s x := by
  have h : ((List.range x.length).filter s).filterMap (fun i => (x ++ [a])[i]?) =
      ((List.range x.length).filter s).filterMap (fun i => x[i]?) := by
    apply List.filterMap_congr
    intro i hi
    exact List.getElem?_append_left (List.mem_range.mp (List.mem_filter.mp hi).1)
  cases se : s x.length <;>
    simp [select,List.range_succ,h,se]

lemma select_eq_pick (s : ℕ → Bool) (x : Word) (S : Finset ℕ)
    (h : ∀ i < x.length, i ∈ S ↔ s i = true) : select s x = pick x S := by
  unfold select pick
  congr 1
  apply List.filter_congr
  intro i hi
  simp [h i (List.mem_range.mp hi)]

lemma square_select (x : Word) :
    IsShuffleSquare x ↔ ∃ s : ℕ → Bool, select s x = select (fun i => !(s i)) x := by
  constructor
  · rintro ⟨S,h⟩
    refine ⟨fun i => decide (i ∈ S),?_⟩
    rw [select_eq_pick _ _ S (by simp),select_eq_pick _ _ (range x.length \ S)
      (fun i hi => by simp [hi])]
    exact h
  · rintro ⟨s,h⟩
    let S := (range x.length).filter (fun i => s i)
    refine ⟨S,?_⟩
    rw [select_eq_pick _ _ S (fun i hi => by simp [S,hi]),
      select_eq_pick _ _ (range x.length \ S) (fun i hi => by simp [S,hi])] at h
    exact h

end HalfZero

namespace HalfZero
open OMA.R_shuffle_square_two_cuts_R2 OMA.S_shuffle_square_two_cuts Finset

/-- A position in the expanded word carrying the first bit of each block
and the optional second bit of each zero block. -/
def entry (w : Word) (i k : ℕ) :=
  k = off w i ∨ (w[i]? = some 0 ∧ k = off w i + 1)

lemma unique_entry {w : Word} {i j k : ℕ}
    (hi : i < w.length) (hj : j < w.length)
    (a : entry w i k) (b : entry w j k) : i = j := by
  have t : ∀ i j, i < j → j < w.length → entry w i k → entry w j k → False := by
    intro x y h hy hx hk
    have e := earlier h hy.le
    rcases hx with h₁ | ⟨hz,h₁⟩ <;> rcases hk with u | ⟨_,u⟩ <;>
      split_ifs at e <;> omega
  exact le_antisymm (le_of_not_gt (fun h => t j i h hi b a))
    (le_of_not_gt (fun h => t i j h hj a b))

lemma prescribe (w : Word) (f g : ℕ → Bool) :
    ∃ s : ℕ → Bool,
      (∀ i < w.length, s (off w i) = f i) ∧
      (∀ i ∈ places w 0, s (off w i + 1) = g i) := by
  classical
  let val := fun i k => if k = off w i then f i else g i
  let s := fun k => decide (∃ i, i < w.length ∧ entry w i k ∧ val i k = true)
  have read (i k : ℕ) (hi : i < w.length) (he : entry w i k) : s k = val i k := by
    have test : (∃ j, j < w.length ∧ entry w j k ∧ val j k = true) ↔ val i k = true := by
      constructor
      · rintro ⟨j,hj,hk,ht⟩
        rwa [unique_entry hi hj he hk]
      · exact fun h => ⟨i,hi,he,h⟩
    simp [s,test]
  refine ⟨s,fun i hi => ?_,fun i hi => ?_⟩
  · rw [read i _ hi (Or.inl rfl)]
    simp [val]
  · have h := mem_filter.mp hi
    rw [read i _ (mem_range.mp h.1) (Or.inr ⟨h.2,rfl⟩)]
    simp [val]

def mark (w : Word) (s : ℕ → Bool) : Finset ℕ :=
  (places w 1).filter (fun i => s (off w i))

lemma mark_neg (w : Word) (s : ℕ → Bool) :
    mark w (fun k => !(s k)) = places w 1 \ mark w s := by
  ext i
  simp only [mark,mem_filter,mem_sdiff]
  cases s (off w i) <;> simp

lemma choose_bits (w : Word) (A : Finset ℕ) (ha : A ⊆ places w 1) (f g : ℕ → Bool) :
    ∃ s : ℕ → Bool, mark w s = A ∧
      ∀ i ∈ places w 0, s (off w i) = f i ∧ s (off w i + 1) = g i := by
  obtain ⟨s,hs,ht⟩ := prescribe w (fun i => if w[i]? = some 1 then decide (i ∈ A) else f i) g
  refine ⟨s,?_,?_⟩
  · ext i
    rw [mark,mem_filter]
    constructor
    · rintro ⟨h,h'⟩
      obtain ⟨hl,ho⟩ := mem_filter.mp h
      simpa [hs i (mem_range.mp hl),ho] using h'
    · intro hi
      obtain ⟨hl,ho⟩ := mem_filter.mp (ha hi)
      exact ⟨ha hi,by simp [hs i (mem_range.mp hl),ho,hi]⟩
  · intro i hi
    obtain ⟨hl,hz⟩ := mem_filter.mp hi
    exact ⟨by simp [hs i (mem_range.mp hl),hz],ht i hi⟩

end HalfZero

namespace HalfZero
open OMA.R_shuffle_square_two_cuts_R2 OMA.S_shuffle_square_two_cuts Finset

def blue (s : ℕ → Bool) := fun i => !(s i)

def both (w : Word) (s : ℕ → Bool) (p : Price) (i : ℕ) :=
  let r := rank (mark w s) i
  let b := rank (mark w (blue s)) i
  cost p r b (s (off w i)) + cost p r b (s (off w i + 1))

section
variable (H : Word → Price → ℤ)
    (hn : ∀ p, H [] p = 0)
    (hs : ∀ x a p, H (x ++ [a]) p =
      H x p + if a = 0 then p (x.count 1) else 0)

include hs in
lemma add_zero (x : Word) (s : ℕ → Bool) (p : Price) :
    H (select s (x ++ [0])) p - H (select (blue s) (x ++ [0])) p =
      H (select s x) p - H (select (blue s) x) p +
      cost p ((select s x).count 1) ((select (blue s) x).count 1) (s x.length) := by
  rw [select_extend,select_extend]
  cases h : s x.length <;> simp [blue,h,hs,cost] <;> ring

lemma count_zero (x : Word) (s : ℕ → Bool) :
    (select s (x ++ [0])).count 1 = (select s x).count 1 := by
  rw [select_extend]
  split <;> simp

include hs in
lemma add_one (x : Word) (s : ℕ → Bool) (p : Price) :
    H (select s (x ++ [1])) p = H (select s x) p := by
  rw [select_extend]
  split <;> simp [hs]

lemma split_zero (x : Word) : x ++ [0,0] = (x ++ [0]) ++ [0] := by simp

lemma count_prefix (w : Word) (n : ℕ) (h : n ≤ w.length) (s : ℕ → Bool) :
    (select s (expand (w.take n))).count 1 = rank (mark w s) n := by
  induction n with
  | zero => simp [rank,select,expand]
  | succ n ih =>
    have hl : n < w.length := h
    specialize ih hl.le
    have e : n ∈ mark w s ↔ w[n] = 1 ∧ s (off w n) = true := by
      simp [mark,places,hl]
    have hn' : n ∉ (mark w s).filter (· < n) := by simp
    rw [block hl,rank,lt_step]
    have h01 : w[n] = 0 ∨ w[n] = 1 := by
      generalize w[n] = x
      fin_cases x <;> simp
    rcases h01 with hz|ho
    · rw [if_pos hz,split_zero,count_zero,count_zero,ih]
      simp [e,hz,rank]
    · have hnot : w[n] ≠ 0 := by simp [ho]
      rw [if_neg hnot,select_extend]
      have hlen : (expand (w.take n)).length = off w n := rfl
      rw [hlen]
      cases he : s (off w n) <;> simp [e,ho,he,hn',ih,rank]

include hn hs in
lemma prefix_weights (w : Word) (n : ℕ) (h : n ≤ w.length) (s : ℕ → Bool) (p : Price) :
    H (select s (expand (w.take n))) p - H (select (blue s) (expand (w.take n))) p =
      ∑ i ∈ (places w 0).filter (· < n), both w s p i := by
  induction n with
  | zero => simp [select,expand,hn]
  | succ n ih =>
    have hl : n < w.length := h
    specialize ih hl.le
    have e : n ∈ places w 0 ↔ w[n] = 0 := by simp [places,hl]
    have hn' : n ∉ (places w 0).filter (· < n) := by simp
    rw [block hl,lt_step]
    by_cases hz : w[n] = 0
    · rw [if_pos hz,if_pos (e.mpr hz),sum_insert hn',split_zero,
          add_zero H hs,add_zero H hs,ih,count_zero,count_zero,
          count_prefix w n hl.le,count_prefix w n hl.le]
      simp only [both,off,List.length_append,List.length_singleton]
      ring
    · rw [if_neg hz,if_neg (mt e.mp hz),add_one H hs,add_one H hs,ih]

lemma count_all (w : Word) (s : ℕ → Bool) :
    (select s (expand w)).count 1 = (mark w s).card := by
  have e : (mark w s).filter (· < w.length) = mark w s :=
    filter_true_of_mem (fun _ hi => mem_range.mp (mem_filter.mp (mem_filter.mp hi).1).1)
  simpa only [List.take_length,rank,e] using count_prefix w w.length le_rfl s

include hn hs in
lemma weights_all (w : Word) (s : ℕ → Bool) (p : Price) :
    H (select s (expand w)) p - H (select (blue s) (expand w)) p =
      ∑ i ∈ places w 0, both w s p i := by
  have e : (places w 0).filter (· < w.length) = places w 0 :=
    filter_true_of_mem (fun _ hi => mem_range.mp (mem_filter.mp hi).1)
  simpa only [List.take_length,e] using prefix_weights H hn hs w w.length le_rfl s p

end
end HalfZero

namespace HalfZero
open OMA.R_shuffle_square_two_cuts_R2 OMA.S_shuffle_square_two_cuts Finset

/-- R2.H1 feasibility at fixed cuts is exactly an ordinary shuffle
square on the word in which each zero has been duplicated. -/
theorem feasible_iff (w : Word) : Feasible w ↔ IsShuffleSquare (expand w) := by
  obtain ⟨H,hn,hs⟩ := weights_exist
  rw [square_select]
  constructor
  · rintro ⟨A,ha,hc,h⟩
    obtain ⟨f,g,hfg⟩ := test_balanced h
    obtain ⟨s,hA,hbits⟩ := choose_bits w A ha f g
    have hmark : mark w (blue s) = places w 1 \ mark w s := mark_neg w s
    refine ⟨s,equal_of_weights H hn hs (select s (expand w)) (select (blue s) (expand w)) ?_ ?_⟩
    · rw [count_all,count_all,hmark,hA]
      exact hc
    · intro p
      apply sub_eq_zero.mp
      rw [weights_all H hn hs w s p,← hfg p]
      apply sum_congr rfl
      intro i hi
      obtain ⟨e₁,e₂⟩ := hbits i hi
      simp only [both,hmark,hA,e₁,e₂]
  · rintro ⟨s,he⟩
    change select s (expand w) = select (blue s) (expand w) at he
    have hc := congrArg (fun x : Word => x.count 1) he
    have hmark : mark w (blue s) = places w 1 \ mark w s := mark_neg w s
    rw [count_all,count_all,hmark] at hc
    refine ⟨mark w s,filter_subset _ _,hc,?_⟩
    apply balanced_test (f:=fun i => s (off w i)) (g:=fun i => s (off w i+1))
    intro p
    have h := weights_all H hn hs w s p
    rw [he,sub_self] at h
    simpa only [both,hmark] using h.symm

def Blocks (P : Word → Prop) (w : Word) : Prop :=
  ∃ a b c : Word, w = a ++ b ++ c ∧ ∃ σ : Equiv.Perm (Fin 3),
    P (List.ofFn fun i => ![a,b,c] (σ i)).flatten

/-- All cuts are chosen in the original word, before doubling. -/
def Doubled : Prop :=
  ∀ w : Word, (∀ d, Even (w.count d)) → Blocks (fun u => IsShuffleSquare (expand u)) w

theorem h1_iff : H1 ↔ Doubled := by
  have eq : Feasible = (fun u => IsShuffleSquare (expand u)) :=
    funext (fun w => propext (feasible_iff w))
  unfold Doubled
  rw [← eq]
  rfl

end HalfZero

/-! Useful constructions. The inductive presentation follows CutBase.lean
in the two-cuts-eight-ones project. -/

namespace HalfZero
open OMA.S_shuffle_square_two_cuts

abbrev Bit := Fin 2

inductive Mix : Word → Word → Word → Prop
  | nil : Mix [] [] []
  | left {a : Bit} {x y w} : Mix x y w → Mix (a::x) y (a::w)
  | right {a : Bit} {x y w} : Mix x y w → Mix x (a::y) (a::w)

variable {a b c d x y w : Word}

lemma Mix.flip (h : Mix x y w) : Mix y x w := by
  induction h with
  | nil => exact .nil
  | left _ ih => exact .right ih
  | right _ ih => exact .left ih

lemma Mix.app (h : Mix x y w) (g : Mix a b c) :
    Mix (x++a) (y++b) (w++c) := by
  induction h with
  | nil => exact g
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih

lemma one_side (w : Word) : Mix w [] w := by
  induction w with
  | nil => exact .nil
  | cons _ _ ih => exact .left ih

lemma Mix.dbl (h : Mix x y w) : Mix (expand x) (expand y) (expand w) := by
  induction h with
  | nil => exact .nil
  | @left a x y w _ ih =>
    fin_cases a
    · exact .left (.left ih)
    · exact .left ih
  | @right a x y w _ ih =>
    fin_cases a
    · exact .right (.right ih)
    · exact .right ih

def consBit (b : Bool) (f : ℕ → Bool) : ℕ → Bool
  | 0 => b
  | i+1 => f i

lemma select_cons (a : Bit) (w : Word) (f : ℕ → Bool) :
    select f (a::w) = if f 0 then a :: select (f ∘ Nat.succ) w else select (f ∘ Nat.succ) w := by
  cases h : f 0 <;> simp [select,List.range_succ_eq_map,h,List.filter_map,
    List.filterMap_map,Function.comp_def]

lemma Mix.bits (h : Mix x y w) :
    ∃ f : ℕ → Bool, select f w = x ∧ select (fun i => !(f i)) w = y := by
  induction h with
  | nil => exact ⟨fun _ => false,rfl,rfl⟩
  | left _ ih =>
    obtain ⟨f,rfl,rfl⟩ := ih
    refine ⟨consBit true f,?_,?_⟩ <;> rw [select_cons] <;> rfl
  | right _ ih =>
    obtain ⟨f,rfl,rfl⟩ := ih
    refine ⟨consBit false f,?_,?_⟩ <;> rw [select_cons] <;> rfl

lemma Mix.square (h : Mix x x w) : IsShuffleSquare w := by
  obtain ⟨f,hx,hy⟩ := h.bits
  exact (square_select w).mpr ⟨f,hx.trans hy.symm⟩

lemma Mix.feasible (h : Mix x x w) : Feasible w :=
  (feasible_iff w).mpr h.dbl.square

lemma selected (w : Word) (f : ℕ → Bool) :
    Mix (select f w) (select (fun i => !(f i)) w) w := by
  induction w generalizing f with
  | nil => simp [select]; exact .nil
  | cons a w ih =>
    rw [select_cons,select_cons]
    cases h : f 0
    · exact .right (ih (f ∘ Nat.succ))
    · exact .left (ih (f ∘ Nat.succ))

lemma square_mix (h : IsShuffleSquare w) : ∃ t, Mix t t w := by
  obtain ⟨s,e⟩ := (square_select w).mp h
  have t := selected w s
  rw [e] at t
  exact ⟨_,t⟩

lemma feasible_of_square (h : IsShuffleSquare w) : Feasible w := by
  obtain ⟨_,t⟩ := square_mix h
  exact t.feasible

lemma use_rotation {P : Word → Prop} (hu : w = a ++ b) (h : P (b ++ a)) : Blocks P w := by
  refine ⟨a,b,[],by simpa using hu,Equiv.swap 0 1,?_⟩
  simp only [List.ofFn_succ,List.ofFn_zero]
  change P [b,a,[]].flatten
  simpa using h

lemma prefix_cut {P : Word → Prop} (hu : w = a ++ b ++ c) (h : P (b ++ a ++ c)) :
    Blocks P w := by
  refine ⟨a,b,c,hu,Equiv.swap 0 1,?_⟩
  simp only [List.ofFn_succ,List.ofFn_zero]
  change P [b,a,c].flatten
  simpa using h

end HalfZero

namespace HalfZero
open OMA.S_shuffle_square_two_cuts

def run (z : Bit) (n : ℕ) := List.replicate n z

lemma run_add (z : Bit) (n m : ℕ) : run z (n+m) = run z n ++ run z m := by
  exact List.replicate_add n m z

lemma by_color (z o : Bit) (hne : z ≠ o) (w : Word) :
    Mix (run o (w.count o)) (run z (w.count z)) w := by
  induction w with
  | nil => exact .nil
  | cons a w ih =>
    have h : a = z ∨ a = o := by
      fin_cases a <;> fin_cases z <;> fin_cases o <;> simp_all
    rcases h with h|h
    · subst a
      simpa only [List.count_cons_of_ne hne,List.count_cons_self,run,List.replicate_succ] using
        (Mix.right (a:=z) ih)
    · subst a
      simpa only [List.count_cons_of_ne (Ne.symm hne),List.count_cons_self,run,List.replicate_succ] using
        (Mix.left (a:=o) ih)

lemma split_count (o : Bit) (w : Word) (n : ℕ) (h : n ≤ w.count o) :
    ∃ x y, w = x ++ y ∧ x.count o = n := by
  induction w generalizing n with
  | nil => exact ⟨[],[],rfl,by simp at h; simp [h]⟩
  | cons a w ih =>
    cases n with
    | zero => exact ⟨[],_,rfl,rfl⟩
    | succ n =>
      by_cases ho : a = o
      · subst a
        obtain ⟨x,y,e,hx⟩ := ih n (by simpa [List.count_cons] using h)
        exact ⟨o::x,y,by simp [e],by simp [hx]⟩
      · obtain ⟨x,y,e,hx⟩ := ih (n+1) (by simpa [List.count_cons,ho] using h)
        exact ⟨a::x,y,by simp [e],by simp [hx,ho]⟩

lemma padded (z o : Bit) (hne : z ≠ o) (x y : Word) (h : x.count o = y.count o) :
    Mix (run z (x.count z) ++ run o (x.count o) ++ run z (y.count z))
        (run z (x.count z) ++ run o (x.count o) ++ run z (y.count z))
        (run z (x.count z) ++ x ++ y ++ run z (y.count z)) := by
  have t := (((one_side (run z (x.count z))).app (by_color z o hne x)).app
    (by_color z o hne y).flip).app (one_side (run z (y.count z))).flip
  simpa only [List.append_nil,List.nil_append,h] using t

/-- A run supplying at least half the copies of its letter suffices for
a rotation, regardless of the total length or the number of other runs. -/
theorem long_run (z o : Bit) (hne : z ≠ o) (a b : Word) (n : ℕ)
    (w : Word) (hw : w = a ++ run z n ++ b)
    (he : ∀ t, Even (w.count t)) (h : a.count z + b.count z ≤ n) :
    ∃ l r, w = l ++ r ∧ IsShuffleSquare (r ++ l) := by
  obtain ⟨m,hm⟩ := he o
  obtain ⟨k,hk⟩ := he z
  rw [hw] at hm hk
  simp [List.count_append,run,List.count_replicate,hne] at hm hk
  have htotal : (b++a).count o = m+m := by simp only [List.count_append]; omega
  obtain ⟨x,y,eq,hx⟩ := split_count o (b++a) m (by omega)
  rw [eq,List.count_append] at htotal
  have hxy : x.count o = y.count o := by omega
  have hz : b.count z + a.count z = x.count z + y.count z := by
    simpa only [List.count_append] using congrArg (List.count z) eq
  let t := k - (x.count z + y.count z)
  have size : n = y.count z + ((t+t) + x.count z) := by unfold t; omega
  refine ⟨a ++ run z (y.count z),run z ((t+t)+x.count z) ++ b,?_,?_⟩
  · rw [hw,size,run_add z (y.count z)]
    simp only [List.append_assoc]
  · have u : Mix (run z t) (run z t) (run z (t+t)) := by
      rw [run_add]
      simpa using (one_side (run z t)).app (one_side (run z t)).flip
    have q := (u.app (padded z o hne x y hxy)).square
    rw [run_add z (t+t)]
    simp only [List.append_assoc] at q ⊢
    rw [show b ++ (a ++ run z (y.count z)) = x ++ (y ++ run z (y.count z)) by
      rw [← List.append_assoc, eq, List.append_assoc]]
    exact q

theorem h1_long (z : Bit) (a b : Word) (n : ℕ)
    (w : Word) (hw : w = a ++ run z n ++ b)
    (he : ∀ t, Even (w.count t)) (h : a.count z + b.count z ≤ n) :
    Blocks Feasible w := by
  let o : Bit := if z = 0 then 1 else 0
  have hn : z ≠ o := by unfold o; fin_cases z <;> decide
  obtain ⟨l,r,hl,hr⟩ := long_run z o hn a b n w hw he h
  exact use_rotation hl (feasible_of_square hr)

end HalfZero

namespace HalfZero

def z := run 0

lemma z_add (a b : ℕ) : z (a+b) = z a ++ z b := run_add _ a b

lemma double_z (n : ℕ) : expand (z n) = z (2*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ, z_add (2*n), z_add n 1,expand_append,ih]
    rfl

def Store (w : Word) (q : ℕ) : Prop :=
  ∃ x, Mix (x ++ z (2*q)) x (expand w)

def Interval (w : Word) (lo hi : ℕ) : Prop :=
  lo ≤ hi ∧ ∀ q, lo ≤ q → q ≤ hi → Store w q

def Packet (w : Word) (l c r : ℕ) : Prop :=
  ∀ s, l ≤ s → s ≤ l+c → ∃ x,
    Mix (x ++ z (2*(l+c+r-s))) (z (2*s) ++ x) (expand w)

lemma block_color (w : Word) :
    Mix (run 1 (w.count 1)) (z (2*w.count 0)) (expand w) := by
  have t := (by_color 0 1 (by decide) w).dbl
  have e (i : ℕ) : expand (run 1 i) = run 1 i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [run_add 1 i 1,expand_append,ih]
      rfl
  rw [e] at t
  rw [← double_z]
  exact t

lemma make_packet (u v : Word) (l c r : ℕ)
    (hu : u.count 0 = l) (hv : v.count 0 = r) (ho : u.count 1 = v.count 1) :
    Packet (u ++ z c ++ v) l c r := by
  intro s h₁ h₂
  let i := s-l
  let j := c-i
  have e : c = i+j := by unfold j i; omega
  have t := (((block_color u).app (one_side (z (2*i))).flip).app
    (one_side (z (2*j)))).app (block_color v).flip
  rw [hu,hv,ho] at t
  refine ⟨run 1 (v.count 1),?_⟩
  have hl : 2*s = 2*l+2*i := by unfold i; omega
  have hr : 2*(l+c+r-s) = 2*j+2*r := by unfold j i; omega
  rw [expand_append,expand_append,double_z,hl,hr,
    show 2*c = 2*i+2*j from by omega,z_add (2*i),z_add (2*j),z_add (2*l)]
  simpa only [List.append_nil,List.nil_append,List.append_assoc] using t

lemma z_split (a b k : ℕ) (h : a+b = 2*k) : Mix (z a) (z b) (expand (z k)) := by
  rw [double_z,← h,z_add]
  simpa using (one_side (z a)).app (one_side (z b)).flip

lemma interval_start (a : ℕ) : Interval (z a) 0 a := by
  refine ⟨by omega,?_⟩
  intro q _ h
  refine ⟨z (a-q),?_⟩
  rw [← z_add]
  exact z_split _ _ _ (by omega)

lemma add_gap {w : Word} {q : ℕ} (h : Store w q) (d t : ℕ)
    (h₁ : q ≤ t+d) (h₂ : t ≤ q+d) : Store (w ++ z d) t := by
  obtain ⟨x,hx⟩ := h
  let a := (d+t)-q
  let b := (d+q)-t
  have ez := z_split a b d (by unfold a b; omega)
  have he : b+2*t = 2*q+a := by unfold a b; omega
  refine ⟨x ++ z b,?_⟩
  have v := hx.app ez
  rw [expand_append,List.append_assoc,← z_add,he,z_add]
  simp only [List.append_assoc] at v ⊢
  exact v

lemma attach {w v : Word} {q l c r s : ℕ} (h : Store w q) (d : ℕ)
    (hv : Packet v l c r) (hs : l ≤ s) (ht : s ≤ l+c)
    (h₁ : q ≤ s+d) (h₂ : s ≤ q+d) :
    Store (w ++ z d ++ v) (l+c+r-s) := by
  obtain ⟨x,hx⟩ := add_gap h d s h₁ h₂
  obtain ⟨y,hy⟩ := hv s hs ht
  refine ⟨x ++ z (2*s) ++ y,?_⟩
  rw [expand_append]
  simpa only [List.append_assoc] using hx.app hy

end HalfZero

namespace HalfZero
open OMA.S_shuffle_square_two_cuts

lemma step {w v : Word} {lo hi l c r : ℕ}
    (h : Interval w lo hi) (hv : Packet v l c r) (d : ℕ)
    (h₁ : l ≤ hi) (h₂ : lo ≤ l+c) :
    Interval (w ++ v ++ z d) (max (r-d) (l+c+r-hi-d)) (min (r+c+d) (l+c+r+d-lo)) := by
  obtain ⟨hl,hh⟩ := h
  refine ⟨by omega,?_⟩
  intro q hq hq'
  let s := max (max lo l) (l+c+r-(q+d))
  have hs : lo ≤ s ∧ s ≤ hi ∧ l ≤ s ∧ s ≤ l+c := by unfold s; omega
  have hw := hh s hs.1 hs.2.1
  obtain ⟨x,hx⟩ := hw
  obtain ⟨y,hy⟩ := hv s hs.2.2.1 hs.2.2.2
  have hstore : Store (w ++ v) (l+c+r-s) := by
    refine ⟨x ++ z (2*s) ++ y,?_⟩
    rw [expand_append]
    simpa only [List.append_assoc] using hx.app hy
  exact add_gap hstore d q (by unfold s; omega) (by unfold s; omega)

lemma finish {w : Word} {lo hi : ℕ} (h : Interval w lo hi) (hz : lo = 0) : Feasible w := by
  obtain ⟨x,hx⟩ := h.2 0 (le_of_eq hz) (Nat.zero_le _)
  have he : x ++ z (2*0) = x := List.append_nil _
  rw [he] at hx
  exact (feasible_iff _).mpr hx.square

end HalfZero

namespace HalfZero
open OMA.S_shuffle_square_two_cuts

def Rot {α : Type} (P : List α → Prop) (w : List α) :=
  ∃ x y, w = x ++ y ∧ P (y ++ x)

lemma rot_swap {α : Type} {P : List α → Prop} {x y : List α} (h : Rot P (x ++ y)) :
    Rot P (y ++ x) := by
  obtain ⟨a,b,e,t⟩ := h
  rcases List.append_eq_append_iff.mp e with ⟨u,rfl,rfl⟩|⟨u,rfl,rfl⟩
  · exact ⟨u,b ++ x,by simp [List.append_assoc],by simpa [List.append_assoc] using t⟩
  · exact ⟨y ++ a,u,by simp [List.append_assoc],by simpa [List.append_assoc] using t⟩

lemma rot_map {α β : Type} {P : List α → Prop} {Q : List β → Prop}
    (f : α → List β) (h : ∀ t, P t → Q (t.flatMap f)) {s : List α}
    (hs : Rot P s) : Rot Q (s.flatMap f) := by
  obtain ⟨a,b,rfl,t⟩ := hs
  refine ⟨_,_,List.flatMap_append,?_⟩
  simpa only [List.flatMap_append] using h _ t

def marks (g : List ℕ) : Word := g.flatMap fun i => z i ++ [1]
def afterMarks (g : List ℕ) : Word := g.flatMap fun i => [1] ++ z i
def line : List ℕ → Word
  | [] => []
  | a::g => z a ++ afterMarks g

def Circle (g : List ℕ) := Rot (fun s => Feasible (line s)) g

lemma circle_swap {a b : List ℕ} (h : Circle (a ++ b)) : Circle (b ++ a) := rot_swap h

lemma marks_after (g : List ℕ) : [1] ++ marks g = afterMarks g ++ [1] := by
  induction g with
  | nil => rfl
  | cons a g ih =>
    change [1] ++ ((z a ++ [1]) ++ marks g) = (([1] ++ z a) ++ afterMarks g) ++ [1]
    simp only [List.append_assoc,ih]

lemma marks_line (g : List ℕ) (h : g ≠ []) : marks g = line g ++ [1] := by
  cases g with
  | nil => contradiction
  | cons a g =>
    change (z a ++ [1]) ++ marks g = (z a ++ afterMarks g) ++ [1]
    rw [List.append_assoc,marks_after,List.append_assoc]

lemma rev_z (n : ℕ) : (z n).reverse = z n := List.reverse_replicate

lemma rev_line (g : List ℕ) : (line g).reverse = line g.reverse := by
  have t : ∀ a s, line (s ++ [a]) = marks s ++ z a := by
    intro a s
    cases s with
    | nil => simp [line,marks,afterMarks]
    | cons b s =>
      change z b ++ afterMarks (s ++ [a]) = ((z b ++ [1]) ++ marks s) ++ z a
      rw [show afterMarks (s ++ [a]) = afterMarks s ++ ([1] ++ z a) by
        simp [afterMarks]]
      simp only [List.append_assoc,marks_after]
  have u : ∀ s, (afterMarks s).reverse = marks s.reverse := by
    intro s
    induction s with
    | nil => rfl
    | cons a s ih =>
      change (([1] ++ z a) ++ afterMarks s).reverse = marks (a::s).reverse
      rw [List.reverse_append,ih,List.reverse_append,rev_z,List.reverse_cons]
      simp [marks]
  cases g with
  | nil => rfl
  | cons a g =>
    rw [line,List.reverse_cons,t,List.reverse_append,u,rev_z]

lemma Mix.rev {x y w : Word} (h : Mix x y w) : Mix x.reverse y.reverse w.reverse := by
  induction h with
  | nil => exact .nil
  | @left a _ _ _ _ ih =>
    rw [List.reverse_cons,List.reverse_cons]
    simpa only [List.append_nil] using ih.app (Mix.left (a := a) .nil)
  | @right a _ _ _ _ ih =>
    rw [List.reverse_cons,List.reverse_cons]
    simpa only [List.append_nil] using ih.app (Mix.right (a := a) .nil)

lemma expand_rev (w : Word) : expand w.reverse = (expand w).reverse := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [List.reverse_cons,expand_append,ih]
    conv_rhs => rw [show a::w = [a] ++ w by rfl,expand_append,List.reverse_append]
    fin_cases a <;> rfl

lemma rev_feasible (w : Word) (h : Feasible w) : Feasible w.reverse := by
  rw [feasible_iff,expand_rev]
  obtain ⟨x,em⟩ := square_mix ((feasible_iff w).mp h)
  exact em.rev.square

lemma rev_circle (g : List ℕ) (h : Circle g) : Circle g.reverse := by
  obtain ⟨u,v,rfl,t⟩ := h
  refine ⟨v.reverse,u.reverse,List.reverse_append,?_⟩
  change Feasible (line (u.reverse ++ v.reverse))
  rw [← List.reverse_append,← rev_line]
  exact rev_feasible _ t

end HalfZero

namespace HalfZero
open OMA.S_shuffle_square_two_cuts

lemma all_zero (n : ℕ) : Feasible (z n) := finish (interval_start n) rfl

lemma join_feasible {a b : Word} (ha : Feasible a) (hb : Feasible b) :
    Feasible (a ++ b) := by
  obtain ⟨x,hx⟩ := square_mix ((feasible_iff _).mp ha)
  obtain ⟨y,hy⟩ := square_mix ((feasible_iff _).mp hb)
  rw [feasible_iff,expand_append]
  exact (hx.app hy).square

lemma circle_lift (g : List ℕ) (u t : ℕ) (hne : g ≠ [])
    (hc : ∀ s : List ℕ, s.length = g.length → Circle s) :
    Blocks Feasible (marks g ++ z u ++ [1] ++ z t) := by
  have hr : Rot (fun r => Feasible (r ++ [1] ++ z t)) (marks g ++ z u) := by
    apply rot_swap (x := z u) (y := marks g)
    obtain _|⟨a,g⟩ := g
    · contradiction
    change Rot _ (z u ++ ((z a ++ [1]) ++ marks g))
    rw [← List.append_assoc,← List.append_assoc,← z_add]
    obtain ⟨x,y,hxy,hw⟩ := hc ((u+a)::g) rfl
    change Rot _ (marks ((u+a)::g))
    rw [hxy]
    refine ⟨marks x,marks y,List.flatMap_append,?_⟩
    change Feasible (marks y ++ marks x ++ [1] ++ z t)
    have hy : y ++ x ≠ [] := by
      intro e
      simp only [List.append_eq_nil_iff] at e
      simp [e.1,e.2] at hxy
    rw [show marks y ++ marks x = marks (y ++ x) from List.flatMap_append.symm,
      marks_line _ hy,List.append_assoc _ [1] [1]]
    have hm : Mix [1] [1] [1,1] := .left (.right .nil)
    exact join_feasible (join_feasible hw hm.feasible) (all_zero t)
  obtain ⟨a,b,e,h⟩ := hr
  rw [e]
  apply prefix_cut (a := a) (b := b) (c := [1] ++ z t)
  · simp only [List.append_assoc]
  · simpa only [List.append_assoc] using h

lemma to_marks (w : Word) : ∃ g t, w = marks g ++ z t ∧ g.length = w.count 1 := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨[],0,rfl,rfl⟩
  | append_singleton w a ih =>
    obtain ⟨g,t,hw,hg⟩ := ih
    fin_cases a
    · refine ⟨g,t+1,?_,?_⟩
      · rw [hw,z_add,List.append_assoc]
        rfl
      · simp [hg]
    · refine ⟨g ++ [t],0,?_,?_⟩
      · rw [hw,List.append_assoc]
        simp only [marks,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
          show z 0 = [] from rfl]
        rfl
      · simp [hg]

lemma by_gaps {w : Word} {n : ℕ} (h : w.count 1 = n+1) (hn : 0 < n)
    (hc : ∀ g : List ℕ, g.length = n → Circle g) : Blocks Feasible w := by
  obtain ⟨g,t,hw,hg⟩ := to_marks w
  rw [h] at hg
  cases g using List.reverseRecOn with
  | nil => simp at hg
  | append_singleton g u =>
    simp only [List.length_append,List.length_singleton,Nat.add_right_cancel_iff] at hg
    have he : marks (g ++ [u]) = marks g ++ z u ++ [1] := by simp [marks]
    rw [hw,he]
    refine circle_lift g u t ?_ (by rw [hg]; exact hc)
    intro e
    simp [e] at hg
    omega

end HalfZero

namespace HalfZero
set_option maxHeartbeats 3500000 in
lemma cover11 (a b c d e f g h i j k : ℕ) (P : Prop)
    (h1 : b+c ≤ a+b)
    (h2 : c+d ≤ a+b)
    (h3 : d+e ≤ a+b)
    (h4 : e+f ≤ a+b)
    (h5 : f+g ≤ a+b)
    (h6 : g+h ≤ a+b)
    (h7 : h+i ≤ a+b)
    (h8 : i+j ≤ a+b)
    (h9 : j+k ≤ a+b)
    (h10 : k+a ≤ a+b)
    (h0 : b ≤ a)
    (p0 : a ≤ b+c+i+j+k → a+f ≤ b+c+e+g+h+i+j+k → h ≤ f+g → f ≤ e+g+h+i → j ≤ a+k → h+i+j ≤ a+f+g+k → c+j ≤ a+b+d+k → c+h+i+j ≤ a+b+d+f+g+k → P)
    (p1 : a ≤ b+c+d+e → a+j+k ≤ b+c+d+e+i → f+g ≤ h → j ≤ i → c+d+e+f+g ≤ a+b+h+k → P)
    (p2 : h ≤ f+g+i → f ≤ d+e+g+h → d ≤ b+c+e+f → d+h ≤ b+c+e+f+g+i → P)
    (p3 : g+h ≤ i+j → j ≤ f+g+h+i+k → d+e+f+g+h ≤ b+c+i+j → d+e ≤ b+c → P)
    (p4 : f+g+h ≤ i+j → j ≤ e+f+g+h+i+k → b+c+d+e+f+g+h ≤ a+i+j → b+c+d ≤ a → P)
    (p5 : g+h ≤ e+f → e ≤ d+f+g+h+i → g+h+i+j+k ≤ a+b+e+f → P)
    (p6 : a+b+k ≤ c+d+i+j → a+b+f+k ≤ c+d+e+g+i+j → b ≤ c+d → b+f ≤ c+d+e+g → f ≤ d+e+g → i ≤ a+h+j+k → d+i ≤ a+b+c+e+f+h+j+k → P)
    (p7 : e+f ≤ g+h → h ≤ d+e+f+g+i → b+c+d+e+f ≤ a+g+h+k → b+c ≤ a+k → P)
    (p8 : i ≤ g+h+j+k → g ≤ e+f+h+i → e ≤ d+f+g → e+i ≤ d+f+g+h+j+k → P)
    (p9 : e+f+g ≤ d → i+j+k ≤ a+b → e+f+g+h+i+j+k ≤ a+b+d → P)
    (p10 : a+b+c+j+k ≤ d+e+h+i → b+c ≤ d+e → h ≤ a+g+i+j+k → e+h ≤ a+b+c+d+f+g+i+j+k → P)
    (p11 : i ≤ g+h+j+k → g ≤ f+h+i → d ≤ b+c+e → P)
    (p12 : a ≤ b+c+d+j+k → a+g ≤ b+c+d+e+f+h+j+k → e ≤ f+g → g ≤ d+e+f+h → j ≤ a+i+k → c+d+e+j ≤ a+b+f+g+i+k → c+j ≤ a+b+i+k → P) : P := by
  grind (splits := 128)
end HalfZero

namespace HalfZero

lemma pk1 (a : ℕ) :
    Packet (([1]) ++ z a ++ ([1])) (0) a (0) := by
  exact make_packet [1] [1] 0 a 0 rfl rfl rfl

lemma pk2 (a b c : ℕ) :
    Packet (([1] ++ z a ++ [1]) ++ z b ++ ([1] ++ z c ++ [1])) (a) b (c) := by
  apply make_packet <;> simp [z,run,List.count_replicate]

lemma pk3 (a b c d e : ℕ) :
    Packet (([1] ++ z a ++ [1] ++ z b ++ [1]) ++ z c ++ ([1] ++ z d ++ [1] ++ z e ++ [1])) (a+b) c (d+e) := by
  apply make_packet <;> simp [z,run,List.count_replicate]

lemma pk4 (a b c d e f g : ℕ) :
    Packet (([1] ++ z a ++ [1] ++ z b ++ [1] ++ z c ++ [1]) ++ z d ++ ([1] ++ z e ++ [1] ++ z f ++ [1] ++ z g ++ [1])) (a+b+c) d (e+f+g) := by
  apply make_packet <;> simp [z,run,List.count_replicate] <;> omega

set_option maxHeartbeats 1200000 in
lemma layout1 (a b c : ℕ)
    (h0 : b ≤ a+c)
    : Feasible (line [a,b,c]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk1 b) c (by omega) (by omega)
  have hs := finish s1 (by omega)
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 1200000 in
lemma layout11 (a b c d e : ℕ)
    (h0 : d ≤ b+c+e)
    (h1 : b ≤ a+c+d)
    : Feasible (line [a,b,c,d,e]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk1 b) c (by omega) (by omega)
  have s2 := step s1 (pk1 d) e (by omega) (by omega)
  have hs := finish s2 (by omega)
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 1200000 in
lemma layout111 (a b c d e f g : ℕ)
    (h0 : f ≤ d+e+g)
    (h1 : d ≤ b+c+e+f)
    (h2 : b ≤ a+c+d)
    (h3 : b+f ≤ a+c+d+e+g)
    : Feasible (line [a,b,c,d,e,f,g]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk1 b) c (by omega) (by omega)
  have s2 := step s1 (pk1 d) e (by omega) (by omega)
  have s3 := step s2 (pk1 f) g (by omega) (by omega)
  have hs := finish s3 (by omega)
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 1200000 in
lemma layout1111 (a b c d e f g h i : ℕ)
    (h0 : h ≤ f+g+i)
    (h1 : f ≤ d+e+g+h)
    (h2 : d ≤ b+c+e+f)
    (h3 : d+h ≤ b+c+e+f+g+i)
    (h4 : b ≤ a+c+d)
    (h5 : b+f ≤ a+c+d+e+g+h)
    : Feasible (line [a,b,c,d,e,f,g,h,i]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk1 b) c (by omega) (by omega)
  have s2 := step s1 (pk1 d) e (by omega) (by omega)
  have s3 := step s2 (pk1 f) g (by omega) (by omega)
  have s4 := step s3 (pk1 h) i (by omega) (by omega)
  have hs := finish s4 (by omega)
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 1200000 in
lemma layout31 (a b c d e f g h i : ℕ)
    (h0 : e+f ≤ g+h)
    (h1 : h ≤ d+e+f+g+i)
    (h2 : b+c+d+e+f ≤ a+g+h)
    (h3 : b+c ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk3 b c d e f) g (by omega) (by omega)
  have s2 := step s1 (pk1 h) i (by omega) (by omega)
  have hs := finish s2 (by omega)
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 1200000 in
lemma layout11111 (a b c d e f g h i j k : ℕ)
    (h0 : j ≤ h+i+k)
    (h1 : h ≤ f+g+i+j)
    (h2 : f ≤ d+e+g+h)
    (h3 : f+j ≤ d+e+g+h+i+k)
    (h4 : d ≤ b+c+e+f)
    (h5 : d+h ≤ b+c+e+f+g+i+j)
    (h6 : b ≤ a+c+d)
    (h7 : b+f ≤ a+c+d+e+g+h)
    (h8 : b+f+j ≤ a+c+d+e+g+h+i+k)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk1 b) c (by omega) (by omega)
  have s2 := step s1 (pk1 d) e (by omega) (by omega)
  have s3 := step s2 (pk1 f) g (by omega) (by omega)
  have s4 := step s3 (pk1 h) i (by omega) (by omega)
  have s5 := step s4 (pk1 j) k (by omega) (by omega)
  have hs := finish s5 (by omega)
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 1200000 in
lemma layout1121 (a b c d e f g h i j k : ℕ)
    (h0 : h ≤ i+j)
    (h1 : j ≤ g+h+i+k)
    (h2 : f+g+h ≤ d+e+i+j)
    (h3 : f ≤ d+e)
    (h4 : d ≤ b+c+e+f+g)
    (h5 : d+j ≤ b+c+e+f+g+h+i+k)
    (h6 : b ≤ a+c+d)
    (h7 : b+f+g+h ≤ a+c+d+e+i+j)
    (h8 : b+f ≤ a+c+d+e)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk1 b) c (by omega) (by omega)
  have s2 := step s1 (pk1 d) e (by omega) (by omega)
  have s3 := step s2 (pk2 f g h) i (by omega) (by omega)
  have s4 := step s3 (pk1 j) k (by omega) (by omega)
  have hs := finish s4 (by omega)
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 1200000 in
lemma layout1211 (a b c d e f g h i j k : ℕ)
    (h0 : f ≤ g+h)
    (h1 : f+j ≤ g+h+i+k)
    (h2 : j ≤ h+i+k)
    (h3 : h ≤ e+f+g+i+j)
    (h4 : d+e+f ≤ b+c+g+h)
    (h5 : d+e+f+j ≤ b+c+g+h+i+k)
    (h6 : d ≤ b+c)
    (h7 : b ≤ a+c+d+e)
    (h8 : b+h ≤ a+c+d+e+f+g+i+j)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk1 b) c (by omega) (by omega)
  have s2 := step s1 (pk2 d e f) g (by omega) (by omega)
  have s3 := step s2 (pk1 h) i (by omega) (by omega)
  have s4 := step s3 (pk1 j) k (by omega) (by omega)
  have hs := finish s4 (by omega)
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 1200000 in
lemma layout131 (a b c d e f g h i j k : ℕ)
    (h0 : g+h ≤ i+j)
    (h1 : j ≤ f+g+h+i+k)
    (h2 : d+e+f+g+h ≤ b+c+i+j)
    (h3 : d+e ≤ b+c)
    (h4 : b ≤ a+c+d+e+f)
    (h5 : b+j ≤ a+c+d+e+f+g+h+i+k)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk1 b) c (by omega) (by omega)
  have s2 := step s1 (pk3 d e f g h) i (by omega) (by omega)
  have s3 := step s2 (pk1 j) k (by omega) (by omega)
  have hs := finish s3 (by omega)
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 1200000 in
lemma layout23 (a b c d e f g h i j k : ℕ)
    (h0 : d ≤ e+f+g+h)
    (h1 : i+j ≤ k)
    (h2 : f+g+h+i+j ≤ c+d+e+k)
    (h3 : f+g ≤ c+d+e)
    (h4 : b+c+d ≤ a+e+f+g+h)
    (h5 : b ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk2 b c d) e (by omega) (by omega)
  have s2 := step s1 (pk3 f g h i j) k (by omega) (by omega)
  have hs := finish s2 (by omega)
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 1200000 in
lemma layout41 (a b c d e f g h i j k : ℕ)
    (h0 : f+g+h ≤ i+j)
    (h1 : j ≤ e+f+g+h+i+k)
    (h2 : b+c+d+e+f+g+h ≤ a+i+j)
    (h3 : b+c+d ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk4 b c d e f g h) i (by omega) (by omega)
  have s2 := step s1 (pk1 j) k (by omega) (by omega)
  have hs := finish s2 (by omega)
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

end HalfZero

namespace HalfZero

set_option maxHeartbeats 1700000 in
lemma directed3 (a b c : ℕ)
    (_h1 : b+c ≤ a+b)
    (_h2 : c+a ≤ a+b)
    (h0 : b ≤ a)
    : Circle [a,b,c] := by
  refine ⟨[],[a,b,c],rfl,?_⟩
  apply layout1 a b c
  omega

set_option maxHeartbeats 1700000 in
lemma maximumAt3 (a b c : ℕ)
    (h1 : b+c ≤ a+b)
    (h2 : c+a ≤ a+b)
    : Circle [a,b,c] := by
  by_cases h0 : b ≤ a
  · exact directed3 a b c h1 h2 h0
  · have hm : Circle [b,a,c] := by
      apply directed3 <;> omega
    exact circle_swap (a := [c]) (b := [a,b]) (rev_circle [b,a,c] hm)

set_option maxHeartbeats 2800000 in
lemma all3 (a b c : ℕ) : Circle [a,b,c] := by
  let S : Finset ℕ := {a+b,b+c,c+a}
  obtain ⟨m,hm,hmax⟩ := Finset.exists_max_image S id ⟨a+b,by simp [S]⟩
  have h0 : a+b ≤ m := hmax (a+b) (by simp [S])
  have h1 : b+c ≤ m := hmax (b+c) (by simp [S])
  have h2 : c+a ≤ m := hmax (c+a) (by simp [S])
  simp only [S,Finset.mem_insert,Finset.mem_singleton] at hm
  rcases hm with rfl|rfl|rfl
  · exact maximumAt3 a b c h1 h2
  · exact circle_swap (a := [b,c]) (b := [a])
      (maximumAt3 b c a h2 h0)
  · exact circle_swap (a := [c]) (b := [a,b])
      (maximumAt3 c a b h0 h1)

lemma length3 (s : List ℕ) (hs : s.length = 3) : Circle s := by
  rcases s with _|⟨a,s⟩
  · simp at hs
  rcases s with _|⟨b,s⟩
  · simp at hs
  rcases s with _|⟨c,s⟩
  · simp at hs
  simp at hs
  subst s
  exact all3 a b c

set_option maxHeartbeats 1700000 in
lemma directed5 (a b c d e : ℕ)
    (_h1 : b+c ≤ a+b)
    (_h2 : c+d ≤ a+b)
    (h3 : d+e ≤ a+b)
    (_h4 : e+a ≤ a+b)
    (h0 : b ≤ a)
    : Circle [a,b,c,d,e] := by
  refine ⟨[a,b,c],[d,e],rfl,?_⟩
  apply layout11 d e a b c <;> omega

set_option maxHeartbeats 1700000 in
lemma maximumAt5 (a b c d e : ℕ)
    (h1 : b+c ≤ a+b)
    (h2 : c+d ≤ a+b)
    (h3 : d+e ≤ a+b)
    (h4 : e+a ≤ a+b)
    : Circle [a,b,c,d,e] := by
  by_cases h0 : b ≤ a
  · exact directed5 a b c d e h1 h2 h3 h4 h0
  · have hm : Circle [b,a,e,d,c] := by
      apply directed5 <;> omega
    exact circle_swap (a := [c,d,e]) (b := [a,b]) (rev_circle [b,a,e,d,c] hm)

set_option maxHeartbeats 2800000 in
lemma all5 (a b c d e : ℕ) : Circle [a,b,c,d,e] := by
  let S : Finset ℕ := {a+b,b+c,c+d,d+e,e+a}
  obtain ⟨m,hm,hmax⟩ := Finset.exists_max_image S id ⟨a+b,by simp [S]⟩
  have h0 : a+b ≤ m := hmax (a+b) (by simp [S])
  have h1 : b+c ≤ m := hmax (b+c) (by simp [S])
  have h2 : c+d ≤ m := hmax (c+d) (by simp [S])
  have h3 : d+e ≤ m := hmax (d+e) (by simp [S])
  have h4 : e+a ≤ m := hmax (e+a) (by simp [S])
  simp only [S,Finset.mem_insert,Finset.mem_singleton] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl
  · exact maximumAt5 a b c d e h1 h2 h3 h4
  · exact circle_swap (a := [b,c,d,e]) (b := [a])
      (maximumAt5 b c d e a h2 h3 h4 h0)
  · exact circle_swap (a := [c,d,e]) (b := [a,b])
      (maximumAt5 c d e a b h3 h4 h0 h1)
  · exact circle_swap (a := [d,e]) (b := [a,b,c])
      (maximumAt5 d e a b c h4 h0 h1 h2)
  · exact circle_swap (a := [e]) (b := [a,b,c,d])
      (maximumAt5 e a b c d h0 h1 h2 h3)

lemma length5 (s : List ℕ) (hs : s.length = 5) : Circle s := by
  rcases s with _|⟨a,s⟩
  · simp at hs
  rcases s with _|⟨b,s⟩
  · simp at hs
  rcases s with _|⟨c,s⟩
  · simp at hs
  rcases s with _|⟨d,s⟩
  · simp at hs
  rcases s with _|⟨e,s⟩
  · simp at hs
  simp at hs
  subst s
  exact all5 a b c d e

set_option maxHeartbeats 1700000 in
lemma directed7 (a b c d e f g : ℕ)
    (_h1 : b+c ≤ a+b)
    (_h2 : c+d ≤ a+b)
    (_h3 : d+e ≤ a+b)
    (_h4 : e+f ≤ a+b)
    (h5 : f+g ≤ a+b)
    (_h6 : g+a ≤ a+b)
    (h0 : b ≤ a)
    : Circle [a,b,c,d,e,f,g] := by
  have p0 : f ≤ d+e+g → d ≤ b+c+e+f → Circle [a,b,c,d,e,f,g] := by
    intro q0 q1
    refine ⟨[],[a,b,c,d,e,f,g],rfl,?_⟩
    apply layout111 a b c d e f g <;> omega
  have p1 : e ≤ d+f+g → Circle [a,b,c,d,e,f,g] := by
    intro q0
    refine ⟨[a,b,c],[d,e,f,g],rfl,?_⟩
    apply layout111 d e f g a b c <;> omega
  grind

set_option maxHeartbeats 1700000 in
lemma maximumAt7 (a b c d e f g : ℕ)
    (h1 : b+c ≤ a+b)
    (h2 : c+d ≤ a+b)
    (h3 : d+e ≤ a+b)
    (h4 : e+f ≤ a+b)
    (h5 : f+g ≤ a+b)
    (h6 : g+a ≤ a+b)
    : Circle [a,b,c,d,e,f,g] := by
  by_cases h0 : b ≤ a
  · exact directed7 a b c d e f g h1 h2 h3 h4 h5 h6 h0
  · have hm : Circle [b,a,g,f,e,d,c] := by
      apply directed7 <;> omega
    exact circle_swap (a := [c,d,e,f,g]) (b := [a,b]) (rev_circle [b,a,g,f,e,d,c] hm)

set_option maxHeartbeats 2800000 in
lemma all7 (a b c d e f g : ℕ) : Circle [a,b,c,d,e,f,g] := by
  let S : Finset ℕ := {a+b,b+c,c+d,d+e,e+f,f+g,g+a}
  obtain ⟨m,hm,hmax⟩ := Finset.exists_max_image S id ⟨a+b,by simp [S]⟩
  have h0 : a+b ≤ m := hmax (a+b) (by simp [S])
  have h1 : b+c ≤ m := hmax (b+c) (by simp [S])
  have h2 : c+d ≤ m := hmax (c+d) (by simp [S])
  have h3 : d+e ≤ m := hmax (d+e) (by simp [S])
  have h4 : e+f ≤ m := hmax (e+f) (by simp [S])
  have h5 : f+g ≤ m := hmax (f+g) (by simp [S])
  have h6 : g+a ≤ m := hmax (g+a) (by simp [S])
  simp only [S,Finset.mem_insert,Finset.mem_singleton] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact maximumAt7 a b c d e f g h1 h2 h3 h4 h5 h6
  · exact circle_swap (a := [b,c,d,e,f,g]) (b := [a])
      (maximumAt7 b c d e f g a h2 h3 h4 h5 h6 h0)
  · exact circle_swap (a := [c,d,e,f,g]) (b := [a,b])
      (maximumAt7 c d e f g a b h3 h4 h5 h6 h0 h1)
  · exact circle_swap (a := [d,e,f,g]) (b := [a,b,c])
      (maximumAt7 d e f g a b c h4 h5 h6 h0 h1 h2)
  · exact circle_swap (a := [e,f,g]) (b := [a,b,c,d])
      (maximumAt7 e f g a b c d h5 h6 h0 h1 h2 h3)
  · exact circle_swap (a := [f,g]) (b := [a,b,c,d,e])
      (maximumAt7 f g a b c d e h6 h0 h1 h2 h3 h4)
  · exact circle_swap (a := [g]) (b := [a,b,c,d,e,f])
      (maximumAt7 g a b c d e f h0 h1 h2 h3 h4 h5)

lemma length7 (s : List ℕ) (hs : s.length = 7) : Circle s := by
  rcases s with _|⟨a,s⟩
  · simp at hs
  rcases s with _|⟨b,s⟩
  · simp at hs
  rcases s with _|⟨c,s⟩
  · simp at hs
  rcases s with _|⟨d,s⟩
  · simp at hs
  rcases s with _|⟨e,s⟩
  · simp at hs
  rcases s with _|⟨f,s⟩
  · simp at hs
  rcases s with _|⟨g,s⟩
  · simp at hs
  simp at hs
  subst s
  exact all7 a b c d e f g

set_option maxHeartbeats 1700000 in
lemma directed9 (a b c d e f g h i : ℕ)
    (_h1 : b+c ≤ a+b)
    (_h2 : c+d ≤ a+b)
    (_h3 : d+e ≤ a+b)
    (_h4 : e+f ≤ a+b)
    (_h5 : f+g ≤ a+b)
    (h6 : g+h ≤ a+b)
    (h7 : h+i ≤ a+b)
    (h8 : i+a ≤ a+b)
    (h0 : b ≤ a)
    : Circle [a,b,c,d,e,f,g,h,i] := by
  have p0 : g ≤ e+f+h+i → e ≤ d+f+g → Circle [a,b,c,d,e,f,g,h,i] := by
    intro q0 q1
    refine ⟨[a,b,c],[d,e,f,g,h,i],rfl,?_⟩
    apply layout1111 d e f g h i a b c <;> omega
  have p1 : e+f ≤ d → e+f+g+h+i ≤ a+b+d → Circle [a,b,c,d,e,f,g,h,i] := by
    intro q0 q1
    refine ⟨[a,b,c],[d,e,f,g,h,i],rfl,?_⟩
    apply layout31 d e f g h i a b c <;> omega
  have p2 : f ≤ d+e+g → d ≤ b+c+e+f → Circle [a,b,c,d,e,f,g,h,i] := by
    intro q0 q1
    refine ⟨[a,b,c,d,e,f,g],[h,i],rfl,?_⟩
    apply layout1111 h i a b c d e f g <;> omega
  grind

set_option maxHeartbeats 1700000 in
lemma maximumAt9 (a b c d e f g h i : ℕ)
    (h1 : b+c ≤ a+b)
    (h2 : c+d ≤ a+b)
    (h3 : d+e ≤ a+b)
    (h4 : e+f ≤ a+b)
    (h5 : f+g ≤ a+b)
    (h6 : g+h ≤ a+b)
    (h7 : h+i ≤ a+b)
    (h8 : i+a ≤ a+b)
    : Circle [a,b,c,d,e,f,g,h,i] := by
  by_cases h0 : b ≤ a
  · exact directed9 a b c d e f g h i h1 h2 h3 h4 h5 h6 h7 h8 h0
  · have hm : Circle [b,a,i,h,g,f,e,d,c] := by
      apply directed9 <;> omega
    exact circle_swap (a := [c,d,e,f,g,h,i]) (b := [a,b]) (rev_circle [b,a,i,h,g,f,e,d,c] hm)

set_option maxHeartbeats 2800000 in
lemma all9 (a b c d e f g h i : ℕ) : Circle [a,b,c,d,e,f,g,h,i] := by
  let S : Finset ℕ := {a+b,b+c,c+d,d+e,e+f,f+g,g+h,h+i,i+a}
  obtain ⟨m,hm,hmax⟩ := Finset.exists_max_image S id ⟨a+b,by simp [S]⟩
  have h0 : a+b ≤ m := hmax (a+b) (by simp [S])
  have h1 : b+c ≤ m := hmax (b+c) (by simp [S])
  have h2 : c+d ≤ m := hmax (c+d) (by simp [S])
  have h3 : d+e ≤ m := hmax (d+e) (by simp [S])
  have h4 : e+f ≤ m := hmax (e+f) (by simp [S])
  have h5 : f+g ≤ m := hmax (f+g) (by simp [S])
  have h6 : g+h ≤ m := hmax (g+h) (by simp [S])
  have h7 : h+i ≤ m := hmax (h+i) (by simp [S])
  have h8 : i+a ≤ m := hmax (i+a) (by simp [S])
  simp only [S,Finset.mem_insert,Finset.mem_singleton] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact maximumAt9 a b c d e f g h i h1 h2 h3 h4 h5 h6 h7 h8
  · exact circle_swap (a := [b,c,d,e,f,g,h,i]) (b := [a])
      (maximumAt9 b c d e f g h i a h2 h3 h4 h5 h6 h7 h8 h0)
  · exact circle_swap (a := [c,d,e,f,g,h,i]) (b := [a,b])
      (maximumAt9 c d e f g h i a b h3 h4 h5 h6 h7 h8 h0 h1)
  · exact circle_swap (a := [d,e,f,g,h,i]) (b := [a,b,c])
      (maximumAt9 d e f g h i a b c h4 h5 h6 h7 h8 h0 h1 h2)
  · exact circle_swap (a := [e,f,g,h,i]) (b := [a,b,c,d])
      (maximumAt9 e f g h i a b c d h5 h6 h7 h8 h0 h1 h2 h3)
  · exact circle_swap (a := [f,g,h,i]) (b := [a,b,c,d,e])
      (maximumAt9 f g h i a b c d e h6 h7 h8 h0 h1 h2 h3 h4)
  · exact circle_swap (a := [g,h,i]) (b := [a,b,c,d,e,f])
      (maximumAt9 g h i a b c d e f h7 h8 h0 h1 h2 h3 h4 h5)
  · exact circle_swap (a := [h,i]) (b := [a,b,c,d,e,f,g])
      (maximumAt9 h i a b c d e f g h8 h0 h1 h2 h3 h4 h5 h6)
  · exact circle_swap (a := [i]) (b := [a,b,c,d,e,f,g,h])
      (maximumAt9 i a b c d e f g h h0 h1 h2 h3 h4 h5 h6 h7)

lemma length9 (s : List ℕ) (hs : s.length = 9) : Circle s := by
  rcases s with _|⟨a,s⟩
  · simp at hs
  rcases s with _|⟨b,s⟩
  · simp at hs
  rcases s with _|⟨c,s⟩
  · simp at hs
  rcases s with _|⟨d,s⟩
  · simp at hs
  rcases s with _|⟨e,s⟩
  · simp at hs
  rcases s with _|⟨f,s⟩
  · simp at hs
  rcases s with _|⟨g,s⟩
  · simp at hs
  rcases s with _|⟨h,s⟩
  · simp at hs
  rcases s with _|⟨i,s⟩
  · simp at hs
  simp at hs
  subst s
  exact all9 a b c d e f g h i

set_option maxHeartbeats 1700000 in
lemma directed11 (a b c d e f g h i j k : ℕ)
    (h1 : b+c ≤ a+b)
    (h2 : c+d ≤ a+b)
    (h3 : d+e ≤ a+b)
    (h4 : e+f ≤ a+b)
    (h5 : f+g ≤ a+b)
    (h6 : g+h ≤ a+b)
    (h7 : h+i ≤ a+b)
    (h8 : i+j ≤ a+b)
    (h9 : j+k ≤ a+b)
    (h10 : k+a ≤ a+b)
    (h0 : b ≤ a)
    : Circle [a,b,c,d,e,f,g,h,i,j,k] := by
  apply cover11 a b c d e f g h i j k _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h0
  · intro q0 q1 q2 q3 q4 q5 q6 q7
    refine ⟨[a,b,c,d],[e,f,g,h,i,j,k],rfl,?_⟩
    apply layout1211 e f g h i j k a b c d <;> omega
  · intro q0 q1 q2 q3 q4
    refine ⟨[a,b,c,d,e,f,g,h],[i,j,k],rfl,?_⟩
    apply layout23 i j k a b c d e f g h <;> omega
  · intro q0 q1 q2 q3
    refine ⟨[a,b,c,d,e,f,g,h,i],[j,k],rfl,?_⟩
    apply layout11111 j k a b c d e f g h i <;> omega
  · intro q0 q1 q2 q3
    refine ⟨[],[a,b,c,d,e,f,g,h,i,j,k],rfl,?_⟩
    apply layout131 a b c d e f g h i j k <;> omega
  · intro q0 q1 q2 q3
    refine ⟨[],[a,b,c,d,e,f,g,h,i,j,k],rfl,?_⟩
    apply layout41 a b c d e f g h i j k <;> omega
  · intro q0 q1 q2
    refine ⟨[a,b,c],[d,e,f,g,h,i,j,k],rfl,?_⟩
    apply layout131 d e f g h i j k a b c <;> omega
  · intro q0 q1 q2 q3 q4 q5 q6
    refine ⟨[a,b,c,d,e,f,g],[h,i,j,k],rfl,?_⟩
    apply layout1211 h i j k a b c d e f g <;> omega
  · intro q0 q1 q2 q3
    refine ⟨[a,b,c,d,e,f,g,h,i],[j,k],rfl,?_⟩
    apply layout131 j k a b c d e f g h i <;> omega
  · intro q0 q1 q2 q3
    refine ⟨[a,b,c],[d,e,f,g,h,i,j,k],rfl,?_⟩
    apply layout11111 d e f g h i j k a b c <;> omega
  · intro q0 q1 q2
    refine ⟨[a,b,c],[d,e,f,g,h,i,j,k],rfl,?_⟩
    apply layout41 d e f g h i j k a b c <;> omega
  · intro q0 q1 q2 q3
    refine ⟨[a,b,c,d,e,f],[g,h,i,j,k],rfl,?_⟩
    apply layout131 g h i j k a b c d e f <;> omega
  · intro q0 q1 q2
    refine ⟨[a,b,c,d,e],[f,g,h,i,j,k],rfl,?_⟩
    apply layout11111 f g h i j k a b c d e <;> omega
  · intro q0 q1 q2 q3 q4 q5 q6
    refine ⟨[a,b,c,d,e,f,g,h],[i,j,k],rfl,?_⟩
    apply layout1121 i j k a b c d e f g h <;> omega

set_option maxHeartbeats 1700000 in
lemma maximumAt11 (a b c d e f g h i j k : ℕ)
    (h1 : b+c ≤ a+b)
    (h2 : c+d ≤ a+b)
    (h3 : d+e ≤ a+b)
    (h4 : e+f ≤ a+b)
    (h5 : f+g ≤ a+b)
    (h6 : g+h ≤ a+b)
    (h7 : h+i ≤ a+b)
    (h8 : i+j ≤ a+b)
    (h9 : j+k ≤ a+b)
    (h10 : k+a ≤ a+b)
    : Circle [a,b,c,d,e,f,g,h,i,j,k] := by
  by_cases h0 : b ≤ a
  · exact directed11 a b c d e f g h i j k h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h0
  · have hm : Circle [b,a,k,j,i,h,g,f,e,d,c] := by
      apply directed11 <;> omega
    exact circle_swap (a := [c,d,e,f,g,h,i,j,k]) (b := [a,b]) (rev_circle [b,a,k,j,i,h,g,f,e,d,c] hm)

set_option maxHeartbeats 2800000 in
lemma all11 (a b c d e f g h i j k : ℕ) : Circle [a,b,c,d,e,f,g,h,i,j,k] := by
  let S : Finset ℕ := {a+b,b+c,c+d,d+e,e+f,f+g,g+h,h+i,i+j,j+k,k+a}
  obtain ⟨m,hm,hmax⟩ := Finset.exists_max_image S id ⟨a+b,by simp [S]⟩
  have h0 : a+b ≤ m := hmax (a+b) (by simp [S])
  have h1 : b+c ≤ m := hmax (b+c) (by simp [S])
  have h2 : c+d ≤ m := hmax (c+d) (by simp [S])
  have h3 : d+e ≤ m := hmax (d+e) (by simp [S])
  have h4 : e+f ≤ m := hmax (e+f) (by simp [S])
  have h5 : f+g ≤ m := hmax (f+g) (by simp [S])
  have h6 : g+h ≤ m := hmax (g+h) (by simp [S])
  have h7 : h+i ≤ m := hmax (h+i) (by simp [S])
  have h8 : i+j ≤ m := hmax (i+j) (by simp [S])
  have h9 : j+k ≤ m := hmax (j+k) (by simp [S])
  have h10 : k+a ≤ m := hmax (k+a) (by simp [S])
  simp only [S,Finset.mem_insert,Finset.mem_singleton] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact maximumAt11 a b c d e f g h i j k h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  · exact circle_swap (a := [b,c,d,e,f,g,h,i,j,k]) (b := [a])
      (maximumAt11 b c d e f g h i j k a h2 h3 h4 h5 h6 h7 h8 h9 h10 h0)
  · exact circle_swap (a := [c,d,e,f,g,h,i,j,k]) (b := [a,b])
      (maximumAt11 c d e f g h i j k a b h3 h4 h5 h6 h7 h8 h9 h10 h0 h1)
  · exact circle_swap (a := [d,e,f,g,h,i,j,k]) (b := [a,b,c])
      (maximumAt11 d e f g h i j k a b c h4 h5 h6 h7 h8 h9 h10 h0 h1 h2)
  · exact circle_swap (a := [e,f,g,h,i,j,k]) (b := [a,b,c,d])
      (maximumAt11 e f g h i j k a b c d h5 h6 h7 h8 h9 h10 h0 h1 h2 h3)
  · exact circle_swap (a := [f,g,h,i,j,k]) (b := [a,b,c,d,e])
      (maximumAt11 f g h i j k a b c d e h6 h7 h8 h9 h10 h0 h1 h2 h3 h4)
  · exact circle_swap (a := [g,h,i,j,k]) (b := [a,b,c,d,e,f])
      (maximumAt11 g h i j k a b c d e f h7 h8 h9 h10 h0 h1 h2 h3 h4 h5)
  · exact circle_swap (a := [h,i,j,k]) (b := [a,b,c,d,e,f,g])
      (maximumAt11 h i j k a b c d e f g h8 h9 h10 h0 h1 h2 h3 h4 h5 h6)
  · exact circle_swap (a := [i,j,k]) (b := [a,b,c,d,e,f,g,h])
      (maximumAt11 i j k a b c d e f g h h9 h10 h0 h1 h2 h3 h4 h5 h6 h7)
  · exact circle_swap (a := [j,k]) (b := [a,b,c,d,e,f,g,h,i])
      (maximumAt11 j k a b c d e f g h i h10 h0 h1 h2 h3 h4 h5 h6 h7 h8)
  · exact circle_swap (a := [k]) (b := [a,b,c,d,e,f,g,h,i,j])
      (maximumAt11 k a b c d e f g h i j h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)

lemma length11 (s : List ℕ) (hs : s.length = 11) : Circle s := by
  rcases s with _|⟨a,s⟩
  · simp at hs
  rcases s with _|⟨b,s⟩
  · simp at hs
  rcases s with _|⟨c,s⟩
  · simp at hs
  rcases s with _|⟨d,s⟩
  · simp at hs
  rcases s with _|⟨e,s⟩
  · simp at hs
  rcases s with _|⟨f,s⟩
  · simp at hs
  rcases s with _|⟨g,s⟩
  · simp at hs
  rcases s with _|⟨h,s⟩
  · simp at hs
  rcases s with _|⟨i,s⟩
  · simp at hs
  rcases s with _|⟨j,s⟩
  · simp at hs
  rcases s with _|⟨k,s⟩
  · simp at hs
  simp at hs
  subst s
  exact all11 a b c d e f g h i j k

end HalfZero

namespace HalfZero
open OMA.S_shuffle_square_two_cuts

lemma length1 (s : List ℕ) (hs : s.length = 1) : Circle s := by
  rcases s with _|⟨a,s⟩
  · simp at hs
  simp at hs
  subst s
  refine ⟨[],[a],rfl,?_⟩
  simpa [line,afterMarks] using all_zero a

/-- At most twelve ones suffice, with any number of zeros. The permutation
can always be chosen to interchange the first two blocks. -/
theorem h1_twelve (w : Word) (he : Even (w.count 1)) (h : w.count 1 ≤ 12) :
    Blocks Feasible w := by
  obtain ⟨r,hr⟩ := he
  have hc : w.count 1 = 0 ∨ w.count 1 = 2 ∨ w.count 1 = 4 ∨ w.count 1 = 6 ∨
      w.count 1 = 8 ∨ w.count 1 = 10 ∨ w.count 1 = 12 := by omega
  rcases hc with hw|hw|hw|hw|hw|hw|hw
  · obtain ⟨g,t,hg,hl⟩ := to_marks w
    rw [hw] at hl
    have hg0 : g = [] := List.length_eq_zero_iff.mp hl
    rw [hg,hg0]
    exact prefix_cut (a:=[]) (b:=[]) (c:=z t) rfl (all_zero t)
  · exact by_gaps hw (by decide) length1
  · exact by_gaps hw (by decide) length3
  · exact by_gaps hw (by decide) length5
  · exact by_gaps hw (by decide) length7
  · exact by_gaps hw (by decide) length9
  · exact by_gaps hw (by decide) length11

end HalfZero

namespace HalfZero
open OMA.R_shuffle_square_two_cuts_R2 OMA.S_shuffle_square_two_cuts Finset

/-- Location on the line of zeros, before the next symbol. -/
def position (w : Word) (i : ℕ) := (w.take i).count 0

def along (w : Word) (s : ℕ → Bool) (i : ℕ) :=
  (select s (expand (w.take i))).count 0

def Coordinates (w : Word) (X Y : ℕ → ℕ) : Prop :=
  Monotone X ∧ Monotone Y ∧ ∀ i, X i + Y i = 2*position w i

lemma position_step {w : Word} {i : ℕ} (h : i < w.length) :
    position w (i+1) = position w i + if w[i] = 0 then 1 else 0 := by
  rw [position,position,List.take_succ_eq_append_getElem h,List.count_append]
  by_cases e : w[i] = 0 <;> simp [e]

lemma along_step {w : Word} {i : ℕ} (s : ℕ → Bool) (h : i < w.length) :
    along w s (i+1) = along w s i + if w[i] = 0 then
    ((if s (off w i) then 1 else 0) + (if s (off w i+1) then 1 else 0)) else 0 := by
  rw [along,along,block h]
  by_cases he : w[i] = 0
  · rw [if_pos he,if_pos he,split_zero,select_extend,select_extend]
    simp only [List.length_append,List.length_singleton,off]
    split <;> split <;> simp_all
  · rw [if_neg he,if_neg he,select_extend]
    split <;> simp

lemma along_mono (w : Word) (s : ℕ → Bool) : Monotone (along w s) := by
  apply monotone_nat_of_le_succ
  intro i
  by_cases h : i < w.length
  · rw [along_step s h]
    exact Nat.le_add_right _ _
  · unfold along
    rw [List.take_of_length_le (by omega : w.length ≤ i),
      List.take_of_length_le (by omega : w.length ≤ i+1)]

lemma coordinates (w : Word) (s : ℕ → Bool) :
    Coordinates w (along w s) (along w (blue s)) := by
  refine ⟨along_mono w _,along_mono w _,?_⟩
  intro i
  induction i with
  | zero => rfl
  | succ i ih =>
    by_cases h : i < w.length
    · rw [along_step s h,along_step (blue s) h,position_step h]
      by_cases he : w[i] = 0
      · cases e : s (off w i) <;> cases f : s (off w i+1) <;>
          simp only [he,if_true,blue,e,f,Bool.not_false,Bool.not_true,
            Bool.false_eq_true,if_false] <;> omega
      · rw [if_neg he,if_neg he,if_neg he]
        simpa
    · unfold along position at ih ⊢
      rw [List.take_of_length_le (by omega : w.length ≤ i+1)]
      rw [List.take_of_length_le (by omega : w.length ≤ i)] at ih
      exact ih

lemma read_coordinates {w : Word} {X Y : ℕ → ℕ} (h : Coordinates w X Y) (f : ℕ → Bool) :
    ∃ s, (∀ i ∈ places w 1, s (off w i) = f i) ∧
      (∀ i ≤ w.length, along w s i = X i ∧ along w (blue s) i = Y i) := by
  let a := fun i => if w[i]? = some 0 then decide (X i < X (i+1)) else f i
  let b := fun i => decide (Y i = Y (i+1))
  obtain ⟨s,hs,ht⟩ := prescribe w a b
  refine ⟨s,?_,?_⟩
  · intro i hi
    obtain ⟨hi,h1⟩ := mem_filter.mp hi
    rw [hs i (mem_range.mp hi)]
    simp [a,h1]
  · intro i hi
    have hc := (coordinates w s).2.2 i
    have hp := h.2.2 i
    suffices hx : along w s i = X i by omega
    clear hc hp
    induction i with
    | zero =>
      have hz := h.2.2 0
      have h₀ : position w 0 = 0 := rfl
      have : X 0 = 0 := by omega
      rw [this]
      rfl
    | succ i ih =>
      have hl : i < w.length := hi
      have hm : X i ≤ X (i+1) := h.1 (Nat.le_succ i)
      have hn : Y i ≤ Y (i+1) := h.2.1 (Nat.le_succ i)
      have e := h.2.2 (i+1)
      have e' := h.2.2 i
      rw [position_step hl] at e
      rw [along_step s hl,ih hl.le]
      by_cases hz : w[i] = 0
      · have ht' : i ∈ places w 0 := by simp [places,hl,hz]
        rw [if_pos hz] at e
        rw [if_pos hz,hs i hl,ht i ht']
        simp only [a,b,(mem_filter.mp ht').2,if_true,decide_eq_true_eq]
        split <;> split <;> omega
      · rw [if_neg hz] at e ⊢
        omega

end HalfZero

namespace HalfZero
open OMA.R_shuffle_square_two_cuts_R2 OMA.S_shuffle_square_two_cuts Finset

def complement (a : Bit) : Bit := if a = 1 then 0 else 1

lemma complement_count (w : Word) : (w.map complement).count 1 = w.count 0 := by
  induction w with
  | nil => rfl
  | cons a w ih => fin_cases a <;> simp [complement] at ih ⊢ <;> exact ih

lemma invert (w : Word) : (w.map complement).map complement = w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have e : complement (complement a) = a := by fin_cases a <;> rfl
    simp only [List.map_cons,e,ih]

section
variable (H : Word → Price → ℤ)
    (hn : ∀ p, H [] p = 0)
    (hs : ∀ x a p, H (x ++ [a]) p =
      H x p + if a = 0 then p (x.count 1) else 0)

include hs in
lemma charge_pair (x : Word) (s : ℕ → Bool) (p : Price) :
    H ((select s (x ++ [0,0])).map complement) p =
    H ((select s x).map complement) p := by
  rw [split_zero,select_extend,select_extend]
  have e : complement 0 = 1 := rfl
  split <;> split <;> simp only [List.map_append,List.map_cons,List.map_nil,e,hs,
    one_ne_zero,if_false] <;> simp

include hs in
lemma charge_mark (x : Word) (s : ℕ → Bool) (p : Price) :
    H ((select s (x ++ [1])).map complement) p =
    H ((select s x).map complement) p +
      if s x.length then p ((select s x).count 0) else 0 := by
  rw [select_extend]
  have e : complement 1 = 0 := rfl
  split <;> simp [List.map_append,hs,e,complement_count]

include hs in
lemma tracking (w : Word) (s : ℕ → Bool) (p : Price) :
    H ((select s (expand w)).map complement) p -
      H ((select (blue s) (expand w)).map complement) p =
    ∑ i ∈ places w 1, cost p (along w s i) (along w (blue s) i) (s (off w i)) := by
  have aux (n) (h : n ≤ w.length) :
      H ((select s (expand (w.take n))).map complement) p -
        H ((select (blue s) (expand (w.take n))).map complement) p =
      ∑ i ∈ (places w 1).filter (· < n),
        cost p (along w s i) (along w (blue s) i) (s (off w i)) := by
    induction n with
    | zero => simp [select,expand]
    | succ n ih =>
      have hl : n < w.length := h
      specialize ih hl.le
      have e : n ∈ places w 1 ↔ w[n] ≠ 0 := by
        have he : w[n] = 0 ∨ w[n] = 1 := by generalize w[n] = a; fin_cases a <;> simp
        simp [places,hl]
        rcases he with he|he <;> simp [he]
      have ht : n ∉ (places w 1).filter (· < n) := by simp
      rw [block hl,lt_step]
      by_cases hz : w[n] = 0
      · rw [if_pos hz,if_neg (mt e.mp (not_not.mpr hz)),charge_pair H hs,charge_pair H hs,ih]
      · rw [if_neg hz,if_pos (e.mpr hz),sum_insert ht,charge_mark H hs,charge_mark H hs]
        rw [← ih]
        unfold along cost blue off
        cases e : s (expand (w.take n)).length <;> simp <;> ring
  have e : (places w 1).filter (· < w.length) = places w 1 :=
    filter_true_of_mem (fun _ hi => mem_range.mp (mem_filter.mp hi).1)
  simpa only [e,List.take_length] using aux w.length le_rfl

end

def Exchange (O : Finset ℕ) (X Y : ℕ → ℕ) :=
  ∃ f : ℕ → Bool, ∀ p : Price, ∑ i ∈ O, cost p (X i) (Y i) (f i) = 0

def Tracks (w : Word) :=
  ∃ X Y, Coordinates w X Y ∧ X w.length = Y w.length ∧ Exchange (places w 1) X Y

theorem tracks_iff (w : Word) : Feasible w ↔ Tracks w := by
  obtain ⟨H,hn,hs⟩ := weights_exist
  rw [feasible_iff,square_select]
  constructor
  · rintro ⟨s,e⟩
    change select s (expand w) = select (blue s) (expand w) at e
    refine ⟨_,_,coordinates w s,?_,fun i => s (off w i),?_⟩
    · simp only [along,List.take_length,e]
    · intro p
      rw [← tracking H hs w s p,e,sub_self]
  · rintro ⟨X,Y,h,he,f,hf⟩
    obtain ⟨s,hsf,hx⟩ := read_coordinates h f
    refine ⟨s,?_⟩
    have hc : (select s (expand w)).count 0 = (select (blue s) (expand w)).count 0 := by
      have h' := (hx w.length le_rfl).1.trans (he.trans (hx w.length le_rfl).2.symm)
      simpa only [along,List.take_length] using h'
    have hm : (select s (expand w)).map complement =
        (select (blue s) (expand w)).map complement := by
      apply equal_of_weights H hn hs _ _ (by rw [complement_count,complement_count,hc])
      intro p
      apply sub_eq_zero.mp
      rw [tracking H hs,← hf p]
      apply sum_congr rfl
      intro i hi
      have hl := (mem_range.mp (mem_filter.mp hi).1).le
      rw [(hx i hl).1,(hx i hl).2,hsf i hi]
    change select s (expand w) = select (blue s) (expand w)
    simpa only [invert] using congrArg (List.map complement) hm

end HalfZero

namespace HalfZero
open Finset

def Partners (O : Finset ℕ) (σ : ℕ → ℕ) : Prop :=
  ∀ i ∈ O, σ i ∈ O ∧ σ (σ i) = i ∧ σ i ≠ i

def JoinAt (O : Finset ℕ) (X Y : ℕ → ℕ) : Prop :=
  ∃ σ, Partners O σ ∧ ∀ i ∈ O, i < σ i → X i = Y (σ i)

variable {O : Finset ℕ} {X Y : ℕ → ℕ}

lemma partner_sum {σ : ℕ → ℕ} (h : Partners O σ) (F : ℕ → ℤ)
    (hf : ∀ i ∈ O, F i = -F (σ i)) : ∑ i ∈ O, F i = 0 := by
  have he : ∑ i ∈ O, F i = ∑ i ∈ O, -F i := by
    refine sum_bij' (fun i _ => σ i) (fun i _ => σ i) ?_ ?_ ?_ ?_ hf
    · exact fun i hi => (h i hi).1
    · exact fun i hi => (h i hi).1
    · exact fun i hi => (h i hi).2.1
    · exact fun i hi => (h i hi).2.1
  rw [sum_neg_distrib] at he
  omega

lemma join_exchange (h : JoinAt O X Y) : Exchange O X Y := by
  obtain ⟨σ,hs,he⟩ := h
  refine ⟨fun i => decide (i < σ i),?_⟩
  intro p
  apply partner_sum hs
  intro i hi
  obtain ⟨ht,hu,hv⟩ := hs i hi
  dsimp only [cost]
  rw [hu]
  rcases lt_or_gt_of_ne hv with hlt|hlt
  · have g := he _ ht (by omega)
    rw [hu] at g
    simp [hlt,not_lt.mpr hlt.le,g]
  · simp [hlt,not_lt.mpr hlt.le,he i hi hlt]

lemma pop_exchange (ho : O.Nonempty) (h : Exchange O X Y) :
    ∃ i j, i ∈ O ∧ j ∈ O ∧ i ≠ j ∧ X i = Y j ∧ Exchange ((O.erase i).erase j) X Y := by
  obtain ⟨f,hf⟩ := h
  have hr : ∃ i ∈ O, f i = true := by
    by_contra! h
    have hu := hf (fun _ => 1)
    have ht : (∑ i ∈ O, cost (fun _ => 1) (X i) (Y i) (f i)) =
        ∑ _i ∈ O, (-1 : ℤ) := by
      exact sum_congr rfl fun i hi => by simp [cost,h i hi]
    rw [ht,sum_const,nsmul_eq_mul] at hu
    have := card_pos.mpr ho
    omega
  obtain ⟨i,hi,hr⟩ := hr
  have hb : ∃ j ∈ O, f j = false ∧ X i = Y j := by
    by_contra! h
    let p : Price := fun u => if X i = u then 1 else 0
    have hk : 0 ≤ ∑ j ∈ O.erase i, cost p (X j) (Y j) (f j) := by
      refine sum_nonneg ?_
      intro j hj
      have hh := h j (mem_erase.mp hj).2
      cases e : f j
      · simp [cost,p,hh e]
      · simp only [cost,p,if_true]
        split <;> decide
    have hu := hf p
    rw [← add_sum_erase _ _ hi] at hu
    have hi' : cost p (X i) (Y i) (f i) = 1 := by simp [cost,hr,p]
    omega
  obtain ⟨j,hj,hb,he⟩ := hb
  have hn : i ≠ j := by rintro rfl; simp [hr] at hb
  refine ⟨i,j,hi,hj,hn,he,f,?_⟩
  intro p
  have hu := hf p
  have hj' : j ∈ O.erase i := mem_erase.mpr ⟨hn.symm,hj⟩
  rw [← add_sum_erase _ _ hi,← add_sum_erase _ _ hj'] at hu
  simp only [cost,hr,hb,he,Bool.false_eq_true,if_false,if_true] at hu ⊢
  omega

lemma ordered_touch (hx : Monotone X) (hy : Monotone Y) {i j : ℕ}
    (h : X i = Y j) : max (X (min i j)) (Y (min i j)) = min (X (max i j)) (Y (max i j)) := by
  rcases le_total i j with hi|hi
  · rw [min_eq_left hi,max_eq_right hi]
    have := hx hi
    have := hy hi
    omega
  · rw [min_eq_right hi,max_eq_left hi]
    have := hx hi
    have := hy hi
    omega

lemma exchange_join (hx : Monotone X) (hy : Monotone Y) (h : Exchange O X Y) :
    JoinAt O (fun i => max (X i) (Y i)) (fun i => min (X i) (Y i)) := by
  induction O using Finset.strongInductionOn with
  | _ O ih =>
    rcases O.eq_empty_or_nonempty with h₀|ho
    · subst O
      exact ⟨id,by simp [Partners],by simp⟩
    obtain ⟨i,j,hi,hj,hij,he,ht⟩ := pop_exchange ho h
    have hs : (O.erase i).erase j ⊂ O :=
      Finset.ssubset_of_subset_of_ssubset (erase_subset _ _) (erase_ssubset hi)
    obtain ⟨σ,hσ,hp⟩ := ih _ hs ht
    let τ := fun a => if a = i then j else if a = j then i else σ a
    have ti : τ i = j := by simp [τ]
    have tj : τ j = i := by simp [τ,hij.symm]
    refine ⟨τ,?_,?_⟩
    · intro a ha
      by_cases ai : a = i
      · subst a
        rw [ti,tj]
        exact ⟨hj,rfl,hij.symm⟩
      by_cases aj : a = j
      · subst a
        rw [tj,ti]
        exact ⟨hi,rfl,hij⟩
      have hm : a ∈ (O.erase i).erase j := by simp [ha,ai,aj]
      obtain ⟨hh,hg,hn⟩ := hσ a hm
      simp only [mem_erase] at hh
      simp only [τ,if_neg ai,if_neg aj,if_neg hh.1,if_neg hh.2.1]
      exact ⟨hh.2.2,hg,hn⟩
    · intro a ha
      have hc := ordered_touch hx hy he
      by_cases ai : a = i
      · subst a
        rw [ti]
        intro hlt
        simpa only [min_eq_left hlt.le,max_eq_right hlt.le] using hc
      by_cases aj : a = j
      · subst a
        rw [tj]
        intro hlt
        simpa only [min_eq_right hlt.le,max_eq_left hlt.le] using hc
      simp only [τ,if_neg ai,if_neg aj]
      exact hp a (by simp [ha,ai,aj])

end HalfZero

namespace HalfZero

/-- Monotone rounding fixing integers and respecting reflection in
every integer point. Halfway cases between even neighbors go to the
odd integer, as does every point strictly between the neighbors. -/
noncomputable def snap (u : ℝ) : ℕ := ⌊u/2⌋₊ + ⌈u/2⌉₊

lemma snap_mono : Monotone snap := by
  intro u v huv
  have he : u/2 ≤ v/2 := by linarith
  exact Nat.add_le_add (Nat.floor_mono he) (Nat.ceil_mono he)

lemma floor_ceil_sum {x y : ℝ} {n : ℕ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (he : x+y = (n:ℝ)) : ⌊x⌋₊ + ⌈y⌉₊ = n := by
  have lo : (n : ℝ) < (⌊x⌋₊ : ℝ) + (⌈y⌉₊ : ℝ) + 1 := by
    linarith [Nat.lt_floor_add_one x,Nat.le_ceil y]
  have hi : (⌊x⌋₊ : ℝ) + (⌈y⌉₊ : ℝ) < (n : ℝ)+1 := by
    linarith [Nat.floor_le hx,Nat.ceil_lt_add_one hy]
  have h₁ : n < ⌊x⌋₊ + ⌈y⌉₊ + 1 := by exact_mod_cast lo
  have h₂ : ⌊x⌋₊ + ⌈y⌉₊ < n+1 := by exact_mod_cast hi
  omega

lemma snap_sum {x y : ℝ} {n : ℕ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (he : x+y = 2*(n:ℝ)) : snap x + snap y = 2*n := by
  have hx' : 0 ≤ x/2 := by linarith
  have hy' : 0 ≤ y/2 := by linarith
  have h₁ := floor_ceil_sum (n:=n) hx' hy' (by linarith)
  have h₂ := floor_ceil_sum (n:=n) hy' hx' (by linarith)
  unfold snap
  omega

end HalfZero

namespace HalfZero
open OMA.R_shuffle_square_two_cuts_R2

def location (w : Word) (i : ℕ) : ℝ := (position w i : ℝ)

def Radii (w : Word) (h : ℕ → ℝ) : Prop :=
  h 0 = 0 ∧ h w.length = 0 ∧ (∀ i, 0 ≤ h i) ∧
  ∀ i j, i ≤ j → |h i - h j| ≤ location w j - location w i

/-- Each marked position i is centered at the number of zeros before i.
The intervals have ordered endpoints. Partners touch at one endpoint. -/
def Touching (w : Word) : Prop :=
  ∃ (h : ℕ → ℝ) (σ : ℕ → ℕ), Radii w h ∧ Partners (places w 1) σ ∧
    ∀ i ∈ places w 1, i < σ i → h i + h (σ i) = location w (σ i) - location w i

lemma touching_tracks {w : Word} (h : Touching w) : Tracks w := by
  obtain ⟨f,σ,⟨h₀,he,hf,hl⟩,hp,hc⟩ := h
  let R := fun i => location w i + f i
  let L := fun i => location w i - f i
  have hm : Monotone R := by
    intro i j hij
    dsimp [R]
    linarith [(abs_le.mp (hl i j hij)).2]
  have hn : Monotone L := by
    intro i j hij
    dsimp [L]
    linarith [(abs_le.mp (hl i j hij)).1]
  have hz : location w 0 = 0 := by simp [location,position]
  have a (i) : 0 ≤ R i := by
    have hu := hm (Nat.zero_le i)
    simpa only [R,hz,h₀,zero_add] using hu
  have b (i) : 0 ≤ L i := by
    have hu := hn (Nat.zero_le i)
    simpa only [L,hz,h₀,sub_zero] using hu
  refine ⟨snap ∘ R,snap ∘ L,⟨snap_mono.comp hm,snap_mono.comp hn,?_⟩,?_,?_⟩
  · intro i
    exact snap_sum (a i) (b i) (by unfold R L location; ring)
  · simp [R,L,he]
  · apply join_exchange
    refine ⟨σ,hp,?_⟩
    intro i hi hlt
    change snap (R i) = snap (L (σ i))
    apply congrArg snap
    unfold R L
    linarith [hc i hi hlt]

lemma tracks_touching {w : Word} (h : Tracks w) : Touching w := by
  obtain ⟨X,Y,⟨hx,hy,hs⟩,he,hc⟩ := h
  let A := fun i => max (X i) (Y i)
  let B := fun i => min (X i) (Y i)
  have ha : Monotone A := fun i j h => max_le_max (hx h) (hy h)
  have hb : Monotone B := fun i j h => min_le_min (hx h) (hy h)
  have ht (i) : A i + B i = 2*position w i := by
    have hh := hs i
    unfold A B
    omega
  let f := fun i => (A i : ℝ) - location w i
  have hA (i) : (A i : ℝ) = location w i + f i := by unfold f; ring
  have hB (i) : (B i : ℝ) = location w i - f i := by
    have t : (A i : ℝ) + (B i : ℝ) = 2 * location w i := by
      unfold location
      exact_mod_cast ht i
    linarith [hA i]
  obtain ⟨σ,hσ,hp⟩ := exchange_join hx hy hc
  refine ⟨f,σ,⟨?_,?_,?_,?_⟩,hσ,?_⟩
  · have hh := ht 0
    have hh' : position w 0 = 0 := rfl
    have : A 0 = 0 := by omega
    simp [f,this,location,hh']
  · have : A w.length = B w.length := by simp [A,B,he]
    have t : (A w.length : ℝ) = (B w.length : ℝ) := by exact_mod_cast this
    linarith [hA w.length,hB w.length]
  · intro i
    have hi : B i ≤ A i := by unfold A B; omega
    have t : (B i : ℝ) ≤ (A i : ℝ) := by exact_mod_cast hi
    linarith [hA i,hB i]
  · intro i j hij
    have m : (A i : ℝ) ≤ (A j : ℝ) := by exact_mod_cast ha hij
    have n : (B i : ℝ) ≤ (B j : ℝ) := by exact_mod_cast hb hij
    rw [hA,hA] at m
    rw [hB,hB] at n
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · intro i hi hlt
    have hh : A i = B (σ i) := hp i hi hlt
    have t : (A i : ℝ) = (B (σ i) : ℝ) := by exact_mod_cast hh
    linarith [hA i,hB (σ i)]

theorem touching_iff (w : Word) : Feasible w ↔ Touching w :=
  (tracks_iff w).trans ⟨tracks_touching,touching_tracks⟩

theorem h1_geometry :
    H1 ↔ ∀ w : Word, (∀ d, Even (w.count d)) → Blocks Touching w := by
  have e : Feasible = Touching := funext (fun w => propext (touching_iff w))
  rw [← e]
  rfl

end HalfZero

namespace HalfZero
open OMA.S_shuffle_square_two_cuts

/-! Match equal portions in corresponding gaps of two blocks before using
outer zero runs to supply the unmatched parts. -/

lemma shared_packet {u v t : Word} {l r : ℕ} (a : Mix t (z l) u) (b : Mix t (z r) v)
    (c : ℕ) : Packet (u ++ z c ++ v) l c r := by
  intro s h₁ h₂
  let i := s-l
  let j := c-i
  have e : c = i+j := by unfold j i; omega
  have ha := a.dbl
  have hb := b.dbl
  rw [double_z] at ha hb
  have h := (((ha.app (one_side (z (2*i))).flip).app
    (one_side (z (2*j)))).app hb.flip)
  refine ⟨expand t,?_⟩
  have hl : 2*s = 2*l+2*i := by unfold i; omega
  have hr : 2*(l+c+r-s) = 2*j+2*r := by unfold j i; omega
  rw [expand_append,expand_append,double_z,hl,hr,
    show 2*c = 2*i+2*j from by omega,z_add (2*i),z_add (2*j),z_add (2*l)]
  simpa only [List.append_nil,List.nil_append,List.append_assoc] using h

def excess : List ℕ → List ℕ → ℕ
  | i::s, j::t => (i-j) + excess s t
  | _, _ => 0

def half (g : List ℕ) := afterMarks g ++ [1]

lemma trim_gap (a b : ℕ) : Mix ([1] ++ z (min a b)) (z (a-b)) ([1] ++ z a) := by
  have e : z a = z (min a b) ++ z (a-b) := by
    rw [← z_add,show min a b + (a-b) = a by omega]
  rw [e,← List.append_assoc]
  simpa only [List.append_nil,List.nil_append] using
    (one_side ([1] ++ z (min a b))).app (one_side (z (a-b))).flip

lemma common_half (s t : List ℕ) (hl : s.length = t.length) :
    ∃ x, Mix x (z (excess s t)) (half s) ∧ Mix x (z (excess t s)) (half t) := by
  induction s generalizing t with
  | nil =>
    cases t with
    | nil => exact ⟨[1],one_side _,one_side _⟩
    | cons => simp at hl
  | cons i s ih =>
    cases t with
    | nil => simp at hl
    | cons j t =>
      simp only [List.length_cons,Nat.succ.injEq] at hl
      obtain ⟨x,hx,hy⟩ := ih t hl
      have a := (trim_gap i j).app hx
      have b := (trim_gap j i).app hy
      rw [min_comm j] at b
      refine ⟨[1] ++ z (min i j) ++ x,?_,?_⟩
      · rw [excess,z_add]
        simpa only [half,afterMarks,List.flatMap_cons,List.append_assoc] using a
      · rw [excess,z_add]
        simpa only [half,afterMarks,List.flatMap_cons,List.append_assoc] using b

lemma pair_packet (s t : List ℕ) (hl : s.length = t.length) (c : ℕ) :
    Packet (half s ++ z c ++ half t) (excess s t) c (excess t s) := by
  obtain ⟨x,a,b⟩ := common_half s t hl
  exact shared_packet a b c

lemma Mix.size {x y w : Word} (h : Mix x y w) : w.length = x.length + y.length := by
  induction h with
  | nil => rfl
  | left _ ih => simp only [List.length_cons]; omega
  | right _ ih => simp only [List.length_cons]; omega

lemma matched_aux {x u v : Word} {l r : ℕ} (a : Mix x (z l) u) (b : Mix x (z r) v) :
    IsShuffleSquare (z l ++ u ++ v ++ z r) := by
  have t := (((one_side (z l)).app a).app b.flip).app (one_side (z r)).flip
  have hm : Mix (z l ++ x ++ z r) (z l ++ x ++ z r) (z l ++ u ++ v ++ z r) := by
    simpa only [List.append_nil,List.nil_append] using t
  exact hm.square

lemma paired_rotation {u v x w a b : Word} {l r n : ℕ}
    (hw : w = a ++ z n ++ b) (e : b ++ a = u ++ v)
    (hx : Mix x (z l) u) (hy : Mix x (z r) v) (he : Even w.length)
    (h : l+r ≤ n) : Rot IsShuffleSquare w := by
  obtain ⟨k,hk⟩ := he
  rw [hw] at hk
  have hz : ∀ i, (z i).length = i := fun _ => List.length_replicate
  have hp := congrArg List.length e
  have hu := hx.size
  have hv := hy.size
  simp only [List.length_append,hz] at hk hp hu hv
  let d := k-(l+r+x.length)
  have size : n = r + ((d+d) + l) := by unfold d; omega
  refine ⟨a ++ z r, z ((d+d)+l) ++ b,?_,?_⟩
  · rw [hw,size,z_add r]; simp only [List.append_assoc]
  · have m : Mix (z d) (z d) (z (d+d)) := by
      rw [z_add]
      simpa using (one_side (z d)).app (one_side (z d)).flip
    obtain ⟨q,hq⟩ := square_mix (matched_aux hx hy)
    have hh := (m.app hq).square
    rw [z_add (d+d)]
    simp only [List.append_assoc] at hh ⊢
    rw [show b ++ (a ++ z r) = u ++ (v ++ z r) by
      rw [← List.append_assoc,e,List.append_assoc]]
    exact hh

/-- Domination of the sum of all the other absolute differences between
opposite gaps by one difference gives an ordinary shuffle-square rotation. -/
theorem antipodal {a b w : Word} {n c : ℕ} {s t : List ℕ}
    (hw : w = a ++ z n ++ b) (he : Even w.length)
    (eq : b ++ a = half s ++ z c ++ half t)
    (hs : s.length = t.length)
    (h : c + excess s t + excess t s ≤ n) : Rot IsShuffleSquare w := by
  obtain ⟨x,hx,hy⟩ := common_half s t hs
  have hm : Mix x (z (excess s t + c)) (half s ++ z c) := by
    rw [z_add]
    simpa only [List.append_nil] using hx.app (one_side (z c)).flip
  exact paired_rotation hw eq hm hy he (by omega)

end HalfZero

namespace HalfZero
open OMA.S_shuffle_square_two_cuts

def shared : List ℕ → List ℕ → ℕ
  | i::s, j::t => min i j + shared s t
  | _, _ => 0

def Deletions (u v : Word) (l r k : ℕ) : Prop :=
  k ≤ l ∧ k ≤ r ∧ ∀ t, t ≤ 2*k → ∃ x,
    Mix x (z (2*l-t)) (expand u) ∧ Mix x (z (2*r-t)) (expand v)

lemma trimmed (a t : ℕ) (ht : t ≤ 2*a) :
    Mix ([1] ++ z t) (z (2*a-t)) (expand ([1] ++ z a)) := by
  rw [expand_append,double_z,show expand [1] = [1] from rfl,
    show z (2*a) = z t ++ z (2*a-t) from by rw [← z_add,Nat.add_sub_of_le ht],
    ← List.append_assoc]
  simpa only [List.append_nil,List.nil_append] using
    (one_side ([1] ++ z t)).app (one_side (z (2*a-t))).flip

lemma deletions (s t : List ℕ) (hl : s.length = t.length) :
    Deletions (half s) (half t) s.sum t.sum (shared s t) := by
  induction s generalizing t with
  | nil =>
    cases t with
    | nil =>
      refine ⟨le_rfl,le_rfl,?_⟩
      intro i hi
      have ei : i = 0 := Nat.eq_zero_of_le_zero hi
      subst i
      exact ⟨[1],one_side _,one_side _⟩
    | cons => simp at hl
  | cons i s ih =>
    cases t with
    | nil => simp at hl
    | cons j t =>
      simp only [List.length_cons,Nat.succ.injEq] at hl
      obtain ⟨h₁,h₂,hh⟩ := ih t hl
      simp only [shared,List.sum_cons]
      refine ⟨by omega,by omega,?_⟩
      intro b hb
      let p := min b (2*min i j)
      let q := b-p
      have hp : p ≤ 2*i ∧ p ≤ 2*j := by unfold p; omega
      have hq : q ≤ 2*shared s t := by unfold q p; omega
      obtain ⟨x,hx,hy⟩ := hh q hq
      refine ⟨[1] ++ z p ++ x,?_,?_⟩
      · have e : 2*(i+s.sum)-b = (2*i-p)+(2*s.sum-q) := by unfold q p; omega
        have m : half (i::s) = ([1] ++ z i) ++ half s := by
          simp only [half,afterMarks,List.flatMap_cons,List.append_assoc]
        rw [e,z_add,m,expand_append]
        exact (trimmed i p hp.1).app hx
      · have e : 2*(j+t.sum)-b = (2*j-p)+(2*t.sum-q) := by unfold q p; omega
        have m : half (j::t) = ([1] ++ z j) ++ half t := by
          simp only [half,afterMarks,List.flatMap_cons,List.append_assoc]
        rw [e,z_add,m,expand_append]
        exact (trimmed j p hp.2).app hy

/-- Incoming and outgoing numbers of unmatched pairs in a block.
The two extra inequalities record the difference after matching common gaps. -/
def Allowed (l c r k s q : ℕ) : Prop :=
  s+k ≥ l ∧ s ≤ l+c ∧ q+k ≥ r ∧ q ≤ r+c ∧
  s+q+2*k ≥ l+c+r ∧ s+q ≤ l+c+r ∧ s+r ≤ q+l+c ∧ q+l ≤ s+r+c

lemma realize {u v : Word} {l c r k s q : ℕ} (h : Deletions u v l r k)
    (ha : Allowed l c r k s q) :
    ∃ x, Mix (x ++ z (2*q)) (z (2*s) ++ x) (expand (u ++ z c ++ v)) := by
  obtain ⟨hk,hr,hx⟩ := h
  unfold Allowed at ha
  let t := l+c+r-(s+q)
  let i := 2*s+t-2*l
  let j := 2*c-i
  have ht : t ≤ 2*k := by unfold t; omega
  have he : 2*c = i+j := by unfold j i t; omega
  have h₁ : 2*s = (2*l-t)+i := by unfold i t; omega
  have h₂ : 2*q = j+(2*r-t) := by unfold j i t; omega
  obtain ⟨x,a,b⟩ := hx t ht
  have hm := (((a.app (one_side (z i)).flip).app (one_side (z j))).app b.flip)
  refine ⟨x,?_⟩
  rw [expand_append,expand_append,double_z,he,z_add i,h₁,h₂,z_add j,z_add (2*l-t)]
  simpa only [List.append_nil,List.nil_append,List.append_assoc] using hm

end HalfZero

namespace HalfZero

def lower (l c r k lo hi : ℕ) :=
  max (r-k) (max (l+c+r-(2*k+hi)) (r+lo-(l+c)))

def upper (l c r lo hi : ℕ) :=
  min (r+c) (min (l+c+r-lo) (r+c+hi-l))

set_option maxHeartbeats 600000 in
lemma project {l c r k lo hi q : ℕ}
    (hk : k ≤ l) (hr : k ≤ r) (ho : lo ≤ hi)
    (h₁ : l ≤ hi+k) (h₂ : lo ≤ l+c)
    (ha : lower l c r k lo hi ≤ q) (hb : q ≤ upper l c r lo hi) :
    ∃ s, lo ≤ s ∧ s ≤ hi ∧ Allowed l c r k s q := by
  let s := max (max lo (l-k)) (max (l+c+r-(q+2*k)) (q+l-(r+c)))
  simp only [lower,max_le_iff,Nat.sub_le_iff_le_add] at ha
  simp only [upper,le_min_iff] at hb
  refine ⟨s,?_⟩
  have e₁ : s ≤ hi ∧ s ≤ l+c ∧ s ≤ l+c+r-q ∧ s ≤ q+l+c-r := by
    unfold s
    simp only [max_le_iff,Nat.sub_le_iff_le_add]
    omega
  have e₂ : lo ≤ s ∧ l-k ≤ s ∧ l+c+r-(q+2*k) ≤ s ∧ q+l-(r+c) ≤ s := by
    unfold s
    exact ⟨le_max_of_le_left (le_max_left _ _),le_max_of_le_left (le_max_right _ _),
      le_max_of_le_right (le_max_left _ _),le_max_of_le_right (le_max_right _ _)⟩
  simp only [Nat.sub_le_iff_le_add] at e₂
  unfold Allowed
  omega

lemma limits {l c r k lo hi : ℕ}
    (_hk : k ≤ l) (hr : k ≤ r) (ho : lo ≤ hi)
    (h₁ : l ≤ hi+k) (h₂ : lo ≤ l+c) :
    lower l c r k lo hi ≤ upper l c r lo hi := by
  unfold lower upper
  omega

/-- Each matching internal gap gives two copies that may be shared or left
for the two outer runs. All integers in the indicated interval are realized. -/
lemma rich_step {w u v : Word} {lo hi l r k : ℕ}
    (h : Interval w lo hi) (hv : Deletions u v l r k) (c d : ℕ)
    (h₁ : l ≤ hi+k) (h₂ : lo ≤ l+c) :
    Interval (w ++ (u ++ z c ++ v) ++ z d)
      (lower l c r k lo hi - d) (upper l c r lo hi + d) := by
  have hr := limits hv.1 hv.2.1 h.1 h₁ h₂
  refine ⟨by omega,?_⟩
  intro t ht ht'
  let q := max (lower l c r k lo hi) (t-d)
  have he : lower l c r k lo hi ≤ q ∧ q ≤ upper l c r lo hi ∧
      q ≤ t+d ∧ t ≤ q+d := by unfold q; omega
  obtain ⟨s,hs,hs',ha⟩ := project hv.1 hv.2.1 h.1 h₁ h₂ he.1 he.2.1
  obtain ⟨x,hx⟩ := h.2 _ hs hs'
  obtain ⟨y,hy⟩ := realize hv ha
  have hm : Store (w ++ (u ++ z c ++ v)) q := by
    refine ⟨x ++ z (2*s) ++ y,?_⟩
    rw [expand_append]
    simpa only [List.append_assoc] using hx.app hy
  exact add_gap hm _ _ he.2.2.1 he.2.2.2

end HalfZero

namespace HalfZero
open OMA.S_shuffle_square_two_cuts

lemma split_run {a : Bit} {n : ℕ} {u x y : Word} (h : Mix x y (run a n ++ u)) :
    ∃ i j x' y', n = i+j ∧ x = run a i ++ x' ∧ y = run a j ++ y' ∧ Mix x' y' u := by
  induction n generalizing x y with
  | zero => exact ⟨0,0,x,y,rfl,rfl,rfl,h⟩
  | succ n ih =>
    rw [show run a (n+1) = a::run a n from List.replicate_succ,List.cons_append] at h
    cases h with
    | left h =>
      obtain ⟨i,j,x,y,rfl,rfl,rfl,hm⟩ := ih h
      exact ⟨i+1,j,x,y,by omega,by simp [run,List.replicate_succ],rfl,hm⟩
    | right h =>
      obtain ⟨i,j,x,y,rfl,rfl,rfl,hm⟩ := ih h
      exact ⟨i,j+1,x,y,by omega,rfl,by simp [run,List.replicate_succ],hm⟩

namespace Boundary

abbrev Segs := List (ℕ × ℕ)
abbrev Data := List (ℕ × ℕ × ℕ)

def decode : Segs → Word
  | [] => []
  | (a,n)::g => run 1 a ++ (z n ++ decode g)

def eval (p : Price) : ℕ → Word → ℤ
  | _, [] => 0
  | r, a::u => if a = 1 then eval p (r+1) u else p r + eval p r u

lemma eval_ones (p : Price) (r i : ℕ) (u : Word) :
    eval p r (run 1 i ++ u) = eval p (r+i) u := by
  induction i generalizing r with
  | zero => rfl
  | succ i ih =>
    rw [show run 1 (i+1) = 1::run 1 i from List.replicate_succ,List.cons_append,
      eval,if_pos rfl,ih,show r+1+i = r+(i+1) by omega]

lemma eval_zeros (p : Price) (r i : ℕ) (u : Word) :
    eval p r (run 0 i ++ u) = i*p r + eval p r u := by
  induction i with
  | zero => simp [run]
  | succ i ih =>
    rw [show run 0 (i+1) = 0::run 0 i from List.replicate_succ,List.cons_append,
      eval,if_neg (by decide),ih]
    push_cast
    ring

def score (p : Price) : Data → ℤ
  | [] => 0
  | (n,r,b)::d => n * max (p r) (-p b) + score p d

def reject (ps : List Price) : Segs → Data → ℕ → ℕ → Bool
  | [],d,r,b => decide (r ≠ b) || ps.any fun p => decide (score p d < 0)
  | (a,n)::g,d,r,b => (List.range (a+1)).all fun i =>
      reject ps g ((n,r+i,b+(a-i))::d) (r+i) (b+(a-i))

lemma upper_score (p : Price) (r b i j : ℕ) :
    i * p r - j * p b ≤ (↑(i+j : ℕ) : ℤ) * max (p r) (-p b) := by
  have ha := mul_le_mul_of_nonneg_left (le_max_left (p r) (-p b)) (Int.natCast_nonneg i)
  have hb := mul_le_mul_of_nonneg_left (le_max_right (p r) (-p b)) (Int.natCast_nonneg j)
  rw [Nat.cast_add,add_mul]
  rw [mul_neg] at hb
  omega

lemma reject_sound {ps : List Price} {g : Segs} {d : Data} {r b : ℕ} {x y : Word}
    (h : reject ps g d r b = true) (hm : Mix x y (decode g))
    (he : r+x.count 1 = b+y.count 1) :
    ∃ p : Price, score p d + eval p r x - eval p b y < 0 := by
  induction g generalizing r b d x y with
  | nil =>
    change Mix x y [] at hm
    cases hm
    simp at he
    simp only [reject,he,ne_eq,not_true_eq_false,decide_false,Bool.false_or,
      List.any_eq_true,decide_eq_true_eq] at h
    obtain ⟨p,_,hp⟩ := h
    exact ⟨p,by simpa [eval] using hp⟩
  | cons a g ih =>
    obtain ⟨a,n⟩ := a
    rw [decode] at hm
    obtain ⟨i,j,X,Y,rfl,rfl,rfl,ht⟩ := split_run hm
    obtain ⟨u,v,x,y,rfl,rfl,rfl,hu⟩ := split_run (a:=0) ht
    have hc : r+i+x.count 1 = b+j+y.count 1 := by
      simp [run,List.count_replicate] at he
      omega
    rw [reject,List.all_eq_true] at h
    specialize h i (List.mem_range.mpr (by omega))
    rw [Nat.add_sub_cancel_left] at h
    obtain ⟨p,hp⟩ := ih h hu hc
    rw [score] at hp
    refine ⟨p,?_⟩
    rw [eval_ones,eval_ones,eval_zeros,eval_zeros]
    have hb := upper_score p (r+i) (b+j) u v
    omega

lemma reject_not_square {ps : List Price} {g : Segs}
    (h : reject ps g [] 0 0 = true) : ¬IsShuffleSquare (decode g) := by
  intro hw
  obtain ⟨x,hm⟩ := square_mix hw
  obtain ⟨p,hp⟩ := reject_sound h hm rfl
  rw [score] at hp
  omega

end Boundary
end HalfZero

namespace HalfZero.Boundary

def row (v : List ℤ) : Price := fun i => v[i]?.getD 0

def ps0 : List Price := [
  row [0,-1,-1,1,1,-1,0],
  row [0,1,1,-1,-1,1,-1],
  row [0,-1,1,-1,0,1,-1],
  row [0,0,-1,1,0,-1,-1],
  row [0,-1,-1,0,-1,1,1],
  row [0,-1,1,0,1,-1,-1]]

def block0 : Segs := [(0, 38),(5, 16),(1, 8),(2, 16),(1, 4),(1, 2),(2, 0)]

set_option maxHeartbeats 1500000 in
lemma test0 : reject ps0 block0 [] 0 0 = true := by decide +kernel

lemma bad0 : ¬Feasible (line [19,0,0,0,0,8,4,0,8,2,1,0,0]) := by
  rw [feasible_iff,show expand (line [19,0,0,0,0,8,4,0,8,2,1,0,0]) = decode block0 by rfl]
  exact reject_not_square test0

def ps1 : List Price := [
  row [-1,-1,-1,1,1,1,0],
  row [1,1,1,-1,-1,-1,0],
  row [-1,-1,0,-1,1,-1,0],
  row [-1,-1,0,1,-1,-1,0]]

def block1 : Segs := [(4, 16),(1, 8),(2, 16),(1, 4),(1, 2),(3, 38)]

set_option maxHeartbeats 1500000 in
lemma test1 : reject ps1 block1 [] 0 0 = true := by decide +kernel

lemma bad1 : ¬Feasible (line [0,0,0,0,8,4,0,8,2,1,0,0,19]) := by
  rw [feasible_iff,show expand (line [0,0,0,0,8,4,0,8,2,1,0,0,19]) = decode block1 by rfl]
  exact reject_not_square test1

def ps2 : List Price := [
  row [-1,0,0,0,-1,-1,1],
  row [0,0,0,0,-1,1,-1]]

def block2 : Segs := [(3, 16),(1, 8),(2, 16),(1, 4),(1, 2),(3, 38),(1, 0)]

set_option maxHeartbeats 1500000 in
lemma test2 : reject ps2 block2 [] 0 0 = true := by decide +kernel

lemma bad2 : ¬Feasible (line [0,0,0,8,4,0,8,2,1,0,0,19,0]) := by
  rw [feasible_iff,show expand (line [0,0,0,8,4,0,8,2,1,0,0,19,0]) = decode block2 by rfl]
  exact reject_not_square test2

def ps3 : List Price := [
  row [0,0,-1,1,1,0,-1],
  row [0,0,1,-1,-1,0,1],
  row [-1,-1,1,1,1,0,-1],
  row [1,1,-1,-1,-1,0,0]]

def block3 : Segs := [(2, 16),(1, 8),(2, 16),(1, 4),(1, 2),(3, 38),(2, 0)]

set_option maxHeartbeats 1500000 in
lemma test3 : reject ps3 block3 [] 0 0 = true := by decide +kernel

lemma bad3 : ¬Feasible (line [0,0,8,4,0,8,2,1,0,0,19,0,0]) := by
  rw [feasible_iff,show expand (line [0,0,8,4,0,8,2,1,0,0,19,0,0]) = decode block3 by rfl]
  exact reject_not_square test3

def ps4 : List Price := [
  row [0,0,-1,-1,-1,1,1],
  row [0,0,-1,1,1,-1,-1]]

def block4 : Segs := [(1, 16),(1, 8),(2, 16),(1, 4),(1, 2),(3, 38),(3, 0)]

set_option maxHeartbeats 1500000 in
lemma test4 : reject ps4 block4 [] 0 0 = true := by decide +kernel

lemma bad4 : ¬Feasible (line [0,8,4,0,8,2,1,0,0,19,0,0,0]) := by
  rw [feasible_iff,show expand (line [0,8,4,0,8,2,1,0,0,19,0,0,0]) = decode block4 by rfl]
  exact reject_not_square test4

def ps5 : List Price := [
  row [0,-1,1,-1,0,1,-1],
  row [0,1,-1,1,0,-1,1],
  row [-1,1,-1,1,0,-1,-1],
  row [1,-1,-1,-1,0,-1,-1]]

def block5 : Segs := [(0, 16),(1, 8),(2, 16),(1, 4),(1, 2),(3, 38),(4, 0)]

set_option maxHeartbeats 1500000 in
lemma test5 : reject ps5 block5 [] 0 0 = true := by decide +kernel

lemma bad5 : ¬Feasible (line [8,4,0,8,2,1,0,0,19,0,0,0,0]) := by
  rw [feasible_iff,show expand (line [8,4,0,8,2,1,0,0,19,0,0,0,0]) = decode block5 by rfl]
  exact reject_not_square test5

def ps6 : List Price := [
  row [-1,-1,1,-1,1,-1,0],
  row [1,0,-1,1,-1,1,0],
  row [-1,-1,1,0,-1,-1,1],
  row [-1,1,-1,-1,-1,-1,-1]]

def block6 : Segs := [(0, 8),(2, 16),(1, 4),(1, 2),(3, 38),(5, 16)]

set_option maxHeartbeats 1500000 in
lemma test6 : reject ps6 block6 [] 0 0 = true := by decide +kernel

lemma bad6 : ¬Feasible (line [4,0,8,2,1,0,0,19,0,0,0,0,8]) := by
  rw [feasible_iff,show expand (line [4,0,8,2,1,0,0,19,0,0,0,0,8]) = decode block6 by rfl]
  exact reject_not_square test6

def ps7 : List Price := [
  row [0,0,-1,0,1,-1,1],
  row [0,0,1,0,-1,1,-1],
  row [-1,-1,0,-1,-1,1,0],
  row [0,1,-1,-1,-1,-1,0]]

def block7 : Segs := [(1, 16),(1, 4),(1, 2),(3, 38),(5, 16),(1, 8)]

set_option maxHeartbeats 1500000 in
lemma test7 : reject ps7 block7 [] 0 0 = true := by decide +kernel

lemma bad7 : ¬Feasible (line [0,8,2,1,0,0,19,0,0,0,0,8,4]) := by
  rw [feasible_iff,show expand (line [0,8,2,1,0,0,19,0,0,0,0,8,4]) = decode block7 by rfl]
  exact reject_not_square test7

def ps8 : List Price := [
  row [0,-1,-1,1,1,-1,-1],
  row [0,1,1,-1,-1,0,1],
  row [-1,1,0,-1,-1,1,-1],
  row [1,-1,-1,-1,-1,-1,-1]]

def block8 : Segs := [(0, 16),(1, 4),(1, 2),(3, 38),(5, 16),(1, 8),(1, 0)]

set_option maxHeartbeats 1500000 in
lemma test8 : reject ps8 block8 [] 0 0 = true := by decide +kernel

lemma bad8 : ¬Feasible (line [8,2,1,0,0,19,0,0,0,0,8,4,0]) := by
  rw [feasible_iff,show expand (line [8,2,1,0,0,19,0,0,0,0,8,4,0]) = decode block8 by rfl]
  exact reject_not_square test8

def ps9 : List Price := [
  row [-1,-1,0,1,1,-1,0],
  row [1,1,0,-1,-1,1,0],
  row [-1,-1,0,-1,-1,-1,1],
  row [-1,-1,0,1,1,-1,-1]]

def block9 : Segs := [(0, 4),(1, 2),(3, 38),(5, 16),(1, 8),(2, 16)]

set_option maxHeartbeats 1500000 in
lemma test9 : reject ps9 block9 [] 0 0 = true := by decide +kernel

lemma bad9 : ¬Feasible (line [2,1,0,0,19,0,0,0,0,8,4,0,8]) := by
  rw [feasible_iff,show expand (line [2,1,0,0,19,0,0,0,0,8,4,0,8]) = decode block9 by rfl]
  exact reject_not_square test9

def ps10 : List Price := [
  row [-1,-1,1,1,-1,0,0],
  row [1,1,-1,-1,-1,0,0]]

def block10 : Segs := [(0, 2),(3, 38),(5, 16),(1, 8),(2, 16),(1, 4)]

set_option maxHeartbeats 1500000 in
lemma test10 : reject ps10 block10 [] 0 0 = true := by decide +kernel

lemma bad10 : ¬Feasible (line [1,0,0,19,0,0,0,0,8,4,0,8,2]) := by
  rw [feasible_iff,show expand (line [1,0,0,19,0,0,0,0,8,4,0,8,2]) = decode block10 by rfl]
  exact reject_not_square test10

def ps11 : List Price := [
  row [-1,0,1,1,-1,0,1],
  row [1,0,-1,-1,1,0,-1],
  row [-1,0,1,1,0,-1,-1],
  row [1,0,-1,-1,-1,1,1],
  row [-1,0,-1,-1,0,-1,1],
  row [-1,0,-1,0,0,1,-1]]

def block11 : Segs := [(2, 38),(5, 16),(1, 8),(2, 16),(1, 4),(1, 2)]

set_option maxHeartbeats 1500000 in
lemma test11 : reject ps11 block11 [] 0 0 = true := by decide +kernel

lemma bad11 : ¬Feasible (line [0,0,19,0,0,0,0,8,4,0,8,2,1]) := by
  rw [feasible_iff,show expand (line [0,0,19,0,0,0,0,8,4,0,8,2,1]) = decode block11 by rfl]
  exact reject_not_square test11

def ps12 : List Price := [
  row [-1,1,-1,0,0,0,0],
  row [1,-1,-1,0,0,0,-1]]

def block12 : Segs := [(1, 38),(5, 16),(1, 8),(2, 16),(1, 4),(1, 2),(1, 0)]

set_option maxHeartbeats 1500000 in
lemma test12 : reject ps12 block12 [] 0 0 = true := by decide +kernel

lemma bad12 : ¬Feasible (line [0,19,0,0,0,0,8,4,0,8,2,1,0]) := by
  rw [feasible_iff,show expand (line [0,19,0,0,0,0,8,4,0,8,2,1,0]) = decode block12 by rfl]
  exact reject_not_square test12

end HalfZero.Boundary

namespace HalfZero.Boundary

def sample : List ℕ := [19,0,0,0,0,8,4,0,8,2,1,0,0]

/-- Every way of breaking this 13-gap circle into a line fails the full
price condition, even if the remaining twelve marks are colored freely. -/
theorem obstruction : ¬Circle sample := by
  rintro ⟨x,y,h,t⟩
  have hp : x.length ≤ 13 := by
    have e : sample.length = 13 := rfl
    rw [h,List.length_append] at e
    omega
  have q : y ++ x = sample.drop x.length ++ sample.take x.length := by
    rw [h]
    simp
  change Feasible (line (y ++ x)) at t
  rw [q] at t
  suffices hh : ∀ i : ℕ, i ≤ 13 → ¬Feasible (line (sample.drop i ++ sample.take i)) from
    hh _ hp t
  intro i hi
  interval_cases i
  · exact bad0
  · exact bad1
  · exact bad2
  · exact bad3
  · exact bad4
  · exact bad5
  · exact bad6
  · exact bad7
  · exact bad8
  · exact bad9
  · exact bad10
  · exact bad11
  · exact bad12
  · exact bad0

def color (i : ℕ) : Bool :=
  decide (i < 19 ∨ 38 ≤ i ∧ i < 41 ∨ 43 ≤ i ∧ i < 59 ∨
    60 ≤ i ∧ i < 67 ∨ 68 ≤ i ∧ i < 70 ∨ i = 86 ∨ i = 91)

def exampleWord : Word := marks sample ++ [1]

lemma example_counts : exampleWord.count 0 = 42 ∧ exampleWord.count 1 = 14 := by
  decide +kernel

/- Keeping the last two marks in the test restores feasibility.
Each of the two strands is nineteen zeros, three ones, twenty-three
zeros, and four ones. -/
set_option maxHeartbeats 1500000 in
theorem example_passes : Feasible exampleWord := by
  rw [feasible_iff,square_select]
  refine ⟨color,?_⟩
  decide +kernel

end HalfZero.Boundary

namespace HalfZero.Window

/-- A boundary after i ones and x zeros. Several boundaries can have the same i. -/
def Slot (w : Word) (i x : ℕ) : Prop :=
  ∃ a b, w = a ++ b ∧ a.count 1 = i ∧ a.count 0 = x

/-- A one which is preceded by i ones and x zeros. -/
def Hinge (w : Word) (i x : ℕ) : Prop := Slot w i x ∧ Slot w (i+1) x

variable {a b c d w : Word} {i j x y k m : ℕ}

lemma bits (w : Word) : w.count 1 + w.count 0 = w.length := by
  induction w with
  | nil => simp
  | cons a t ih => fin_cases a <;> simp <;> omega

lemma z0 (n : ℕ) : (z n).count 0 = n := by simp [z, run]

lemma z1 (n : ℕ) : (z n).count 1 = 0 := by simp [z, run, List.count_replicate]

lemma no_one {w : Word} (h : w.count 1 = 0) : w = z (w.count 0) := by
  induction w with
  | nil => rfl
  | cons a t ih =>
    fin_cases a
    · simp at h
      simpa [List.count_cons, z, run, List.replicate_succ] using
        congrArg (List.cons (0 : Bit)) (ih h)
    · simp at h

lemma before {a b c d : Word} (h : a ++ b = c ++ d) (hu : a.length ≤ c.length) :
    ∃ e, c = a ++ e ∧ b = e ++ d := by
  rcases List.append_eq_append_iff.mp h with ⟨e,he,hf⟩|⟨e,he,hf⟩
  · exact ⟨e,he,hf⟩
  · have hl : e.length = 0 := by
      rw [he, List.length_append] at hu
      omega
    rw [List.length_eq_zero_iff.mp hl] at he hf
    exact ⟨[],by simpa using he.symm,by simpa using hf.symm⟩

lemma Slot.bound (h : Slot w i x) : i ≤ w.count 1 ∧ x ≤ w.count 0 := by
  obtain ⟨a,b,rfl,rfl,rfl⟩ := h
  simp

lemma Slot.ordered (h : Slot w i x) (g : Slot w j y) (u : i < j) : x ≤ y := by
  obtain ⟨a,b,ha,rfl,rfl⟩ := h
  obtain ⟨c,d,hc,rfl,rfl⟩ := g
  rcases List.append_eq_append_iff.mp (ha.symm.trans hc) with ⟨_,rfl,rfl⟩|⟨_,rfl,rfl⟩
  · simp
  · simp at u

lemma Slot.length_le (h : Slot w i x) (g : Slot w j y) (u : i < j ∨ i = j ∧ x ≤ y) :
    i + x ≤ j + y := by
  rcases u with h'|h'
  · have := h.ordered g h'
    omega
  · omega

lemma here (a b : Word) : Slot (a ++ b) (a.count 1) (a.count 0) := ⟨_,_,rfl,rfl,rfl⟩

lemma Slot.left (h : Slot (a ++ b) i x) (u : i < a.count 1 ∨ i = a.count 1 ∧ x ≤ a.count 0) :
    Slot a i x := by
  have ht := h.length_le (here a b) u
  obtain ⟨c,d,hc,rfl,rfl⟩ := h
  rw [bits,bits] at ht
  obtain ⟨e,he,_⟩ := before hc.symm ht
  exact ⟨c,e,he,rfl,rfl⟩

lemma Slot.right (h : Slot (a ++ b) i x)
    (u : a.count 1 < i ∨ a.count 1 = i ∧ a.count 0 ≤ x) :
    Slot b (i-a.count 1) (x-a.count 0) ∧ a.count 0 ≤ x := by
  have ht := (here a b).length_le h u
  obtain ⟨c,d,hc,rfl,rfl⟩ := h
  rw [bits,bits] at ht
  obtain ⟨e,rfl,he⟩ := before hc ht
  simp only [List.count_append]
  exact ⟨⟨e,d,he,by omega,by omega⟩,by omega⟩

lemma Slot.more (b : Word) (h : Slot w i x) : Slot (w ++ b) i x := by
  obtain ⟨c,d,rfl,rfl,rfl⟩ := h
  exact ⟨c,d ++ b, List.append_assoc ..,rfl,rfl⟩

lemma Slot.later (a : Word) (h : Slot w i x) :
    Slot (a ++ w) (a.count 1+i) (a.count 0+x) := by
  obtain ⟨c,d,rfl,rfl,rfl⟩ := h
  exact ⟨a ++ c,d,(List.append_assoc ..).symm,List.count_append,List.count_append⟩

lemma Slot.rev (h : Slot w i x) : Slot w.reverse (w.count 1-i) (w.count 0-x) := by
  obtain ⟨c,d,rfl,rfl,rfl⟩ := h
  exact ⟨d.reverse,c.reverse,List.reverse_append,by simp,by simp⟩

lemma Slot.pair (h : Slot w i x) (g : Slot w j y) (u : i < j ∨ i = j ∧ x ≤ y) :
    ∃ a b c, w = a ++ b ++ c ∧ a.count 1 = i ∧ a.count 0 = x ∧
      a.count 1+b.count 1 = j ∧ a.count 0+b.count 0 = y := by
  have ht := h.length_le g u
  obtain ⟨a,b,ha,rfl,rfl⟩ := h
  obtain ⟨c,d,hc,rfl,rfl⟩ := g
  rw [bits,bits] at ht
  obtain ⟨e,rfl,_⟩ := before (ha.symm.trans hc) ht
  exact ⟨a,e,d,hc,rfl,rfl,List.count_append.symm,List.count_append.symm⟩

lemma Slot.between (h : Slot w i x) (g : Slot w i y) {p : ℕ} (u : x ≤ p) (v : p ≤ y) :
    Slot w i p := by
  obtain ⟨a,b,c,rfl,ha,hx,hb,hy⟩ := h.pair g (Or.inr ⟨rfl,by omega⟩)
  obtain ⟨s,t,rfl,hs⟩ := split_count 0 b (p-x) (by omega)
  simp only [List.count_append] at hb
  refine ⟨a ++ s,t ++ c,by simp [List.append_assoc],?_,?_⟩ <;>
    rw [List.count_append] <;> omega

lemma first_one (h : 0 < w.count 1) : ∃ t b, w = z t ++ [1] ++ b := by
  induction w with
  | nil => simp at h
  | cons a w ih =>
    fin_cases a
    · simp at h
      obtain ⟨t,b,hh⟩ := ih (List.count_pos_iff.mpr h)
      exact ⟨t+1,b,by simp [z, run, List.replicate_succ, hh]⟩
    · exact ⟨0,w,rfl⟩

lemma exists_hinge (h : i < w.count 1) : ∃ x, Hinge w i x := by
  obtain ⟨a,b,rfl,ha⟩ := split_count 1 w i (by omega)
  rw [List.count_append] at h
  obtain ⟨t,c,rfl⟩ := first_one (w:=b) (by omega)
  refine ⟨a.count 0+t,⟨a ++ z t,[1] ++ c,by simp [List.append_assoc],?_,?_⟩,
    ⟨a ++ z t ++ [1],c,by simp [List.append_assoc],?_,?_⟩⟩ <;>
    simp [ha, z1, z0]

lemma Hinge.rev (h : Hinge w i x) : Hinge w.reverse (w.count 1-(i+1)) (w.count 0-x) := by
  have := h.2.bound
  refine ⟨h.2.rev,?_⟩
  rw [show w.count 1-(i+1)+1 = w.count 1-i from by omega]
  exact h.1.rev

end HalfZero.Window

namespace HalfZero.Window

variable {a b c d w front : Word} {q r x y u v i j k m n : ℕ}

lemma packet_turn (h : Store front (a.count 0)) (hc : a.count 1 = b.count 1) :
    Store (front ++ (a ++ b)) (b.count 0) := by
  have p := make_packet a b _ 0 _ rfl rfl hc
  have t := attach h 0 p (s:=a.count 0) (by omega) (by omega) (by omega) (by omega)
  rw [show (a.count 0 + 0 + b.count 0 - a.count 0) = b.count 0 from by omega] at t
  simpa only [show z 0 = [] from rfl, List.append_nil] using t

lemma one_turn (h : Store front q) (e : Slot w k q) (hc : w.count 1 = 2*k) :
    Store (front ++ w) (w.count 0-q) := by
  obtain ⟨a,b,rfl,rfl,rfl⟩ := e
  rw [List.count_append] at hc ⊢
  rw [Nat.add_sub_cancel_left]
  exact packet_turn h (by omega)

lemma close (h : Store w q) (g : q ≤ n) : Feasible (w ++ z n) := by
  have t := add_gap h n 0 (by omega) (by omega)
  refine finish (lo:=0) (hi:=0) ⟨le_rfl,?_⟩ rfl
  intro r _ hr
  rwa [show r = 0 from by omega]

/-- Two consecutive groups meet at the midpoint of the chosen centers. -/
lemma two_turns (hw : w.count 1 = 2*m) (hk : 0 < k) (hm : k < m)
    (a : Slot w k q) (b : Slot w (m+k) r)
    (c : Slot w (2*k) u) (d : Slot w (2*k) v)
    (h₁ : 2*u ≤ q+r) (h₂ : q+r ≤ 2*v)
    (h : Store front q) (hy : w.count 0 ≤ r+y) :
    Feasible (front ++ w ++ z y) := by
  obtain ⟨s,t,f,he,hs,hx,ht,hv⟩ := c.pair d (Or.inr ⟨rfl,by omega⟩)
  have eg : t = z (t.count 0) := no_one (by omega)
  rw [he,List.count_append,List.count_append] at hw hy
  rw [he,List.append_assoc] at a
  rw [he] at b
  have ha := a.left (Or.inl (by omega))
  obtain ⟨hb,hge⟩ := b.right (Or.inl (by rw [List.count_append]; omega))
  simp only [List.count_append] at hb hge
  have t₁ := one_turn h ha hs
  have t₂ := add_gap t₁ (t.count 0) (r-(s.count 0+t.count 0)) (by omega) (by omega)
  have t₃ := one_turn t₂ hb (by omega)
  have t₄ := close (n:=y) t₃ (by omega)
  rw [he,eg]
  simpa only [List.append_assoc] using t₄

/-- Rotate a suffix, possibly the whole word. -/
def Placed (w : Word) : Prop :=
  ∃ a b c, w = a ++ b ++ c ∧ Feasible (a ++ c ++ b)

lemma Placed.cuts (h : Placed w) : Blocks Feasible w := by
  obtain ⟨a,b,c,he,hf⟩ := h
  refine ⟨a,b,c,he,Equiv.swap 1 2,?_⟩
  simp only [List.ofFn_succ,List.ofFn_zero]
  change Feasible [a,c,b].flatten
  simpa using hf

lemma Placed.flip (h : Placed w.reverse) : Blocks Feasible w := by
  obtain ⟨a,b,c,he,hf⟩ := h
  exact prefix_cut (a:=c.reverse) (b:=b.reverse) (c:=a.reverse)
    (by simpa [List.append_assoc] using congrArg List.reverse he)
    (by simpa [List.append_assoc] using rev_feasible _ hf)

lemma place {L R : Word} (h : q ≤ n)
    (v : Feasible ((front ++ z q) ++ (R ++ L) ++ z (n-q))) :
    Placed ((front ++ L) ++ z n ++ R) := by
  refine ⟨front,L ++ z (n-q),z q ++ R,?_,?_⟩
  · rw [show z n = z (n-q) ++ z q from by rw [← z_add,Nat.sub_add_cancel h]]
    simp [List.append_assoc]
  · simpa only [List.append_assoc] using v

lemma visible {L R : Word} (hw : (R ++ L).count 1 = 2*m) (hk : 0 < k) (hm : k < m)
    (a : Slot (R ++ L) k q) (b : Slot (R ++ L) (m+k) r)
    (c : Slot (R ++ L) (2*k) u) (d : Slot (R ++ L) (2*k) v)
    (h₁ : 2*u ≤ q+r) (h₂ : q+r ≤ 2*v)
    (hy : q+(R ++ L).count 0 ≤ n+r) :
    Placed (L ++ z n ++ R) := by
  have := b.bound
  have h := two_turns hw hk hm a b c d h₁ h₂
    ((interval_start q).2 q (by omega) le_rfl) (y:=n-q) (by omega)
  exact place (front:=[]) (L:=L) (R:=R) (q:=q) (by omega) h

end HalfZero.Window

namespace HalfZero.Window

/-- All the zeros outside any subword with m+1 ones fit in the reserved run. -/
def Budget (w : Word) (m n : ℕ) : Prop :=
  ∀ a b c : Word, w = a ++ b ++ c → b.count 1 = m+1 → a.count 0 + c.count 0 ≤ n

/-- A midpoint falling in the gap after an odd number of ones. -/
def OddMid (w : Word) (m n k q r u v : ℕ) : Prop :=
  0 < k ∧ k+1 < m ∧
  Hinge w k q ∧ Hinge w (m+k) r ∧ Hinge w (2*k) u ∧ Hinge w (2*k+1) v ∧
  2*u ≤ q+r ∧ q+r ≤ 2*v ∧ q + w.count 0 ≤ n+r

variable {w L R : Word} {m n i k a b c d q r u v : ℕ}

lemma Budget.cost (h : Budget w m n) (x : Hinge w i a) (y : Hinge w (m+i) b) :
    a + w.count 0 ≤ n + b := by
  obtain ⟨A,B,C,he,hA,hx,hB,hy⟩ := x.1.pair y.2 (Or.inl (by omega))
  have := h A B C he (by omega)
  rw [he,List.count_append,List.count_append]
  omega

lemma spread (h : Slot w k a) (h' : Slot w k b)
    (g : Slot w (m+k) c) (g' : Slot w (m+k) d)
    (_ha : a ≤ b) (hc : c ≤ d)
    (hx : a+w.count 0 ≤ n+c) (hy : b+w.count 0 ≤ n+d)
    (hl : 2*u ≤ b+d) (hr : a+c ≤ 2*v) (hu : u ≤ v) :
    ∃ q r, Slot w k q ∧ Slot w (m+k) r ∧ 2*u ≤ q+r ∧ q+r ≤ 2*v ∧
      q+w.count 0 ≤ n+r := by
  by_cases e : 2*u ≤ a+d
  · exact ⟨a, max c (2*u-a),h,g.between g' (by omega) (by omega),
      by omega,by omega,by omega⟩
  · exact ⟨2*u-d,d,h.between h' (by omega) (by omega),g',by omega,by omega,by omega⟩

/-- The gap containing the midpoint changes from too far left to too far right.
A jump over the midpoint leaves an odd gap with specified centers. -/
lemma cross (hw : (R ++ L).count 1 = 2*m) (hm : 2 ≤ m)
    (hb : Budget (R ++ L) m n) :
    Placed (L ++ z n ++ R) ∨ ∃ k q r u v, OddMid (R ++ L) m n k q r u v := by
  classical
  have hex : ∀ i, ∃ x, i < 2*m → Hinge (R ++ L) i x := by
    intro i
    by_cases h : i < 2*m
    · obtain ⟨x,hx⟩ := exists_hinge (w:=R ++ L) (i:=i) (by omega)
      exact ⟨x,fun _ => hx⟩
    · exact ⟨0,fun h' => (h h').elim⟩
  choose p hp using hex
  have mono {i j : ℕ} (a : i ≤ j) (b : j < 2*m) : p i ≤ p j :=
    (hp i (by omega)).1.ordered (hp j b).2 (by omega)
  let hit := fun i : ℕ => 0 < i ∧ p (i-1) + p (m+i-1) ≤ 2*p (2*i)
  have hend : hit (m-1) := by
    have ha := mono (i:=m-1-1) (j:=2*(m-1)) (by omega) (by omega)
    have hc := mono (i:=m+(m-1)-1) (j:=2*(m-1)) (by omega) (by omega)
    exact ⟨by omega, by omega⟩
  have ex : ∃ i, hit i := ⟨_,hend⟩
  let k := Nat.find ex
  have hk : 0 < k ∧ p (k-1) + p (m+k-1) ≤ 2*p (2*k) := Nat.find_spec ex
  have hkm : k < m := by
    have t : k ≤ m-1 := Nat.find_min' ex hend
    omega
  have ha := hp (k-1) (by omega)
  have hc := hp (m+k-1) (by omega)
  have he : m+k-1 = m+(k-1) := by omega
  have hay := hb.cost ha (b:=p (m+k-1)) (by rwa [← he])
  have ht := hp (2*k-1) (by omega)
  by_cases h : 2*p (2*k-1) ≤ p k+p (m+k)
  · left
    have hb' := hp k (by omega)
    have hd := hp (m+k) (by omega)
    have hv := hp (2*k) (by omega)
    obtain ⟨q,r,hq,hr,h₁,h₂,hy⟩ := spread
      (k:=k) (m:=m) (a:=p (k-1)) (c:=p (m+k-1))
      (by simpa only [Nat.sub_add_cancel hk.1] using ha.2) hb'.1
      (by simpa only [Nat.sub_add_cancel (show 1 ≤ m+k from by omega)] using hc.2) hd.1
      (mono (by omega) (by omega)) (mono (by omega) (by omega))
      hay (hb.cost hb' hd) h hk.2 (mono (by omega) (by omega))
    exact visible hw hk.1 hkm hq hr
      (by simpa only [Nat.sub_add_cancel (show 1 ≤ 2*k from by omega)] using ht.2)
      hv.1 h₁ h₂ hy
  · right
    have hbig : 1 < k := by
      by_contra e
      have u := mono (i:=2*k-1) (j:=k) (by omega) (by omega)
      have v := mono (i:=2*k-1) (j:=m+k) (by omega) (by omega)
      omega
    have hprev : ¬hit (k-1) := Nat.find_min ex (show k-1 < k from by omega)
    unfold hit at hprev
    have al := mono (i:=k-1-1) (j:=k-1) (by omega) (by omega)
    have cl := mono (i:=m+(k-1)-1) (j:=m+k-1) (by omega) (by omega)
    have ar := mono (i:=k-1) (j:=k) (by omega) (by omega)
    have cr := mono (i:=m+k-1) (j:=m+k) (by omega) (by omega)
    exact ⟨k-1,p (k-1),p (m+k-1),p (2*(k-1)),p (2*k-1),by omega,by omega,
      ha,by rwa [← he],hp _ (by omega),
      by rwa [show 2*(k-1)+1 = 2*k-1 from by omega],by omega,by omega,hay⟩

end HalfZero.Window

namespace HalfZero.Window

variable {A B D W : Word} {k i j m x y e q r u v n : ℕ}

lemma Hinge.same (h : Hinge W i x) (g : Hinge W i y) : x = y := by
  have ha := h.1.ordered g.2 (by omega)
  have hb := g.1.ordered h.2 (by omega)
  omega

lemma join_mark (A B : Word) (e : ℕ) :
    Hinge (A ++ (z e ++ [1]) ++ B) (A.count 1) (A.count 0+e) := by
  refine ⟨⟨A ++ z e,[1] ++ B,by simp [List.append_assoc],?_,?_⟩,
    ⟨A ++ (z e ++ [1]),B,rfl,?_,?_⟩⟩ <;> simp [z0,z1]

lemma Hinge.keep (h : Hinge (A ++ D ++ B) i x) (hi : i < A.count 1) :
    Hinge (A ++ B) i x := by
  rw [List.append_assoc] at h
  have ha := h.1.left (Or.inl hi)
  have := ha.bound
  exact ⟨ha.more B,(h.2.left (by omega)).more B⟩

lemma Slot.skip (h : Slot (A ++ D ++ B) i x)
    (hi : (A ++ D).count 1 < i ∨ (A ++ D).count 1 = i ∧ (A ++ D).count 0 ≤ x) :
    Slot (A ++ B) (i-D.count 1) (x-D.count 0) ∧ D.count 0 ≤ x := by
  obtain ⟨t,ht⟩ := h.right hi
  have l := t.later A
  simp only [List.count_append] at ht hi l
  rw [show A.count 1+(i-(A.count 1+D.count 1)) = i-D.count 1 from by omega,
    show A.count 0+(x-(A.count 0+D.count 0)) = x-D.count 0 from by omega] at l
  exact ⟨l,by omega⟩

lemma Hinge.jump (h : Hinge (A ++ (z e ++ [1]) ++ B) i x) (hi : A.count 1 ≤ i) :
    Slot (A ++ B) i (x-e) ∧ e ≤ x := by
  have p := join_mark A B e
  have o := p.1.ordered h.2 (by omega)
  have t := h.2.skip (by simp [z0,z1]; omega)
  simpa [z0,z1] using t

lemma Slot.behead (h : Slot ([1] ++ A) (i+1) x) (hi : 0 < i) : Slot A i x := by
  simpa using (h.right (Or.inl (by simp [hi]))).1

lemma begin_pair (e q : ℕ) : Store ((z e ++ [1] ++ z q) ++ [1]) q := by
  have h := (interval_start e).2 0 (by omega) (by omega)
  have f : Slot ([1] ++ z q ++ [1]) 1 0 :=
    ⟨[1],z q ++ [1],List.append_assoc ..,rfl,rfl⟩
  have t := one_turn h f (by simp [z1])
  simpa [List.append_assoc, z0] using t

end HalfZero.Window

namespace HalfZero.Window

variable {A B R : Word} {m n k e q r u v : ℕ}

/-- If moving an initial string of zeros makes the midpoint an even boundary,
stop there. The second cut divides the reserved run. -/
lemma move_zeros (hw : (R ++ (z e ++ [1]) ++ B).count 1 = 2*m)
    (h : OddMid (R ++ (z e ++ [1]) ++ B) m n k q r u v)
    (hs : 2*k+1 ≤ R.count 1) (ht : R.count 1 ≤ m+k)
    (hx : q+r ≤ 2*u+e) :
    Placed ((z e ++ [1] ++ B) ++ z n ++ R) := by
  obtain ⟨hk,hm,hq,hr,hu,hv,hl,hh,hy⟩ := h
  let f := q+r-2*u
  let D := z (e-f) ++ [1] ++ B
  have hf : f ≤ e := by unfold f; omega
  have he : z e ++ [1] ++ B = z f ++ D := by
    unfold D
    rw [← List.append_assoc,← List.append_assoc,← z_add,Nat.add_sub_of_le hf]
  have hw' : R ++ (z e ++ [1]) ++ B = R ++ z f ++ D := by
    rw [List.append_assoc,he,List.append_assoc]
  have hge := (join_mark R B e).1.ordered hr.2 (by omega)
  rw [hw'] at hw hq hu hr hy
  have h₁ := (hq.keep (by omega)).1
  have h₂ := (hu.keep (by omega)).1
  have h₃ := hr.1.skip (by simp only [List.count_append,z1,z0]; omega)
  simp only [z1,z0,Nat.sub_zero] at h₃
  have hsize : (R ++ z f ++ D).count 0 = (R ++ D).count 0+f := by
    simp only [List.count_append,z0]
    omega
  have hone : (R ++ D).count 1 = 2*m := by
    simpa [List.count_append,z1] using hw
  have hstart : Store (z f ++ z q) q := by
    rw [← z_add]
    exact (interval_start _).2 q (by omega) (by omega)
  have := hr.1.bound
  have g : q+(r-f) = 2*u := by unfold f at *; omega
  rw [he]
  refine place (q:=q) (by omega) ?_
  exact two_turns hone hk (by omega) h₁ h₃.1 h₂ h₂
    (by omega) (by omega) hstart (by omega)

/-- With the first one kept at the front, match it with the first one
after the run. The two remaining groups now divide at an even index. -/
lemma move_one (hR : R = [1] ++ A)
    (hw : (R ++ (z e ++ [1]) ++ B).count 1 = 2*m)
    (h : OddMid (R ++ (z e ++ [1]) ++ B) m n k q r u v)
    (hs : 2*k+1 ≤ R.count 1)
    (hx : R.count 1 = 2*k+1 → q+r+e ≤ 2*v) :
    Placed ((z e ++ [1] ++ B) ++ z n ++ R) := by
  by_cases test : R.count 1 ≤ m+k ∧ q+r ≤ 2*u+e
  · exact move_zeros hw h hs test.1 test.2
  obtain ⟨hk,hm,hq,hr,hu,hv,hl,hh,hy⟩ := h
  have ha := (hq.keep (by omega)).2
  have hc := (hu.keep (by omega)).2
  have ex : ∃ s t, Slot (R ++ B) (m+k) s ∧ Slot (R ++ B) (2*k+1) t ∧
      2*u ≤ q+s ∧ q+s ≤ 2*t ∧ r ≤ s+e := by
    by_cases hcut : R.count 1 ≤ m+k
    · obtain ⟨hb,he⟩ := hr.jump hcut
      by_cases hlast : R.count 1 = 2*k+1
      · obtain ⟨hd,hf⟩ := hv.jump (by omega)
        exact ⟨r-e,v-e,hb,hd,by omega,by omega,by omega⟩
      · exact ⟨r-e,v,hb,(hv.keep (by omega)).1,by omega,by omega,by omega⟩
    · exact ⟨r,v,(hr.keep (by omega)).1,(hv.keep (by omega)).1,hl,hh,by omega⟩
  obtain ⟨s,t,hb,hd,h₁,h₂,he⟩ := ex
  have := hr.1.bound
  have hqn : q ≤ n := by omega
  have hsize : (R ++ (z e ++ [1]) ++ B).count 0 = (A ++ B).count 0+e := by
    simp [hR,z0]
    omega
  have hone : (A ++ B).count 1 = 2*(m-1) := by
    simp [hR,z1] at hw
    rw [List.count_append]
    omega
  rw [hR,List.append_assoc] at ha hb hc hd
  rw [show m+k = (m-1+k)+1 from by omega] at hb
  have hg := two_turns hone hk (by omega) (ha.behead hk) (hb.behead (by omega))
    (hc.behead (by omega)) (hd.behead (by omega)) h₁ h₂
    (begin_pair e q) (y:=n-q) (by omega)
  refine place (front:=z e ++ [1]) (q:=q) hqn ?_
  simpa only [hR,List.append_assoc] using hg

end HalfZero.Window

namespace HalfZero.Window

variable {W L R A B : Word} {m n k e q r u v : ℕ}

lemma OddMid.reverse (hw : W.count 1 = 2*m) (h : OddMid W m n k q r u v) :
    OddMid W.reverse m n (m-k-1) (W.count 0-r) (W.count 0-q) (W.count 0-v) (W.count 0-u) := by
  obtain ⟨hk,hm,hq,hr,hu,hv,hl,hh,hy⟩ := h
  have bq := hq.1.bound
  have br := hr.1.bound
  have bu := hu.1.bound
  have bv := hv.1.bound
  refine ⟨by omega,by omega,?_,?_,?_,?_,by omega,by omega,?_⟩
  · rw [show m-k-1 = W.count 1-(m+k+1) from by omega]
    exact hr.rev
  · rw [show m+(m-k-1) = W.count 1-(k+1) from by omega]
    exact hq.rev
  · rw [show 2*(m-k-1) = W.count 1-(2*k+1+1) from by omega]
    exact hv.rev
  · rw [show 2*(m-k-1)+1 = W.count 1-(2*k+1) from by omega]
    exact hu.rev
  · rw [List.count_reverse]
    omega

lemma aim (hR : R = [1] ++ A) (hl : 0 < L.count 1)
    (hw : (R ++ L).count 1 = 2*m)
    (h : OddMid (R ++ L) m n k q r u v)
    (hs : 2*k+1 ≤ R.count 1)
    (hx : R.count 1 = 2*k+1 → q+r ≤ v+R.count 0) :
    Placed (L ++ z n ++ R) := by
  obtain ⟨e,B,rfl⟩ := first_one hl
  rw [← List.append_assoc] at hw h
  refine move_one hR hw h hs ?_
  intro he
  have hv := h.2.2.2.2.2.1
  have t := join_mark R B e
  rw [he] at t
  have := hv.same t
  have := hx he
  omega

lemma internal (hR : R = [1] ++ A) (hL : L = B ++ [1])
    (hw : (R ++ L).count 1 = 2*m) (hm : 2 ≤ m)
    (hb : Budget (R ++ L) m n) : Blocks Feasible (L ++ z n ++ R) := by
  rcases cross hw hm hb with h|⟨k,q,r,u,v,h⟩
  · exact h.cuts
  have hL' : 0 < L.count 1 := by simp [hL]
  have hR' : 0 < R.reverse.count 1 := by simp [hR]
  by_cases f : 2*k+1 ≤ R.count 1 ∧ (R.count 1 = 2*k+1 → q+r ≤ v+R.count 0)
  · exact (aim hR hL' hw h f.1 f.2).cuts
  · have hh := h.reverse hw
    have hu := h.2.2.2.2.1
    have hv := h.2.2.2.2.2.1
    have huv := hu.1.ordered hv.2 (by omega)
    have hq := h.2.2.1.1.bound
    have hr := h.2.2.2.1.1.bound
    have hg : (R ++ L).reverse.count 1 = 2*m := by simpa only [List.count_reverse] using hw
    rw [List.reverse_append] at hg hh
    have hl : L.reverse = [1] ++ B.reverse := by simp [hL]
    have hm' := h.2.1
    rw [List.count_append] at hw
    apply Placed.flip
    rw [List.reverse_append,List.reverse_append,rev_z,← List.append_assoc]
    refine aim hl hR' hg hh ?_ ?_
    · rw [List.count_reverse]
      omega
    · simp only [List.count_reverse,List.count_append] at hq hr ⊢
      omega

lemma Budget.trim (p s : ℕ) (h : Budget (z p ++ W ++ z s) m n) :
    Budget W m (s+n+p) := by
  intro a b c e hb
  have t := h (z p ++ a) b (c ++ z s) (by simp [e,List.append_assoc]) hb
  simp only [List.count_append,z0] at t
  omega

end HalfZero.Window

namespace HalfZero
open Window

/-- In a word with 2m ones choose an internal run of n zeros. Read the
complement starting just after it. If each block of m+1 consecutive ones
leaves at most n complement zeros outside, the price condition is attainable.
Neither an upper bound on the number of ones nor even zero count is needed. -/
theorem h1_window (P Q : Word) (n m : ℕ) (hp : 0 < P.count 1) (hq : 0 < Q.count 1)
    (hw : (Q ++ P).count 1 = 2*m) (hb : Budget (Q ++ P) m n) :
    Blocks Feasible (P ++ z n ++ Q) := by
  by_cases hm : 2 ≤ m
  · obtain ⟨p,A,hQ⟩ := first_one hq
    obtain ⟨s,C,he⟩ := first_one (w:=P.reverse) (by simpa using hp)
    have hP : P = (C.reverse ++ [1]) ++ z s := by
      simpa [List.append_assoc,rev_z] using congrArg List.reverse he
    have hg : Q ++ P = z p ++ (([1] ++ A) ++ (C.reverse ++ [1])) ++ z s := by
      simp only [hP,hQ,List.append_assoc]
    rw [hg] at hw hb
    have ht := internal (R:=[1] ++ A) (L:=C.reverse ++ [1]) rfl rfl
        (m:=m) (by simpa [z1] using hw) hm (hb.trim p s)
    rw [hP,hQ]
    simpa only [List.append_assoc,z_add] using ht
  · have h : (P ++ z n ++ Q).count 1 = 2*m := by
      simp only [List.count_append,z1] at hw ⊢
      omega
    exact h1_twelve _ ⟨m,by omega⟩ (by omega)

end HalfZero

namespace HalfZero.Orbit

open OMA.R_shuffle_square_two_cuts_R2 Finset

/-- The number of ones before a boundary of the original word. -/
def level (w : Word) (i : ℕ) := (w.take i).count 1

/-- After a rotation with shift s on a circle of n ones, the point
originally at t is at x with nonnegative integer height h. -/
def Site (n s t x h : ℕ) : Prop :=
  (t+s = x ∨ t+s = x+n) ∧ h ≤ x ∧ x+h ≤ n ∧ (x+h)%2 = 0

def Link (x h y k : ℕ) : Prop := x+h+k = y ∨ y+k+h = x

def Near (x h y k : ℕ) : Prop :=
  (x ≤ y ∧ x+h ≤ y+k ∧ x+k ≤ y+h) ∨ (y ≤ x ∧ y+k ≤ x+h ∧ y+h ≤ x+k)

variable {a b w : Word} {A B Z : Finset ℕ} {i j : ℕ}

lemma rank_count (w : Word) (d : Bit) (i : ℕ) (hi : i ≤ w.length) :
    rank (places w d) i = (w.take i).count d := by
  induction i with
  | zero => simp [rank]
  | succ i ih =>
    have h : i < w.length := hi
    have e : i ∈ places w d ↔ w[i] = d := by simp [places,h]
    have hn : i ∉ (places w d).filter (· < i) := by simp
    rw [List.take_succ_eq_append_getElem h,List.count_append,← ih (by omega),rank,rank,lt_step]
    by_cases h' : w[i] = d
    · simp [e,h',hn]
    · simp [e,h']

lemma places_card (w : Word) (d : Bit) : (places w d).card = w.count d := by
  have e : (places w d).filter (· < w.length) = places w d :=
    filter_true_of_mem (fun _ hi => mem_range.mp (mem_filter.mp hi).1)
  simpa only [rank,e,List.take_length] using rank_count w d w.length le_rfl

lemma rank_split (ha : A ⊆ places w 1) (hi : i ≤ w.length) :
    rank A i + rank (places w 1 \ A) i = level w i := by
  rw [level,← rank_count w 1 i hi]
  have e : (A.filter (· < i)) ⊆ (places w 1).filter (· < i) :=
    filter_subset_filter _ ha
  have hs : ((places w 1 \ A).filter (· < i)) =
      (places w 1).filter (· < i) \ A.filter (· < i) := by
    ext x
    simp only [mem_sdiff,mem_filter]
    tauto
  rw [rank,rank,rank,hs,card_sdiff_of_subset e]
  have := card_le_card e
  omega

lemma rank_mono (A : Finset ℕ) {i j : ℕ} (h : i ≤ j) : rank A i ≤ rank A j := by
  apply card_le_card
  intro u hu
  exact mem_filter.mpr ⟨(mem_filter.mp hu).1,lt_of_lt_of_le (mem_filter.mp hu).2 h⟩

lemma rank_bound (A : Finset ℕ) (i : ℕ) : rank A i ≤ A.card :=
  card_le_card (filter_subset _ _)

lemma inject_perm {R B : ℕ → ℕ} (h : Test Z R B) :
    ∃ f : ℕ → ℕ, Set.InjOn f (↑Z) ∧
      ∀ i ∈ Z, f i ∈ Z ∧ (R i = B (f i) ∨ R (f i) = B i) := by
  let r : ↥Z → ℕ := fun i => R i
  let b : ↥Z → ℕ := fun i => B i
  have eq (p : Price) :
      ∑ i, max (p (r i)) (-p (b i)) = ∑ i ∈ Z, max (p (R i)) (-p (B i)) :=
    sum_attach Z (fun i => max (p (R i)) (-p (B i)))
  obtain ⟨e,he⟩ := perm_of_unit (R:=r) (B:=b)
    (fun p hp => by rw [eq]; exact h p hp)
  let f : ℕ → ℕ := fun i => if h : i ∈ Z then (e ⟨i,h⟩).val else i
  refine ⟨f,?_,?_⟩
  · intro i hi j hj h
    change i ∈ Z at hi
    change j ∈ Z at hj
    simp only [f,dif_pos hi,dif_pos hj] at h
    exact congrArg Subtype.val (e.injective (Subtype.ext h))
  · intro i hi
    simp only [f,dif_pos hi]
    exact ⟨(e ⟨i,hi⟩).property,he ⟨i,hi⟩⟩

def turn (a b : Word) (i : ℕ) := if i < a.length then b.length+i else i-a.length

lemma turn_inj (a b : Word) : Set.InjOn (turn a b) ↑(places (a ++ b) 0) := by
  intro i hi j hj he
  have ha := mem_range.mp (mem_filter.mp (show i ∈ places (a ++ b) 0 from hi)).1
  have hb := mem_range.mp (mem_filter.mp (show j ∈ places (a ++ b) 0 from hj)).1
  simp only [List.length_append] at ha hb
  unfold turn at he
  split_ifs at he <;> omega

lemma turn_ok (h : i ∈ places (a ++ b) 0) :
    turn a b i ∈ places (b ++ a) 0 ∧
    (level (a ++ b) i + b.count 1 = level (b ++ a) (turn a b i) ∨
     level (a ++ b) i + b.count 1 = level (b ++ a) (turn a b i) + (a ++ b).count 1) := by
  simp only [places,mem_filter,mem_range,List.length_append] at h ⊢
  by_cases ha : i < a.length
  · rw [turn,if_pos ha,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
    rw [List.getElem?_append_left ha] at h
    refine ⟨⟨by omega,h.2⟩,Or.inl ?_⟩
    rw [level,level,List.take_append_of_le_length ha.le,List.take_length_add_append,
      List.count_append,add_comm]
  · have hb : i-a.length < b.length := by omega
    rw [turn,if_neg ha,List.getElem?_append_left hb]
    rw [List.getElem?_append_right (by omega)] at h
    refine ⟨⟨by omega,h.2⟩,Or.inr ?_⟩
    have t : (a ++ b).take i = a ++ b.take (i-a.length) := by
      exact (congrArg (fun j => (a ++ b).take j) (show i = a.length+(i-a.length) from by omega)).trans
        (List.take_length_add_append _)
    rw [level,level,t,List.take_append_of_le_length hb.le,List.count_append,List.count_append]
    omega

end HalfZero.Orbit

namespace HalfZero.Orbit

open Finset

/-- Heights at zero positions in the original word, with coordinates after
a rotation. Two collections of zeros of combined size greater than the
total must have a contact between them. Collections may overlap. -/
structure Wheel (w : Word) (s : ℕ) (x h : ℕ → ℕ) : Prop where
  site : ∀ i ∈ places w 0, Site (w.count 1) s (level w i) (x i) (h i)
  near : ∀ i ∈ places w 0, ∀ j ∈ places w 0, Near (x i) (h i) (x j) (h j)
  meet : ∀ A B : Finset ℕ, A ⊆ places w 0 → B ⊆ places w 0 →
    w.count 0 < A.card + B.card → ∃ i ∈ A, ∃ j ∈ B, Link (x i) (h i) (x j) (h j)

variable {a b w : Word} {A B Z : Finset ℕ} {i j : ℕ}

lemma collide {S : Finset ℕ} (f g : ℕ → ℕ)
    (hf : Set.InjOn f ↑S) (hg : Set.InjOn g ↑S)
    (hb : ∀ i ∈ S, f i ∈ Z ∧ g i ∈ Z)
    (ha : A ⊆ S) (hc : B ⊆ S) (ht : Z.card < A.card+B.card) :
    ∃ i ∈ A, ∃ j ∈ B, f i = g j := by
  have ea : (A.image f).card = A.card := card_image_iff.mpr (hf.mono ha)
  have eb : (B.image g).card = B.card := card_image_iff.mpr (hg.mono hc)
  have e : A.image f ∪ B.image g ⊆ Z :=
    union_subset (image_subset_iff.mpr (fun i hi => (hb i (ha hi)).1))
      (image_subset_iff.mpr (fun j hj => (hb j (hc hj)).2))
  have hi := card_le_card e
  have he := card_union_add_card_inter (A.image f) (B.image g)
  obtain ⟨k, hk⟩ := card_pos.mp
    (show 0 < (A.image f ∩ B.image g).card from by omega)
  obtain ⟨i,hi,ef⟩ := mem_image.mp (mem_inter.mp hk).1
  obtain ⟨j,hj,eg⟩ := mem_image.mp (mem_inter.mp hk).2
  exact ⟨i,hi,j,hj,ef.trans eg.symm⟩

def spread (A B : Finset ℕ) (i : ℕ) :=
  rank A i - rank B i + (rank B i - rank A i)

lemma equiv_data (A B : Finset ℕ) (i j : ℕ) :
    Near (rank A i + rank B i) (spread A B i)
        (rank A j + rank B j) (spread A B j) ∧
    ((rank A i = rank B j ∨ rank A j = rank B i) →
      Link (rank A i + rank B i) (spread A B i)
        (rank A j + rank B j) (spread A B j)) := by
  unfold Near Link spread
  rcases le_total i j with ht|ht
  · have := rank_mono A ht
    have := rank_mono B ht
    omega
  · have := rank_mono A ht
    have := rank_mono B ht
    omega

theorem wheel (hr : Rot Feasible w) : ∃ s x h, Wheel w s x h := by
  obtain ⟨a,b,rfl,A,ha,he,ht⟩ := hr
  let B := places (b ++ a) 1 \ A
  let f := turn a b
  let X := fun i => rank A (f i) + rank B (f i)
  let H := fun i => spread A B (f i)
  have hc : A.card + B.card = (a ++ b).count 1 := by
    dsimp [B]
    rw [card_sdiff_of_subset ha, Nat.add_sub_of_le (card_le_card ha),places_card]
    simp [add_comm]
  change A.card = B.card at he
  refine ⟨b.count 1,X,H,?_⟩
  constructor
  · intro i hi
    obtain ⟨hj,hl⟩ := turn_ok hi
    have hu : X i = level (b ++ a) (f i) :=
      rank_split ha (mem_range.mp (mem_filter.mp hj).1).le
    change level (a ++ b) i + b.count 1 = level (b ++ a) (f i) ∨
      level (a ++ b) i + b.count 1 = level (b ++ a) (f i) + (a ++ b).count 1 at hl
    rw [← hu] at hl
    refine ⟨hl,?_⟩
    have := rank_bound A (f i)
    have := rank_bound B (f i)
    dsimp [X,H,spread]
    omega
  · intro i _ j _
    exact (equiv_data A B (f i) (f j)).1
  · intro S T hs ht' hcard
    obtain ⟨p,hp,htp⟩ := inject_perm ht
    have hinj : Set.InjOn (p ∘ f) ↑(places (a ++ b) 0) := by
      intro i hi j hj h
      exact turn_inj a b hi hj (hp (turn_ok hi).1 (turn_ok hj).1 h)
    have hn : (places (b ++ a) 0).card < S.card + T.card := by
      rw [places_card,List.count_append]
      rw [List.count_append] at hcard
      omega
    obtain ⟨i,hi,j,hj,hij⟩ := collide (p ∘ f) f hinj (turn_inj a b)
      (fun i hi => ⟨(htp _ (turn_ok hi).1).1,(turn_ok hi).1⟩) hs ht' hn
    have h := (htp _ (turn_ok (hs hi)).1).2
    change p (turn a b i) = turn a b j at hij
    rw [hij] at h
    exact ⟨i,hi,j,hj,(equiv_data A B (f i) (f j)).2 h⟩

end HalfZero.Orbit

namespace HalfZero.Orbit

open Finset

def group (w : Word) (t : ℕ) := (places w 0).filter (fun i => level w i = t)

variable {a b w : Word} {i j t u n s : ℕ} {x h : ℕ → ℕ}

lemma group_le (w : Word) (t : ℕ) : group w t ⊆ places w 0 := filter_subset _ _

lemma separate (w : Word) (h : t ≠ u) : Disjoint (group w t) (group w u) := by
  refine disjoint_left.mpr ?_
  intro i hi hj
  exact h ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)

lemma segment (a b : Word) (n : ℕ) :
    n ≤ (group (a ++ z n ++ b) (a.count 1)).card := by
  let f := fun i : ℕ => a.length+i
  have ha : (range n).image f ⊆ group (a ++ z n ++ b) (a.count 1) := by
    refine image_subset_iff.mpr ?_
    intro i hi
    have hu := mem_range.mp hi
    have hl : (z n).length = n := by simp [z,run]
    have he : a.length+i < (a ++ z n).length := by simp [hl,hu]
    simp only [f, group,places,mem_filter,mem_range]
    refine ⟨⟨by rw [List.length_append]; omega,?_⟩,?_⟩
    · rw [List.getElem?_append_left he,List.getElem?_append_right (by omega),
        Nat.add_sub_cancel_left]
      simp [z,run,hu]
    · rw [level,List.take_append_of_le_length he.le,List.take_length_add_append,List.count_append]
      simp [z,run,List.take_replicate,List.count_replicate]
  have hc := card_le_card ha
  rwa [card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h), card_range] at hc

lemma single (wh : Wheel w s x h) (g : i ∈ group w t) :
    Site (w.count 1) s t (x i) (h i) := by
  have a := wh.site i (group_le _ _ g)
  rw [(mem_filter.mp g).2] at a
  exact a

lemma uniform (wh : Wheel w s x h) (g : i ∈ group w t) (f : j ∈ group w t) :
    h i = h j := by
  have a := single wh g
  have b := single wh f
  have c := wh.near i (group_le _ _ g) j (group_le _ _ f)
  unfold Site at a b
  unfold Near at c
  omega

def Related (n s : ℕ) (H : ℕ → ℕ) (t u : ℕ) :=
  ∃ x y, Site n s t x (H t) ∧ Site n s u y (H u) ∧ Near x (H t) y (H u)

def Joined (n s : ℕ) (H : ℕ → ℕ) (t u : ℕ) :=
  ∃ x y, Site n s t x (H t) ∧ Site n s u y (H u) ∧ Link x (H t) y (H u)

structure CircleTest (w : Word) (s : ℕ) (H : ℕ → ℕ) : Prop where
  dist : ∀ t u, 0 < (group w t).card → 0 < (group w u).card →
    Related (w.count 1) s H t u
  contact : ∀ A B : Finset ℕ, A ⊆ places w 0 → B ⊆ places w 0 →
    w.count 0 < A.card + B.card → ∃ i ∈ A, ∃ j ∈ B,
      Joined (w.count 1) s H (level w i) (level w j)

theorem circular_test (hw : Rot Feasible w) : ∃ s H, CircleTest w s H := by
  classical
  obtain ⟨s,x,h,wh⟩ := wheel hw
  have ex (t : ℕ) : ∃ a : ℕ, ∀ i ∈ group w t, h i = a := by
    by_cases g : (group w t).Nonempty
    · obtain ⟨j,hj⟩ := g
      exact ⟨h j,fun _ hi => uniform wh hi hj⟩
    · exact ⟨0,fun _ hi => (g ⟨_,hi⟩).elim⟩
  choose H ht using ex
  refine ⟨s,H,?_,?_⟩
  · intro t u h₁ h₂
    obtain ⟨i,hi⟩ := card_pos.mp h₁
    obtain ⟨j,hj⟩ := card_pos.mp h₂
    refine ⟨x i,x j,?_⟩
    rw [← ht t i hi,← ht u j hj]
    exact ⟨single wh hi,single wh hj,wh.near i (group_le _ _ hi) j (group_le _ _ hj)⟩
  · intro A B ha hb hc
    obtain ⟨i,hi,j,hj,hij⟩ := wh.meet _ _ ha hb hc
    refine ⟨i,hi,j,hj,x i,x j,?_⟩
    rw [← ht _ i (mem_filter.mpr ⟨ha hi,rfl⟩),← ht _ j (mem_filter.mpr ⟨hb hj,rfl⟩)]
    exact ⟨wh.site i (ha hi),wh.site j (hb hj),hij⟩

end HalfZero.Orbit

namespace HalfZero.Orbit

open Finset

variable {w : Word} {s n a b c d t u : ℕ} {H : ℕ → ℕ} {X Y Z : Finset ℕ}

lemma Joined.flip (e : Joined n s H t u) : Joined n s H u t := by
  obtain ⟨x,y,hx,hy,h⟩ := e
  exact ⟨y,x,hy,hx,Or.symm h⟩

def Contact (w : Word) (s : ℕ) (H : ℕ → ℕ) (X Y : Finset ℕ) :=
  ∃ i ∈ X, ∃ j ∈ Y, Joined (w.count 1) s H (level w i) (level w j)

lemma Contact.l (p : Contact w s H (X ∪ Y) Z) :
    Contact w s H X Z ∨ Contact w s H Y Z := by
  obtain ⟨i,hi,t⟩ := p
  rcases mem_union.mp hi with h|h
  · exact Or.inl ⟨i,h,t⟩
  · exact Or.inr ⟨i,h,t⟩

lemma Contact.r (p : Contact w s H X (Y ∪ Z)) :
    Contact w s H X Y ∨ Contact w s H X Z := by
  obtain ⟨i,hi,j,hj,t⟩ := p
  rcases mem_union.mp hj with h|h
  · exact Or.inl ⟨i,hi,j,h,t⟩
  · exact Or.inr ⟨i,hi,j,h,t⟩

lemma Contact.finish (p : Contact w s H (group w t) (group w u)) :
    Joined (w.count 1) s H t u := by
  obtain ⟨i,hi,j,hj,e⟩ := p
  rwa [(mem_filter.mp hi).2,(mem_filter.mp hj).2] at e

/-- Constraints forced by gaps of sizes 5,2,3,2 out of twelve zeros.
They also hold with all four multiplicities scaled by a common factor. -/
structure Forced (E : ℕ → ℕ → Prop) (a b c d : ℕ) : Prop where
  ac : E a a ∨ E a c
  ad : E a a ∨ E a d ∨ E d d
  ab : E a a ∨ E a b ∨ E b b
  cb : E c c ∨ E a c ∨ E b c
  cd : E c c ∨ E a c ∨ E c d
  bcd : E b b ∨ E c c ∨ E d d ∨ E b c ∨ E b d ∨ E c d

lemma double_group (t u : ℕ) (p : Contact w s H (group w t ∪ group w u)
    (group w t ∪ group w u)) :
    Joined (w.count 1) s H t t ∨ Joined (w.count 1) s H t u ∨ Joined (w.count 1) s H u u := by
  rcases p.l with h|h
  · rcases h.r with h|h
    · exact Or.inl h.finish
    · exact Or.inr (Or.inl h.finish)
  · rcases h.r with h|h
    · exact Or.inr (Or.inl h.finish.flip)
    · exact Or.inr (Or.inr h.finish)

lemma force (hw : CircleTest w s H) (hlt : a < b) (hgt : b < c) (hdd : c < d)
    {k : ℕ} (hk : 0 < k) (tot : w.count 0 = 12*k)
    (ha : 5*k ≤ (group w a).card) (hb : 2*k ≤ (group w b).card)
    (hc : 3*k ≤ (group w c).card) (hd : 2*k ≤ (group w d).card) :
    Forced (Joined (w.count 1) s H) a b c d := by
  let A := group w a
  let B := group w b
  let C := group w c
  let D := group w d
  change 5*k ≤ A.card at ha
  change 2*k ≤ B.card at hb
  change 3*k ≤ C.card at hc
  change 2*k ≤ D.card at hd
  have ab : Disjoint A B := separate w (by omega)
  have ac : Disjoint A C := separate w (by omega)
  have ad : Disjoint A D := separate w (by omega)
  have bc : Disjoint B C := separate w (by omega)
  have bd : Disjoint B D := separate w (by omega)
  have cd : Disjoint C D := separate w (by omega)
  have h₁ : A ⊆ places w 0 := group_le _ _
  have h₂ : B ⊆ places w 0 := group_le _ _
  have h₃ : C ⊆ places w 0 := group_le _ _
  have h₄ : D ⊆ places w 0 := group_le _ _
  have hAC := union_subset h₁ h₃
  have hAD := union_subset h₁ h₄
  have hAB := union_subset h₁ h₂
  have hBCD := union_subset (union_subset h₂ h₃) h₄
  have t₁ := card_union_of_disjoint ab
  have t₂ := card_union_of_disjoint ac
  have t₃ := card_union_of_disjoint ad
  have t₄ := card_union_of_disjoint bc
  have t₅ := card_union_of_disjoint (disjoint_union_left.mpr ⟨bd,cd⟩)
  have t₆ := card_union_of_disjoint (disjoint_union_left.mpr ⟨ab,bc.symm⟩)
  have t₇ := card_union_of_disjoint (disjoint_union_left.mpr ⟨ad,cd⟩)
  constructor
  · have g : Contact w s H A (A ∪ C) := hw.contact _ _ h₁ hAC (by omega)
    exact g.r.imp Contact.finish Contact.finish
  · have h : Contact w s H (A ∪ D) (A ∪ D) := hw.contact _ _ hAD hAD (by omega)
    exact double_group a d h
  · have h : Contact w s H (A ∪ B) (A ∪ B) := hw.contact _ _ hAB hAB (by omega)
    exact double_group a b h
  · have g : Contact w s H C (A ∪ C ∪ B) :=
      hw.contact _ _ h₃ (union_subset hAC h₂) (by omega)
    rcases g.r with h|h
    · rcases h.r with t|t
      · exact Or.inr (Or.inl t.finish.flip)
      · exact Or.inl t.finish
    · exact Or.inr (Or.inr h.finish.flip)
  · have g : Contact w s H C (A ∪ C ∪ D) :=
      hw.contact _ _ h₃ (union_subset hAC h₄) (by omega)
    rcases g.r with h|h
    · rcases h.r with t|t
      · exact Or.inr (Or.inl t.finish.flip)
      · exact Or.inl t.finish
    · exact Or.inr (Or.inr h.finish)
  · have g : Contact w s H (B ∪ C ∪ D) (B ∪ C ∪ D) :=
      hw.contact _ _ hBCD hBCD (by omega)
    rcases g.l with h|h
    · rcases h.r with t|t
      · rcases double_group b c t with z|z|z <;> tauto
      · rcases t.l with u|u <;> have z := u.finish <;> tauto
    · rcases h.r with t|t
      · rcases t.r with u|u <;> have z := u.finish.flip <;> tauto
      · exact Or.inr (Or.inr (Or.inl t.finish))

end HalfZero.Orbit

namespace HalfZero.Orbit

variable {m n s a b c d t u : ℕ} {H : ℕ → ℕ}

lemma Joined.loop (e : Joined n s H t t) : H t = 0 := by
  obtain ⟨x,y,hx,hy,h⟩ := e
  unfold Site at hx hy
  unfold Link at h
  omega

lemma Joined.dist (e : Joined (2*m) s H a b) (hu : a ≤ b) (hv : b ≤ a+2*m) :
    (H a + H b = b-a ∧ b-a ≤ m) ∨ (H a + H b = 2*m-(b-a) ∧ m ≤ b-a) := by
  obtain ⟨x,y,hx,hy,h⟩ := e
  unfold Site at hx hy
  unfold Link at h
  omega

lemma Related.bounds (e : Related (2*m) s H a b) (hu : a ≤ b) (hv : b ≤ a+2*m) :
    H a ≤ H b+(b-a) ∧ H b ≤ H a+(b-a) ∧
    H a ≤ H b+(2*m-(b-a)) ∧ H b ≤ H a+(2*m-(b-a)) ∧
    (H a+a)%2 = (H b+b)%2 := by
  obtain ⟨x,y,hx,hy,h⟩ := e
  unfold Site at hx hy
  unfold Near at h
  omega

/-- On the line after rotation there is no seam available. The C to A
contact puts D in its interior, and the large heights force B before C. -/
lemma no_seam (hm : 8 ≤ m) (hb : b = m-2) (hc : c = m+1) (hd : d = 2*m-1)
    (ac : Joined (2*m) s H 0 c) (big : 3 < H b + H c) :
    ¬Joined (2*m) s H b d ∧ (0 < H 0 → ¬Joined (2*m) s H 0 b) := by
  obtain ⟨x,z,hx,hz,h⟩ := ac
  unfold Site at hx hz
  unfold Link at h
  have pos : x = z+(m-1) := by omega
  have early (y : ℕ) (hy : Site (2*m) s b y (H b)) : z = y+3 := by
    unfold Site at hy
    omega
  constructor
  · rintro ⟨y,t,hy,ht,h'⟩
    have := early y hy
    unfold Site at hy ht
    unfold Link at h'
    omega
  · rintro ha ⟨x',y,hx',hy,h'⟩
    have := early y hy
    unfold Site at hy hx'
    unfold Link at h'
    omega

set_option maxHeartbeats 1400000 in
lemma obstruction (hm : 8 ≤ m) (he : Even m) (hb : b = m-2) (hc : c = m+1)
    (hd : d = 2*m-1) (p : Forced (Joined (2*m) s H) 0 b c d)
    (ad : Related (2*m) s H 0 d) (ac : Related (2*m) s H 0 c)
    (bc : Related (2*m) s H b c) : False := by
  obtain ⟨l,hl⟩ := he
  have t := ad.bounds (by omega) (by omega)
  have parity := ac.bounds (by omega) (by omega)
  have near := bc.bounds (by omega) (by omega)
  have low : (H 0 = 0 ∧ H d = 1) ∨ (H 0 = 1 ∧ H d = 0) := by
    rcases p.ad with e|e|e
    · have := e.loop
      omega
    · have := e.dist (by omega) (by omega)
      omega
    · have := e.loop
      omega
  have edge : Joined (2*m) s H 0 c := by
    by_contra ht
    have za := p.ac.resolve_right ht
    have ha := za.loop
    have hn : ¬Joined (2*m) s H c c := fun e => by have := e.loop; omega
    have x := ((p.cb.resolve_left hn).resolve_left ht).dist (by omega) (by omega)
    have y := ((p.cd.resolve_left hn).resolve_left ht).dist (by omega) (by omega)
    omega
  have gap := edge.dist (by omega) (by omega)
  have ⟨bd,ab⟩ := no_seam hm hb hc hd edge (by omega)
  rcases low with low|low
  · rcases p.bcd with e|e|e|e|e|e
    · have := e.loop
      omega
    · have := e.loop
      omega
    · have := e.loop
      omega
    · have := e.dist (by omega) (by omega)
      omega
    · exact bd e
    · have := e.dist (by omega) (by omega)
      omega
  · rcases p.ab with e|e|e
    · have := e.loop
      omega
    · exact ab (by omega) e
    · have := e.loop
      omega

end HalfZero.Orbit

namespace HalfZero.Orbit

open Window

/-- Four zero gaps, with a variable number of intervening ones.
The natural reading used below starts just before the isolated one. -/
def strip (m k : ℕ) : Word :=
  run 1 (m-2) ++ z (2*k) ++ run 1 3 ++ z (3*k) ++ run 1 (m-2) ++ z (2*k)

def sample (m k : ℕ) : Word := [1] ++ z (5*k) ++ strip m k

lemma ones (m : ℕ) : (run 1 m).count 1 = m := by simp [run]
lemma empty (m : ℕ) : (run 1 m).count 0 = 0 := by simp [run,List.count_replicate]

lemma strips {m k : ℕ} (hm : 8 ≤ m) :
    (strip m k).count 1 = 2*m-1 ∧ (strip m k).count 0 = 7*k := by
  simp only [strip,List.count_append,z1,z0,ones,empty]
  omega

theorem sample_counts {m k : ℕ} (hm : 8 ≤ m) :
    (sample m k).count 1 = 2*m ∧ (sample m k).count 0 = 12*k := by
  obtain ⟨h,g⟩ := strips (k:=k) hm
  simp only [sample,List.count_append,z0,z1,h,g]
  simp only [List.count_cons_self,List.count_cons_of_ne (show (1 : Bit) ≠ 0 from by decide),List.count_nil]
  omega

lemma located {a b w : Word} {n t : ℕ} (e : w = a ++ z n ++ b) (ha : a.count 1 = t) :
    n ≤ (group w t).card := by
  rw [e,← ha]
  exact segment _ _ _

theorem no_rotation {m k : ℕ} (hm : 8 ≤ m) (he : Even m) (hk : 0 < k) :
    ¬Rot Feasible (sample m k) := by
  intro hv
  unfold sample at hv
  rw [List.append_assoc] at hv
  let W := (z (5*k) ++ strip m k) ++ [1]
  obtain ⟨s,H,hw⟩ := circular_test (w:=W) (rot_swap hv)
  have size : W.count 1 = 2*m ∧ W.count 0 = 12*k := by
    obtain ⟨h,g⟩ := sample_counts (k:=k) hm
    simp only [W,List.count_append]
    simp only [sample,List.count_append] at h g
    omega
  have ha : 5*k ≤ (group W 0).card :=
    located (a:=[]) (b:=strip m k ++ [1]) (by simp [W,List.append_assoc]) rfl
  have hb : 2*k ≤ (group W (m-2)).card :=
    located (a:=z (5*k) ++ run 1 (m-2))
      (b:=run 1 3 ++ z (3*k) ++ run 1 (m-2) ++ z (2*k) ++ [1])
      (by simp only [W,strip,List.append_assoc]) (by simp [ones,z1])
  have hc : 3*k ≤ (group W (m+1)).card :=
    located (a:=z (5*k) ++ run 1 (m-2) ++ z (2*k) ++ run 1 3)
      (b:=run 1 (m-2) ++ z (2*k) ++ [1])
      (by simp only [W,strip,List.append_assoc])
      (by simp only [List.count_append,ones,z1]; omega)
  have hd : 2*k ≤ (group W (2*m-1)).card :=
    located (a:=z (5*k) ++ run 1 (m-2) ++ z (2*k) ++ run 1 3 ++ z (3*k) ++ run 1 (m-2))
      (b:=[1]) (by simp only [W,strip,List.append_assoc])
      (by simp only [List.count_append,ones,z1]; omega)
  have hf := force hw (by omega) (by omega) (by omega) hk size.2 ha hb hc hd
  have ad := hw.dist 0 (2*m-1) (by omega) (by omega)
  have ac := hw.dist 0 (m+1) (by omega) (by omega)
  have bc := hw.dist (m-2) (m+1) (by omega) (by omega)
  rw [size.1] at hf ad ac bc
  exact obstruction hm he rfl rfl rfl hf ad ac bc

lemma sample_budget {m k : ℕ} (hm : 8 ≤ m) :
    Budget (strip m k ++ [1]) m (5*k) := by
  let V := strip m k ++ [1]
  have s₁ : Slot V (m-2) 0 :=
    ⟨run 1 (m-2), z (2*k) ++ run 1 3 ++ z (3*k) ++ run 1 (m-2) ++ z (2*k) ++ [1],
      by simp only [V,strip,List.append_assoc],ones _,empty _⟩
  have s₂ : Slot V (m-2) (2*k) :=
    ⟨run 1 (m-2) ++ z (2*k), run 1 3 ++ z (3*k) ++ run 1 (m-2) ++ z (2*k) ++ [1],
      by simp only [V,strip,List.append_assoc],by simp [ones,z1],by simp [empty,z0]⟩
  have s₃ : Slot V (m+1) (2*k) :=
    ⟨run 1 (m-2) ++ z (2*k) ++ run 1 3, z (3*k) ++ run 1 (m-2) ++ z (2*k) ++ [1],
      by simp only [V,strip,List.append_assoc],
      by simp only [List.count_append,ones,z1]; omega,by simp [empty,z0]⟩
  have s₄ : Slot V (m+1) (5*k) :=
    ⟨run 1 (m-2) ++ z (2*k) ++ run 1 3 ++ z (3*k), run 1 (m-2) ++ z (2*k) ++ [1],
      by simp only [V,strip,List.append_assoc],
      by simp only [List.count_append,ones,z1]; omega,
      by simp only [List.count_append,empty,z0]; omega⟩
  intro a b c e hb
  change V = _ at e
  have start : Slot V (a.count 1) (a.count 0) :=
    ⟨a,b ++ c, by rw [e,List.append_assoc],rfl,rfl⟩
  have stop : Slot V (a.count 1 + b.count 1) (a.count 0 + b.count 0) :=
    ⟨a ++ b,c,e,List.count_append,List.count_append⟩
  have h₁ : V.count 1 = 2*m := by simp [V,(strips (k:=k) hm).1]; omega
  have h₂ : V.count 0 = 7*k := by simp [V,(strips (k:=k) hm).2]
  rw [e,List.count_append,List.count_append] at h₁ h₂
  by_cases ha : a.count 1 < m-2
  · have := start.ordered s₁ ha
    have := s₂.ordered stop (by omega)
    omega
  · have := start.ordered s₃ (by omega)
    have := s₄.ordered stop (by omega)
    omega

/-- Both counts can grow without bound. The relaxed test itself
requires two cuts on these words and is attained by two cuts. -/
theorem sharp {m k : ℕ} (hm : 8 ≤ m) (he : Even m) (hk : 0 < k) :
    Blocks Feasible (sample m k) ∧ ¬Rot Feasible (sample m k) := by
  refine ⟨?_,no_rotation hm he hk⟩
  have h := (strips (k:=k) hm).1
  exact h1_window [1] (strip m k) (5*k) m (by simp) (by omega)
    (by simp [h]; omega) (sample_budget hm)

end HalfZero.Orbit

namespace HalfZero.Flex

open Finset Function

variable {V : Type} [Fintype V] {E : V → V → Prop}

/-- Partner index on an orbit starting at a point with a loop.
On an odd orbit the first point takes its loop. -/
def mate (k i : ℕ) := if i%2 = k%2 then i+1 else i-1

lemma mate_lt {i k : ℕ} (h : i < k) : mate k i < k := by
  unfold mate
  split <;> omega

lemma mate_mate (i k : ℕ) : mate k (mate k i) = i := by
  simp only [mate]
  split_ifs <;> omega

lemma adjacent (i k : ℕ) :
    (i = 0 ∧ mate k i = 0) ∨ mate k i = i+1 ∨ mate k i + 1 = i := by
  unfold mate
  split <;> omega

/-- A directed list of distinct points of an orbit, returning to its start. -/
structure Loop (f : Equiv.Perm V) (v : V) (t : ℕ → V) (k : ℕ) : Prop where
  pos : 0 < k
  start : t 0 = v
  next : ∀ i, t (i+1) = f (t i)
  back : t k = t 0
  unique : ∀ {i j}, i < k → j < k → t i = t j → i = j

lemma get_loop (f : Equiv.Perm V) (v : V) : ∃ t k, Loop f v t k := by
  classical
  have hp : ∀ i : ℕ, f^[i] v = (f ^ i) v := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => rw [iterate_succ_apply',ih,pow_succ']; rfl
  have ht : v ∈ periodicPts f := by
    refine ⟨orderOf f,orderOf_pos f,?_⟩
    change f^[orderOf f] v = v
    rw [hp,pow_orderOf_eq_one]
    rfl
  refine ⟨fun i => f^[i] v, minimalPeriod f v, minimalPeriod_pos_of_mem_periodicPts ht,
    rfl,fun i => iterate_succ_apply' f i v,isPeriodicPt_minimalPeriod f v,?_⟩
  exact fun hi hj => (iterate_eq_iterate_iff_of_lt_minimalPeriod hi hj).mp

lemma improve (sym : ∀ i j, E i j → E j i) (f : Equiv.Perm V) (hf : ∀ i, E i (f i))
    (v : V) (hv : E v v) :
    ∃ g : Equiv.Perm V, (∀ i, E i (g i)) ∧ g (g v) = v ∧
      ∀ i, f (f i) = i → g (g i) = i := by
  classical
  obtain ⟨t,k,L⟩ := get_loop f v
  let In := fun u => ∃ i, i < k ∧ t i = u
  let g : V → V := fun u => if h : In u then t (mate k h.choose) else f u
  have onOrbit (i : ℕ) (hi : i < k) : g (t i) = t (mate k i) := by
    have hu : In (t i) := ⟨i,hi,rfl⟩
    unfold g
    rw [dif_pos hu,L.unique hu.choose_spec.1 hi hu.choose_spec.2]
  have fixed (u : V) (hu : In u) : g (g u) = u := by
    obtain ⟨i,hi,rfl⟩ := hu
    rw [onOrbit i hi,onOrbit _ (mate_lt hi),mate_mate]
  have outside (u : V) (hu : ¬In u) : ¬In (f u) := by
    rintro ⟨i,hi,he⟩
    apply hu
    cases i with
    | zero =>
      have := L.pos
      refine ⟨k-1,by omega,f.injective ?_⟩
      rw [← L.next,Nat.sub_add_cancel (by omega),L.back,he]
    | succ i =>
      refine ⟨i,by omega,f.injective ?_⟩
      rw [← L.next,he]
  have inside (u : V) : In (g u) ↔ In u := by
    by_cases h : In u
    · obtain ⟨i,hi,rfl⟩ := h
      rw [onOrbit i hi]
      exact ⟨fun _ => ⟨i,hi,rfl⟩,fun _ => ⟨_,mate_lt hi,rfl⟩⟩
    · simp [g,h,outside u h]
  have inj : Injective g := by
    intro u w he
    by_cases h : In u
    · have h' := (inside w).mp (he ▸ (inside u).mpr h)
      exact (fixed u h).symm.trans ((congrArg g he).trans (fixed w h'))
    · have h' : ¬In w := fun hw => h ((inside u).mp (he.symm ▸ (inside w).mpr hw))
      simp only [g,dif_neg h,dif_neg h'] at he
      exact f.injective he
  refine ⟨Equiv.ofBijective g ⟨inj,Finite.injective_iff_surjective.mp inj⟩,?_,
    fixed v ⟨0,L.pos,L.start⟩,?_⟩
  · intro u
    change E u (g u)
    by_cases h : In u
    · obtain ⟨i,hi,rfl⟩ := h
      rw [onOrbit i hi]
      rcases adjacent i k with ⟨e,g⟩|e|e
      · rw [g,e,L.start]
        exact hv
      · rw [e,L.next]
        exact hf _
      · have ht : t i = f (t (mate k i)) := by rw [← L.next,e]
        exact sym _ _ (ht.symm ▸ hf (t (mate k i)))
    · simpa only [g,dif_neg h] using hf u
  · intro u h
    change g (g u) = u
    by_cases hu : In u
    · exact fixed u hu
    · rw [show g u = f u from dif_neg hu,show g (f u) = f (f u) from dif_neg (outside _ hu),h]

theorem normalize (sym : ∀ i j, E i j → E j i) (f : Equiv.Perm V)
    (hf : ∀ i, E i (f i)) :
    ∃ g : Equiv.Perm V, (∀ i, E i (g i)) ∧ ∀ i, E i i → g (g i) = i := by
  classical
  suffices hh : ∀ S : Finset V, ∃ g : Equiv.Perm V, (∀ i, E i (g i)) ∧
      ∀ i ∈ S, E i i → g (g i) = i by simpa using hh univ
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨f,hf,by simp⟩
  | @insert a S ha ih =>
    obtain ⟨p,hp,h⟩ := ih
    by_cases he : E a a
    · obtain ⟨g,hg,h₁,h₂⟩ := improve sym p hp a he
      refine ⟨g,hg,?_⟩
      intro i hi hi'
      rcases mem_insert.mp hi with rfl|e
      · exact h₁
      · exact h₂ i (h i e hi')
    · refine ⟨p,hp,?_⟩
      intro i hi hi'
      rcases mem_insert.mp hi with rfl|e
      · contradiction
      · exact h i e hi'

end HalfZero.Flex

namespace HalfZero.Flex

open Finset OMA.R_shuffle_square_two_cuts_R2

abbrev Label := ℕ × ℕ
abbrev OptionPair := Bool → Label

def revenue (x : Label) (p : Price) := max (p x.1) (-p x.2)
def upper (F : OptionPair) (p : Price) := max (revenue (F false) p) (revenue (F true) p)
def cheap (p : Price) := ∀ j, -1 ≤ p j ∧ p j ≤ 1

def Compatible (x y : Label) := x.1 = y.2 ∨ y.1 = x.2
variable {D : Type}

def Selectable (F : D → Label) := (∀ a b, F a = F b) ∨ ∃ a, (F a).1 = (F a).2
def Can (F G : D → Label) := ∃ a b, Compatible (F a) (G b)
def Safe (F : OptionPair) := F false = F true ∨ (F true).1 = (F true).2

lemma Compatible.flip {x y : Label} (h : Compatible x y) : Compatible y x := Or.symm h

lemma Can.flip {x y : D → Label} (h : Can x y) : Can y x := by
  obtain ⟨a,b,t⟩ := h
  exact ⟨b,a,t.flip⟩

lemma indicators {A B C D : Prop} [Decidable A] [Decidable B] [Decidable C] [Decidable D]
    (h : A → C) (g : D → B) :
    (if A then (1:ℤ) else 0) - (if B then 1 else 0) ≤
    (if C then 1 else 0) - (if D then 1 else 0) := by
  split_ifs <;> first | decide | tauto

variable {V : Type} [Fintype V]

/-- Test the higher of the two prices separately at each vertex.
The cut inequality gives a compatible permutation even with this flexibility. -/
lemma upper_perm (F : V → D → Label) (ht : ∀ p, cheap p → ∃ c : V → D, 0 ≤ ∑ i, revenue (F i (c i)) p) :
    ∃ f : Equiv.Perm V, ∀ i, Can (F i) (F (f i)) := by
  classical
  let N := fun i : V => univ.filter (fun j => Can (F i) (F j))
  have hall (s : Finset V) : s.card ≤ (s.biUnion N).card := by
    let r := fun t => ∃ j ∈ s, ∃ d, (F j d).1 = t
    let b := fun t => ∃ j ∈ s, ∃ d, (F j d).2 = t
    let p : Price := fun t => (if b t then 1 else 0) - (if r t then 1 else 0)
    obtain ⟨choice,h⟩ := ht p (by intro j; unfold p; split_ifs <;> decide)
    have e (i : V) (a : D) :
        revenue (F i a) p ≤
        (if i ∈ s.biUnion N then 1 else 0) - (if i ∈ s then 1 else 0) := by
      have h₁ : i ∈ s → r (F i a).1 := fun hi => ⟨i,hi,a,rfl⟩
      have h₂ : i ∈ s → b (F i a).2 := fun hi => ⟨i,hi,a,rfl⟩
      have h₃ : b (F i a).1 → i ∈ s.biUnion N := by
        rintro ⟨j,hj,d,t⟩
        exact mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨mem_univ _,d,a,Or.inr t.symm⟩⟩
      have h₄ : r (F i a).2 → i ∈ s.biUnion N := by
        rintro ⟨j,hj,d,t⟩
        exact mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨mem_univ _,d,a,Or.inl t⟩⟩
      unfold revenue p
      rw [max_le_iff]
      exact ⟨indicators h₃ h₁,by rw [neg_sub]; exact indicators h₄ h₂⟩
    have hu := h.trans (sum_le_sum (s:=univ) (fun i _ => e i (choice i)))
    simp only [sum_sub_distrib,sum_boole,filter_mem_eq_inter,univ_inter] at hu
    omega
  obtain ⟨f,hf,hm⟩ := (all_card_le_biUnion_card_iff_existsInjective' N).mp hall
  exact ⟨Equiv.ofBijective f ⟨hf,Finite.surjective_of_injective hf⟩,fun i => (mem_filter.mp (hm i)).2⟩

lemma safe_loop {F : D → Label} (h : Selectable F) (e : Can F F) :
    ∃ a, Compatible (F a) (F a) := by
  rcases h with h | ⟨a,h⟩
  · obtain ⟨a,b,t⟩ := e
    exact ⟨a,by rwa [h b a] at t⟩
  · exact ⟨a,Or.inl h⟩

lemma single_choice {F : D → Label} (h : Selectable F) (e : ¬Can F F) (a b : D) : F a = F b := by
  rcases h with h | ⟨u,h⟩
  · exact h a b
  · exact (e ⟨u,u,Or.inl h⟩).elim

lemma settle (F : V → D → Label) (hs : ∀ i, Selectable (F i))
    (g : Equiv.Perm V) (hg : ∀ i, Can (F i) (F (g i)))
    (hn : ∀ i, Can (F i) (F i) → g (g i) = i) :
    ∃ c : V → D, ∀ i, Compatible (F i (c i)) (F (g i) (c (g i))) := by
  classical
  have hex (i : V) : ∃ a b, Compatible (F i a) (F (g i) b) := hg i
  choose a b hab using hex
  have single (i : V) : ∃ t, g i = i → Compatible (F i t) (F i t) := by
    by_cases e : g i = i
    · obtain ⟨t,ht⟩ := safe_loop (hs i) (by simpa only [e] using hg i)
      exact ⟨t,fun _ => ht⟩
    · exact ⟨a i,fun h => (e h).elim⟩
  choose self hself using single
  let j := Fintype.equivFin V
  let c := fun i => if g i = i then self i else if j i < j (g i) then a i else b (g i)
  refine ⟨c,?_⟩
  intro i
  by_cases ei : g i = i
  · rw [ei]
    simpa only [c,if_pos ei] using hself i ei
  have ej : g (g i) ≠ g i := fun e => ei (g.injective e)
  by_cases e : g (g i) = i
  · have h : j i ≠ j (g i) := fun y => ei (j.injective y).symm
    simp only [c,if_neg ei,if_neg ej,e]
    rcases lt_or_gt_of_ne h with h|h
    · simpa only [if_pos h,if_neg (not_lt_of_ge h.le)] using hab i
    · have h' := (hab (g i)).flip
      rw [e] at h'
      simpa only [if_pos h,if_neg (not_lt_of_ge h.le)] using h'
  · have u : ¬Can (F i) (F i) := fun t => e (hn i t)
    have v : ¬Can (F (g i)) (F (g i)) := fun t => e (g.injective (hn (g i) t))
    rw [single_choice (hs i) u (c i) (a i),single_choice (hs (g i)) v (c (g i)) (b i)]
    exact hab i

/-- Although the higher price can use a different label for every test,
there is a single choice working for all prices when every variable
vertex has an equal-rank option. -/
theorem choose_once (F : V → D → Label) (hs : ∀ i, Selectable (F i))
    (ht : ∀ p, cheap p → ∃ c : V → D, 0 ≤ ∑ i, revenue (F i (c i)) p) :
    ∃ c : V → D, ∀ p, 0 ≤ ∑ i, revenue (F i (c i)) p := by
  obtain ⟨f,hf⟩ := upper_perm F ht
  obtain ⟨g,hg,hn⟩ := normalize (E:=fun i j => Can (F i) (F j))
    (fun _ _ h => h.flip) f hf
  obtain ⟨c,hc⟩ := settle F hs g hg hn
  exact ⟨c,fun p => all_prices (R:=fun i => (F i (c i)).1)
    (B:=fun i => (F i (c i)).2) g hc p⟩

theorem simultaneous (F : V → OptionPair) (hs : ∀ i, Safe (F i))
    (ht : ∀ p, cheap p → 0 ≤ ∑ i, upper (F i) p) :
    ∃ c : V → Bool, ∀ p, 0 ≤ ∑ i, revenue (F i (c i)) p := by
  apply choose_once
  · intro i
    rcases hs i with h|h
    · left
      intro a b
      cases a <;> cases b <;> simp [h]
    · exact Or.inr ⟨true,h⟩
  · intro p hp
    let a := fun i => decide (revenue (F i false) p ≤ revenue (F i true) p)
    have h (i : V) : revenue (F i (a i)) p = upper (F i) p := by
      unfold a upper
      by_cases e : revenue (F i false) p ≤ revenue (F i true) p
      · simp [e]
      · simp [e,max_eq_left (le_of_not_ge e)]
    exact ⟨a,by simp only [h]; exact ht p hp⟩

end HalfZero.Flex

namespace HalfZero.Flex

open Finset

abbrev Ledger := List Label

def fixed (x : Label) : OptionPair := fun _ => x
def either (x y : Label) : OptionPair := fun a => if a then y else x
def total (L : Ledger) (p : Price) : ℤ := (L.map (fun x => revenue x p)).sum

lemma total_append (L M : Ledger) (p : Price) :
    total (L ++ M) p = total L p + total M p := by simp [total]

lemma total_fin (L : Ledger) (p : Price) :
    ∑ i : Fin L.length, revenue (L.get i) p = total L p := by
  calc
    _ = ((List.ofFn L.get).map (fun x => revenue x p)).sum := by
      rw [List.map_ofFn,List.sum_ofFn]
      rfl
    _ = _ := by rw [List.ofFn_get]; rfl

lemma count_choices {n : ℕ} (a : Fin n → Bool) (x y : Label) :
    ∃ r s : ℕ, n = r+s ∧ ∀ p : Price,
      (∑ i, revenue (either x y (a i)) p) =
      (r:ℤ)*revenue x p + (s:ℤ)*revenue y p := by
  let r := (univ.filter fun i => ¬a i = true).card
  let s := (univ.filter fun i => a i = true).card
  have he : n = r+s := by
    have hh := card_filter_add_card_filter_not (s:=univ) (fun i => a i = true)
    simpa [r,s,add_comm] using hh.symm
  refine ⟨r,s,he,?_⟩
  intro p
  have e (i : Fin n) : revenue (either x y (a i)) p =
      if a i then revenue y p else revenue x p := by cases h : a i <;> rfl
  simp only [e,sum_ite,sum_const,nsmul_eq_mul]
  exact add_comm _ _

/-- Two blocks of movable zeros may each be divided between an interior
rank pair and an equal-rank endpoint, in integer amounts. -/
theorem split_both (L : Ledger) (n m : ℕ) (x y : Label) (u v : ℕ)
    (ht : ∀ p, cheap p →
      0 ≤ total L p + (n:ℤ)*max (revenue x p) (revenue (u,u) p)
        + (m:ℤ)*max (revenue y p) (revenue (v,v) p)) :
    ∃ a b c d : ℕ, n = a+b ∧ m = c+d ∧ ∀ p,
      0 ≤ total L p + (a:ℤ)*revenue x p + (b:ℤ)*revenue (u,u) p
        + (c:ℤ)*revenue y p + (d:ℤ)*revenue (v,v) p := by
  let F : ((Fin L.length ⊕ Fin n) ⊕ Fin m) → OptionPair :=
    Sum.elim (Sum.elim (fun i => fixed (L.get i)) (fun _ => either x (u,u)))
      (fun _ => either y (v,v))
  have hs : ∀ i, Safe (F i) := by
    rintro ((i|i)|i)
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
  have h : ∀ p, cheap p → 0 ≤ ∑ i, upper (F i) p := by
    intro p hp
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
    simpa only [F,Sum.elim_inl,Sum.elim_inr,upper,fixed,either,Bool.false_eq_true,if_false,
      if_true,max_self,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,total_fin] using ht p hp
  obtain ⟨t, hprice⟩ := simultaneous F hs h
  obtain ⟨a,b,ha,h₁⟩ := count_choices (n:=n) (fun i => t (.inl (.inr i))) x (u,u)
  obtain ⟨c,d,hc,h₂⟩ := count_choices (n:=m) (fun i => t (.inr i)) y (v,v)
  refine ⟨a,b,c,d,ha,hc,?_⟩
  intro p
  have e := hprice p
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type] at e
  change 0 ≤ (∑ i : Fin L.length, revenue (L.get i) p) +
    (∑ i : Fin n, revenue (either x (u,u) (t (.inl (.inr i)))) p) +
    ∑ i : Fin m, revenue (either y (v,v) (t (.inr i))) p at e
  rw [h₁,h₂,total_fin] at e
  omega

end HalfZero.Flex

namespace HalfZero.Flex

open Finset

/-- Sweep a word from left to right. At a one choose a counter to increment.
At a zero record the two counters, with the most recent record listed first. -/
inductive Sweep (s : Label) : Word → Label → Ledger → Prop
  | start : Sweep s [] s []
  | first {w e L} : Sweep s w e L → Sweep s (w ++ [1]) (e.1+1,e.2) L
  | second {w e L} : Sweep s w e L → Sweep s (w ++ [1]) (e.1,e.2+1) L
  | zero {w e L} : Sweep s w e L → Sweep s (w ++ [0]) e (e::L)

variable {s e f : Label} {L M : Ledger} {w a b : Word} {A B : Finset ℕ} {i : ℕ}

lemma Sweep.append (h : Sweep s a e L) (g : Sweep e b f M) :
    Sweep s (a ++ b) f (M ++ L) := by
  induction g with
  | start => simpa
  | first _ ih => simpa only [List.append_assoc] using ih.first
  | second _ ih => simpa only [List.append_assoc] using ih.second
  | zero _ ih => simpa only [List.append_assoc,List.cons_append] using ih.zero

lemma blank (s : Label) (k : ℕ) : Sweep s (z k) s (List.replicate k s) := by
  induction k with
  | zero => exact .start
  | succ k ih =>
    rw [z_add,List.replicate_succ]
    exact ih.zero

lemma total_blank (x : Label) (k : ℕ) (p : Price) :
    total (List.replicate k x) p = k * revenue x p := by
  simp [total,List.map_replicate,List.sum_replicate]

lemma append_spots (w : Word) (x y : Bit) :
    places (w ++ [x]) y =
      if x = y then insert w.length (places w y) else places w y := by
  ext i
  by_cases h : i < w.length
  · have hn : i ≠ w.length := by omega
    split <;> simp [places,h,hn,h.le]
  · have hx : w.length ≤ i := by omega
    by_cases e : i = w.length
    · subst i
      split <;> simp_all [places]
    · have h' : ¬ i < (w ++ [x]).length := by simp; omega
      split <;> simp only [places,mem_filter,mem_range,h',h,mem_insert,e] <;> simp

lemma end_out (h : A ⊆ places w 1) : w.length ∉ A :=
  fun hi => (lt_irrefl _) (mem_range.mp (mem_filter.mp (h hi)).1)

lemma below (h : A ⊆ places w 1) : rank A w.length = A.card := by
  unfold rank
  rw [filter_true_of_mem (fun _ hi => mem_range.mp (mem_filter.mp (h hi)).1)]

lemma insert_rank (h : i ∈ places w 0) : rank (insert w.length A) i = rank A i := by
  have hh := mem_range.mp (mem_filter.mp h).1
  simp [rank,Finset.filter_insert,not_lt_of_ge hh.le]

def Data (w : Word) (s e : Label) (L : Ledger) (A : Finset ℕ) :=
  A ⊆ places w 1 ∧ e.1 = s.1+A.card ∧ e.2 = s.2+(places w 1 \ A).card ∧
  ∀ p : Price, total L p = ∑ i ∈ places w 0,
    revenue (s.1+rank A i,s.2+rank (places w 1 \ A) i) p

lemma initial (s : Label) : Data [] s s [] ∅ := by simp [Data,places,total]

lemma Data.red (h : Data w s e L A) :
    Data (w ++ [1]) s (e.1+1,e.2) L (insert w.length A) := by
  obtain ⟨ha,hx,hy,ht⟩ := h
  have hn := end_out ha
  have hg : w.length ∉ places w 1 \ A :=
    end_out sdiff_subset
  simp only [Data,append_spots,if_true,if_neg (show (1:Bit) ≠ 0 from by decide),
    card_insert_of_notMem hn]
  rw [insert_sdiff_insert,sdiff_insert,erase_eq_of_notMem hg]
  refine ⟨insert_subset_insert _ ha,by omega,hy,?_⟩
  intro p
  rw [ht]
  exact sum_congr rfl fun i hi => by rw [insert_rank hi]

lemma Data.blue (h : Data w s e L A) :
    Data (w ++ [1]) s (e.1,e.2+1) L A := by
  obtain ⟨ha,hx,hy,ht⟩ := h
  have hn := end_out ha
  have hg : w.length ∉ places w 1 \ A := end_out sdiff_subset
  simp only [Data,append_spots,if_true,if_neg (show (1:Bit) ≠ 0 from by decide),
    insert_sdiff_of_notMem _ hn,card_insert_of_notMem hg]
  refine ⟨ha.trans (subset_insert _ _),hx,by omega,?_⟩
  intro p
  rw [ht]
  exact sum_congr rfl fun i hi => by rw [insert_rank hi]

lemma Data.zero (h : Data w s e L A) : Data (w ++ [0]) s e (e::L) A := by
  obtain ⟨ha,hx,hy,ht⟩ := h
  have hn : w.length ∉ places w 0 := by simp [places]
  simp only [Data,append_spots,if_true,if_neg (show (0:Bit) ≠ 1 from by decide)]
  refine ⟨ha,hx,hy,?_⟩
  intro p
  rw [sum_insert hn,below ha,below (A:=places w 1 \ A) sdiff_subset]
  change revenue e p + total L p = _
  rw [ht]
  exact congrArg (· + _) (congrArg (fun x => revenue x p) (Prod.ext hx hy))

lemma Sweep.data (h : Sweep s w e L) : ∃ A, Data w s e L A := by
  induction h with
  | start => exact ⟨_,initial _⟩
  | first _ ih => obtain ⟨A,t⟩ := ih; exact ⟨_,t.red⟩
  | second _ ih => obtain ⟨A,t⟩ := ih; exact ⟨_,t.blue⟩
  | zero _ ih => obtain ⟨A,t⟩ := ih; exact ⟨_,t.zero⟩

lemma Sweep.finish {n : ℕ} (h : Sweep (0,0) w (n,n) L)
    (ht : ∀ p, cheap p → 0 ≤ total L p) : Feasible w := by
  obtain ⟨A,hA,hx,hy,hp⟩ := h.data
  simp only [zero_add] at hx hy hp
  refine ⟨A,hA,hx.symm.trans hy,?_⟩
  intro p hh
  exact (hp p) ▸ (ht p hh)

end HalfZero.Flex

namespace HalfZero.Flex
open Finset

variable {s e f : Label} {L M : Ledger} {w a b c : Word} {A B : Finset ℕ}
    {i j k n m : ℕ}

def Trial (a b c : Word) (n m : ℕ) : Prop :=
  ∃ (x y : Label) (k : ℕ) (L M N : Ledger),
    Sweep (0,0) c x L ∧ Sweep x b y M ∧ Sweep y a (k,k) N ∧
    ∀ p, cheap p →
      0 ≤ total (L ++ M ++ N) p +
        (n:ℤ)*max (revenue x p) (revenue (k,k) p) +
        (m:ℤ)*max (revenue y p) (revenue (0,0) p)

/-- The first cut is in a gap of length n and the second in a gap of length m.
The new order is third, second, first. -/
def Flip (a b c : Word) (n m : ℕ) : Prop :=
  ∃ i j r t : ℕ, n = i+j ∧ m = r+t ∧
    Feasible ((z t ++ c) ++ (z i ++ b ++ z r) ++ (a ++ z j))

lemma Flip.cuts (h : Flip a b c n m) :
    Blocks Feasible (a ++ z n ++ b ++ z m ++ c) := by
  obtain ⟨i,j,r,t,rfl,rfl,ht⟩ := h
  refine ⟨a ++ z j,z i ++ b ++ z r,z t ++ c,?_,Equiv.swap 0 2,?_⟩
  · rw [Nat.add_comm i j,z_add,z_add]
    simp only [List.append_assoc]
  · simp only [List.ofFn_succ,List.ofFn_zero]
    change Feasible [z t ++ c,z i ++ b ++ z r,a ++ z j].flatten
    simpa using ht

theorem Trial.realize (h : Trial a b c n m) : Flip a b c n m := by
  obtain ⟨x,y,k,L,M,N,hL,hM,hN,pay⟩ := h
  obtain ⟨i,j,r,t,hn,hm,hprice⟩ := split_both (L ++ M ++ N) n m x y k 0 pay
  refine ⟨i,j,r,t,hn,hm,?_⟩
  have f := (((blank (0,0) t).append hL).append
    (((blank x i).append hM).append (blank y r))).append (hN.append (blank (k,k) j))
  apply f.finish
  intro p _
  have g := hprice p
  simp only [total_append,total_blank] at g ⊢
  omega

lemma produce (w : Word) (s : Label) (A : Finset ℕ) (ha : A ⊆ places w 1) :
    ∃ e L, Sweep s w e L ∧ Data w s e L A := by
  induction w using List.reverseRecOn generalizing A with
  | nil =>
    have he : A = ∅ := by simpa [places] using ha
    subst A
    exact ⟨_,_,.start,initial s⟩
  | append_singleton w x ih =>
    fin_cases x
    · simp only [append_spots] at ha
      obtain ⟨e,L,h,t⟩ := ih A ha
      exact ⟨_,_,h.zero,t.zero⟩
    · simp only [append_spots] at ha
      by_cases h : w.length ∈ A
      · have hb : A.erase w.length ⊆ places w 1 := by
          intro i hi
          obtain ⟨hne,hi'⟩ := mem_erase.mp hi
          exact (mem_insert.mp (ha hi')).resolve_left hne
        obtain ⟨e,L,g,t⟩ := ih _ hb
        have v := t.red
        rw [insert_erase h] at v
        exact ⟨_,_,g.first,v⟩
      · have hb : A ⊆ places w 1 := by
          intro i hi
          exact (mem_insert.mp (ha hi)).resolve_left (by rintro rfl; contradiction)
        obtain ⟨e,L,g,t⟩ := ih _ hb
        exact ⟨_,_,g.second,t.blue⟩

lemma copy (h : Feasible w) :
    ∃ k L, Sweep (0,0) w (k,k) L ∧ ∀ p : Price, cheap p → 0 ≤ total L p := by
  obtain ⟨A,ha,hc,ht⟩ := h
  obtain ⟨⟨x,y⟩,L,g,_,hx,hy,hp⟩ := produce w (0,0) A ha
  simp only [zero_add,← hc] at hx hy hp
  subst x y
  refine ⟨_,_,g,?_⟩
  intro p h
  rw [hp]
  exact ht p h

lemma remove_last {x : Bit} (h : Sweep s (w ++ [x]) e L) :
    (x = 0 ∧ ∃ N, L = e::N ∧ Sweep s w e N) ∨
    (x = 1 ∧ ∃ g, Sweep s w g L ∧ (e = (g.1+1,g.2) ∨ e = (g.1,g.2+1))) := by
  generalize he : w ++ [x] = u at h
  cases h with
  | start => simp at he
  | first h =>
    have t := congrArg List.reverse he
    simp at t
    obtain ⟨rfl,rfl⟩ := t
    exact Or.inr ⟨rfl,_,h,Or.inl rfl⟩
  | second h =>
    have t := congrArg List.reverse he
    simp at t
    obtain ⟨rfl,rfl⟩ := t
    exact Or.inr ⟨rfl,_,h,Or.inr rfl⟩
  | zero h =>
    have t := congrArg List.reverse he
    simp at t
    obtain ⟨rfl,rfl⟩ := t
    exact Or.inl ⟨rfl,_,rfl,h⟩

lemma Sweep.cut (h : Sweep s (a ++ b) f M) :
    ∃ e L N, Sweep s a e L ∧ Sweep e b f N ∧ M = N ++ L := by
  induction b using List.reverseRecOn generalizing f M with
  | nil => rw [List.append_nil] at h; exact ⟨_,_,_,h,.start,rfl⟩
  | append_singleton b x ih =>
    rw [← List.append_assoc] at h
    rcases remove_last h with ⟨rfl,Y,rfl,t⟩|⟨rfl,g,t,e⟩
    · obtain ⟨_,_,_,ha,hb,rfl⟩ := ih t
      exact ⟨_,_,_,ha,hb.zero,rfl⟩
    · obtain ⟨_,_,_,ha,hb,rfl⟩ := ih t
      rcases e with rfl|rfl
      · exact ⟨_,_,_,ha,hb.first,rfl⟩
      · exact ⟨_,_,_,ha,hb.second,rfl⟩

lemma Sweep.peel (h : Sweep s (w ++ z n) e L) :
    ∃ M, Sweep s w e M ∧ L = List.replicate n e ++ M := by
  induction n generalizing L with
  | zero => rw [show z 0 = [] from rfl,List.append_nil] at h; exact ⟨_,h,rfl⟩
  | succ n ih =>
    rw [z_add,show z 1 = [0] from rfl,← List.append_assoc] at h
    rcases remove_last h with ⟨_,M,rfl,t⟩|⟨ht,_⟩
    · obtain ⟨_,h',rfl⟩ := ih t
      exact ⟨_,h',by rw [List.replicate_succ,List.cons_append]⟩
    · contradiction

lemma Sweep.just_zeros (h : Sweep (0,0) (z n) e L) :
    e = (0,0) ∧ L = List.replicate n (0,0) := by
  obtain ⟨M,he,ht⟩ := Sweep.peel (w:=[]) h
  generalize eu : ([] : Word) = u at he
  cases he <;> simp at eu
  simpa using ht

end HalfZero.Flex

namespace HalfZero.Flex

variable {a b c : Word} {n m : ℕ}

lemma taxed (i j : ℕ) (u v : ℤ) :
    (i:ℤ)*u + (j:ℤ)*v ≤ (↑(i+j : ℕ):ℤ)*max u v := by
  rw [Nat.cast_add,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left u v) (Int.natCast_nonneg i))
    (mul_le_mul_of_nonneg_left (le_max_right u v) (Int.natCast_nonneg j))

theorem Flip.test (h : Flip a b c n m) : Trial a b c n m := by
  obtain ⟨i,j,r,t,rfl,rfl,ht⟩ := h
  obtain ⟨k,Y,g,hg⟩ := copy ht
  simp only [← List.append_assoc] at g
  obtain ⟨_,g₁,rfl⟩ := g.peel
  obtain ⟨y,_,N,g₂,hN,rfl⟩ := g₁.cut
  obtain ⟨_,g₃,rfl⟩ := g₂.peel
  obtain ⟨x,_,M,g₄,hM,rfl⟩ := g₃.cut
  obtain ⟨_,g₅,rfl⟩ := g₄.peel
  obtain ⟨_,_,L,g₆,hL,rfl⟩ := g₅.cut
  obtain ⟨rfl,rfl⟩ := g₆.just_zeros
  refine ⟨x,y,k,L,M,N,hL,hM,hN,?_⟩
  intro p hp
  have ha := hg p hp
  simp only [total_append,total_blank] at ha ⊢
  have t₁ := taxed i j (revenue x p) (revenue (k,k) p)
  have t₂ := taxed r t (revenue y p) (revenue (0,0) p)
  omega

/-- Exact elimination of both cut amounts. For the block order C, B, A,
each of the two gap choices is replaced by a maximum inside each price test. -/
theorem interchange (a b c : Word) (n m : ℕ) : Flip a b c n m ↔ Trial a b c n m :=
  ⟨Flip.test,Trial.realize⟩

end HalfZero.Flex

namespace HalfZero.Flex

def stretch (d : ℕ) (w : Word) : Word :=
  w.flatMap (fun x => if x = 0 then z d else [1])

def Backwards (w : Word) : Prop :=
  ∃ a b c, w = a ++ b ++ c ∧ Feasible (c ++ b ++ a)

variable {a b c u v w : Word} {n m k d : ℕ} {s e : Label} {L : Ledger}

lemma stretch_append (d : ℕ) (a b : Word) :
    stretch d (a ++ b) = stretch d a ++ stretch d b := by
  simp [stretch]

lemma stretch_first (d : ℕ) : stretch d [1] = [1] := by simp [stretch]
lemma stretch_zero (d : ℕ) : stretch d [0] = z d := by simp [stretch]

lemma stretch_gap (d n : ℕ) : stretch d (z n) = z (d*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [z_add,show z 1 = [0] from rfl,stretch_append,stretch_zero,ih,Nat.mul_succ,z_add]

lemma Sweep.grow (d : ℕ) (h : Sweep s w e L) :
    ∃ M, Sweep s (stretch d w) e M ∧ ∀ p : Price, total M p = d * total L p := by
  induction h with
  | start => exact ⟨_,.start,by simp [total]⟩
  | first _ ih =>
    obtain ⟨M,hm,hM⟩ := ih
    rw [stretch_append,stretch_first]
    exact ⟨_,hm.first,hM⟩
  | second _ ih =>
    obtain ⟨M,hm,hM⟩ := ih
    rw [stretch_append,stretch_first]
    exact ⟨_,hm.second,hM⟩
  | @zero w e L _ ih =>
    obtain ⟨M,hm,hM⟩ := ih
    rw [stretch_append,stretch_zero]
    refine ⟨_,hm.append (blank e d),?_⟩
    intro p
    rw [total_append,total_blank,hM]
    change _ = (d:ℤ)*(revenue e p + total L p)
    rw [mul_add]

lemma Sweep.shrink (h : Sweep s (stretch d w) e L) :
    ∃ M, Sweep s w e M ∧ ∀ p : Price, total L p = d * total M p := by
  induction w using List.reverseRecOn generalizing e L with
  | nil =>
    have h' : Sweep s [] e L := h
    generalize he : ([] : Word) = u at h'
    cases h' <;> simp at he
    exact ⟨_,.start,by simp [total]⟩
  | append_singleton w x ih =>
    rw [stretch_append] at h
    rcases (show x = 0 ∨ x = 1 from by fin_cases x <;> decide) with rfl|rfl
    · rw [stretch_zero] at h
      obtain ⟨N,g,rfl⟩ := h.peel
      obtain ⟨M,t,ht⟩ := ih g
      refine ⟨_,t.zero,?_⟩
      intro p
      rw [total_append,total_blank,ht]
      change _ = (d:ℤ)*(revenue e p + total M p)
      rw [mul_add]
    · rw [stretch_first] at h
      rcases remove_last h with ⟨he,_⟩|⟨_,g,t,he⟩
      · contradiction
      obtain ⟨M,hM,ht⟩ := ih t
      rcases he with rfl|rfl
      · exact ⟨_,hM.first,ht⟩
      · exact ⟨_,hM.second,ht⟩

lemma grow_feasible (d : ℕ) (h : Feasible w) : Feasible (stretch d w) := by
  obtain ⟨k,M,t,pay⟩ := copy h
  obtain ⟨N,g,hN⟩ := t.grow d
  exact g.finish fun p hp => by rw [hN]; exact mul_nonneg (by positivity) (pay p hp)

theorem scale_down (hd : 0 < d)
    (h : Flip (stretch d a) (stretch d b) (stretch d c) (d*n) (d*m)) :
    Flip a b c n m := by
  obtain ⟨x,y,k,L,M,N,hL,hM,hN,hp⟩ := h.test
  obtain ⟨U,hu,tu⟩ := hL.shrink
  obtain ⟨V,hv,tv⟩ := hM.shrink
  obtain ⟨W,hw,tw⟩ := hN.shrink
  apply Trial.realize
  refine ⟨x,y,k,U,V,W,hu,hv,hw,?_⟩
  intro p h
  have g := hp p h
  simp only [total_append,tu,tv,tw,Nat.cast_mul,mul_assoc,← mul_add] at g
  simp only [total_append]
  exact nonneg_of_mul_nonneg_right g (by exact_mod_cast hd : (0:ℤ) < d)

lemma Backwards.grow (d : ℕ) (h : Backwards w) : Backwards (stretch d w) := by
  obtain ⟨a,b,c,rfl,ht⟩ := h
  exact ⟨stretch d a,stretch d b,stretch d c,by rw [stretch_append,stretch_append],
    by simpa only [stretch_append] using grow_feasible d ht⟩

lemma Backwards.cuts (h : Backwards w) : Blocks Feasible w := by
  obtain ⟨a,b,c,rfl,ht⟩ := h
  refine ⟨a,b,c,rfl,Equiv.swap 0 2,?_⟩
  simp only [List.ofFn_succ,List.ofFn_zero]
  change Feasible [c,b,a].flatten
  simpa using ht

lemma Flip.backwards (h : Flip a b c n m) :
    Backwards (a ++ z n ++ b ++ z m ++ c) := by
  obtain ⟨i,j,r,t,rfl,rfl,ht⟩ := h
  refine ⟨a ++ z j,z i ++ b ++ z r,z t ++ c,?_,ht⟩
  rw [Nat.add_comm i j,z_add,z_add]
  simp only [List.append_assoc]

end HalfZero.Flex

namespace HalfZero.Flex

open Finset

lemma last_offer {D : Type} (L : Ledger) (G : D → Label) (hs : Selectable G)
    (ht : ∀ p : Price, cheap p → ∃ j, 0 ≤ total L p + revenue (G j) p) :
    ∃ j, ∀ p, 0 ≤ total L p + revenue (G j) p := by
  let F : (Fin L.length ⊕ Unit) → D → Label := Sum.elim (fun i _ => L.get i) (fun _ => G)
  have he : ∀ i, Selectable (F i) := by
    rintro (i|u)
    · exact Or.inl (fun _ _ => rfl)
    · exact hs
  have eq (p : Price) (c : Fin L.length ⊕ Unit → D) :
      ∑ i, revenue (F i (c i)) p = total L p + revenue (G (c (.inr ()))) p := by
    rw [Fintype.sum_sum_type]
    simp only [F,Sum.elim_inl,Sum.elim_inr,total_fin,Fintype.sum_unique]
  have hp (p : Price) (h : cheap p) :
      ∃ c : Fin L.length ⊕ Unit → D, 0 ≤ ∑ i, revenue (F i (c i)) p := by
    obtain ⟨j,hj⟩ := ht p h
    exact ⟨fun _ => j,by rw [eq]; exact hj⟩
  obtain ⟨c,hc⟩ := choose_once F he hp
  exact ⟨c (.inr ()),fun p => by rw [← eq]; exact hc p⟩

lemma average_three {i j r : ℕ} (ht : 0 < i+j+r) {t x y z : ℤ}
    (h : 0 ≤ (↑(i+j+r : ℕ) : ℤ)*t + i*x + j*y + r*z) :
    0 ≤ t+x ∨ 0 ≤ t+y ∨ 0 ≤ t+z := by
  by_contra! h'
  obtain ⟨hx,hy,hz⟩ := h'
  have hu : (i:ℤ)*(t+x) ≤ i*(-1 : ℤ) := mul_le_mul_of_nonneg_left (by omega) (by positivity)
  have hv : (j:ℤ)*(t+y) ≤ j*(-1 : ℤ) := mul_le_mul_of_nonneg_left (by omega) (by positivity)
  have hw : (r:ℤ)*(t+z) ≤ r*(-1 : ℤ) := mul_le_mul_of_nonneg_left (by omega) (by positivity)
  simp only [mul_add,mul_neg_one,Nat.cast_add,add_mul] at hu hv hw h
  omega

variable {a b c u v w : Word} {n m k d i j r : ℕ}

lemma same_symbol (hd : 0 < d) (he : d = i+j+r)
    (ht : Feasible ((z i ++ stretch d c) ++ z j ++ (stretch d a ++ z r))) :
    Backwards (a ++ [0] ++ c) := by
  obtain ⟨k,Y,g,hg⟩ := copy ht
  simp only [← List.append_assoc] at g
  obtain ⟨_,g₁,rfl⟩ := g.peel
  obtain ⟨x,_,M,g₂,hM,rfl⟩ := g₁.cut
  obtain ⟨_,g₃,rfl⟩ := g₂.peel
  obtain ⟨_,_,L,g₄,hL,rfl⟩ := g₃.cut
  obtain ⟨rfl,rfl⟩ := g₄.just_zeros
  obtain ⟨U,hu,h₁⟩ := hL.shrink
  obtain ⟨V,hv,h₂⟩ := hM.shrink
  let G : Option Bool → Label
    | none => (0,0)
    | some false => x
    | some true => (k,k)
  have pay : ∀ p : Price, cheap p → ∃ t, 0 ≤ total (V ++ U) p + revenue (G t) p := by
    intro p hp
    have e := hg p hp
    simp only [total_append,total_blank,h₁,h₂] at e
    have h' : 0 ≤ (↑(i+j+r : ℕ):ℤ)*total (V ++ U) p + i*revenue (0,0) p
        + j*revenue x p + r*revenue (k,k) p := by
      rw [← he,total_append,mul_add]
      omega
    rcases average_three (by omega) h' with t|t|t
    · exact ⟨none,t⟩
    · exact ⟨some false,t⟩
    · exact ⟨some true,t⟩
  obtain ⟨t,tgood⟩ := last_offer (V ++ U) G (Or.inr ⟨none,rfl⟩) pay
  rcases t with _|(_|_)
  · refine ⟨a,[],[0] ++ c,by simp [List.append_assoc],?_⟩
    rw [List.append_nil]
    apply (((blank (0,0) 1).append hu).append hv).finish
    intro p _
    have := tgood p
    change 0 ≤ total (V ++ U) p + revenue (0,0) p at this
    simpa only [List.append_assoc,total_append,total_blank,Nat.cast_one,one_mul,add_assoc] using this
  · refine ⟨a,[0],c,rfl,?_⟩
    apply (hu.zero.append hv).finish
    intro p _
    have := tgood p
    change 0 ≤ total (V ++ U) p + revenue x p at this
    rw [total_append] at this ⊢
    change 0 ≤ total V p + (revenue x p + total U p)
    omega
  · refine ⟨a ++ [0],[],c,by simp,?_⟩
    rw [List.append_nil,← List.append_assoc]
    apply (hu.append hv).zero.finish
    intro p _
    have := tgood p
    change 0 ≤ total (V ++ U) p + revenue (k,k) p at this
    change 0 ≤ revenue (k,k) p + total (V ++ U) p
    omega

end HalfZero.Flex

namespace HalfZero.Flex

variable {a b c u v w : Word} {n m k d i j r : ℕ}

lemma zero_split (h : z n = a ++ b) : ∃ i j, a = z i ∧ b = z j ∧ n = i+j := by
  have hn := congrArg List.length h
  simp [z,run] at hn
  have ha := congrArg (List.take a.length) h
  have hb := congrArg (List.drop a.length) h
  simp only [List.take_left,z,run,List.take_replicate] at ha
  simp only [List.drop_left,z,run,List.drop_replicate] at hb
  refine ⟨a.length,b.length,?_,?_,hn⟩
  · rw [min_eq_left (show a.length ≤ n from by omega)] at ha
    exact ha.symm
  · rw [show n-a.length = b.length from by omega] at hb
    exact hb.symm

lemma inner_cut (h : stretch d w = a ++ b) :
    ∃ (p q : Word) (e i j : ℕ), e ≤ 1 ∧ w = p ++ z e ++ q ∧
      a = stretch d p ++ z i ∧ b = z j ++ stretch d q ∧ d*e = i+j := by
  induction w generalizing a b with
  | nil =>
    have he : a ++ b = [] := h.symm
    obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp he
    exact ⟨[],[],0,0,0,by decide,rfl,rfl,rfl,rfl⟩
  | cons x w ih =>
    have hh : stretch d [x] ++ stretch d w = a ++ b := by rw [← stretch_append]; exact h
    rcases List.append_eq_append_iff.mp hh with ⟨y,hy,hw⟩|⟨y,hy,hw⟩
    · obtain ⟨p,q,e,i,j,he,hp,hi,hj,hs⟩ := ih hw
      exact ⟨[x] ++ p,q,e,i,j,he,by simp [hp,List.append_assoc],
        by rw [stretch_append,hy,hi,List.append_assoc],hj,hs⟩
    · rcases (show x = 0 ∨ x = 1 from by fin_cases x <;> decide) with rfl|rfl
      · rw [stretch_zero] at hy
        obtain ⟨i,j,rfl,rfl,hij⟩ := zero_split hy
        exact ⟨[],w,1,i,j,by decide,rfl,rfl,hw,by omega⟩
      · rw [stretch_first] at hy
        cases a with
        | nil =>
          exact ⟨[],1::w,0,0,0,by decide,rfl,rfl,h.symm,rfl⟩
        | cons a t =>
          simp only [List.cons_append,List.cons.injEq,List.nil_eq_append_iff] at hy
          obtain ⟨rfl,rfl,rfl⟩ := hy
          exact ⟨[1],w,0,0,0,by decide,rfl,by rw [stretch_first]; rfl,hw,rfl⟩

lemma shrink_feasible (hd : 0 < d) (h : Feasible (stretch d w)) : Feasible w := by
  obtain ⟨k,L,g,hg⟩ := copy h
  obtain ⟨M,t,ht⟩ := g.shrink
  apply t.finish
  intro p hp
  have he := hg p hp
  rw [ht] at he
  exact nonneg_of_mul_nonneg_right he (by exact_mod_cast hd : (0:ℤ) < d)

theorem shrink (hd : 0 < d) (h : Backwards (stretch d w)) : Backwards w := by
  obtain ⟨a,b,c,he,ht⟩ := h
  rw [List.append_assoc] at he
  obtain ⟨p,q,e,i,j,he,hp,ha,hbc,hs⟩ := inner_cut he
  rcases List.append_eq_append_iff.mp hbc.symm with ⟨B,hb,hq⟩|⟨B,hb,hq⟩
  · obtain ⟨u,v,f,r,t,_,hv,hB,hc,hf⟩ := inner_cut hq
    have hg : Flip (stretch d p) (stretch d u) (stretch d v) (d*e) (d*f) := by
      refine ⟨j,i,r,t,by omega,hf,?_⟩
      rw [ha,hb,hB,hc] at ht
      simpa only [List.append_assoc] using ht
    rw [hp,hv]
    simpa only [List.append_assoc] using (scale_down hd hg).backwards
  · obtain ⟨r,t,rfl,rfl,hj⟩ := zero_split hb
    rw [ha,hq] at ht
    rw [hp]
    rcases (show e = 0 ∨ e = 1 from by omega) with rfl|rfl
    · have h₁ : i = 0 := by omega
      have h₂ : r = 0 := by omega
      have h₃ : t = 0 := by omega
      refine ⟨p,[],q,by rfl,?_⟩
      apply shrink_feasible hd
      simpa only [stretch_append,show stretch d [] = [] from rfl,h₁,h₂,h₃,
        show z 0 = [] from rfl,List.append_nil,List.nil_append] using ht
    · exact same_symbol (i:=t) (j:=r) (r:=i) hd (by omega) ht

/-- Uniformly stretching all zero runs by a positive integer preserves
and reflects attainability in the reversed order of the three pieces. -/
theorem homogeneous (w : Word) (d : ℕ) (hd : 0 < d) :
    Backwards (stretch d w) ↔ Backwards w := ⟨shrink hd,Backwards.grow d⟩

end HalfZero.Flex

namespace HalfZero.Flex

open OMA.S_shuffle_square_two_cuts

def SquareBack (w : Word) : Prop :=
  ∃ a b c, w = a ++ b ++ c ∧ IsShuffleSquare (c ++ b ++ a)

lemma double (w : Word) : stretch 2 w = expand w := by
  unfold stretch expand
  congr 1

lemma SquareBack.price {w : Word} (h : SquareBack w) : Backwards w := by
  obtain ⟨a,b,c,he,ht⟩ := h
  exact ⟨a,b,c,he,feasible_of_square ht⟩

/-- After doubling, ordinary shuffle-square cuts may even separate the
two copies of an original zero. They can still be rounded back for H1. -/
theorem unrestricted_cuts (w : Word) : Backwards w ↔ SquareBack (expand w) := by
  constructor
  · rintro ⟨a,b,c,rfl,ht⟩
    exact ⟨expand a,expand b,expand c,by rw [expand_append,expand_append],
      by simpa only [expand_append] using (feasible_iff _).mp ht⟩
  · intro h
    rw [← double] at h
    exact shrink (by decide : 0 < 2) h.price

theorem any_scale (w : Word) :
    Backwards w ↔ ∃ d : ℕ, 0 < d ∧ SquareBack (stretch d w) := by
  constructor
  · exact fun h => ⟨2,by decide,by rw [double]; exact (unrestricted_cuts w).mp h⟩
  · rintro ⟨d,hd,h⟩
    exact shrink hd h.price

end HalfZero.Flex

namespace HalfZero.Flex

lemma price_bounds (x : Label) {p : Price} (h : cheap p) :
    -1 ≤ revenue x p ∧ revenue x p ≤ 1 := by
  unfold revenue
  have ha := h x.1
  have hb := h x.2
  omega

/-- Two distinct placements of one original symbol give an affine
inequality with slope between -2 and 2. A strict minority can be dropped. -/
lemma minority {r t : ℕ} {a u v : ℤ} (hr : r < t) (hu : u-v ≤ 2)
    (h : 0 ≤ (↑(r+t : ℕ):ℤ)*a + r*u + t*v) : 0 ≤ a+v := by
  by_contra! hneg
  have hn : a+v ≤ -1 := by omega
  have ht : (r:ℤ) < t := by omega
  rw [Nat.cast_add] at h
  nlinarith [mul_le_mul_of_nonneg_left hu (Int.natCast_nonneg r),
    mul_le_mul_of_nonneg_left hn (show (0:ℤ) ≤ r+t by omega)]

theorem change_grid {d s m r t : ℕ} (hd : 0 < d) (hs : d%2 = 1 ∨ s%2 = 0)
    (hm : m ≤ 1) (he : d*m = r+t) :
    ∃ i j : ℕ, s*m = i+j ∧ ∀ a u v : ℤ, -2 ≤ u-v → u-v ≤ 2 →
      0 ≤ (d:ℤ)*a + r*u + t*v → 0 ≤ (s:ℤ)*a + i*u + j*v := by
  rcases Nat.eq_zero_or_pos m with rfl|hm'
  · have hr : r = 0 := by omega
    have ht : t = 0 := by omega
    refine ⟨0,0,by simp,?_⟩
    intro a u v _ _ h
    simp only [hr,ht,Nat.cast_zero,zero_mul,_root_.add_zero] at h ⊢
    exact mul_nonneg (Int.natCast_nonneg s)
      (nonneg_of_mul_nonneg_right h (by exact_mod_cast hd : (0:ℤ) < d))
  have hone : m = 1 := by omega
  subst m
  rw [mul_one] at he ⊢
  subst d
  rcases lt_trichotomy r t with hrt|hrt|hrt
  · refine ⟨0,s,by omega,?_⟩
    intro a u v _ h₁ h
    simpa only [mul_add,Nat.cast_zero,zero_mul,_root_.add_zero] using
      mul_nonneg (Int.natCast_nonneg s) (minority hrt h₁ h)
  · subst t
    have hs' : s = s/2+s/2 := by omega
    refine ⟨s/2,s/2,hs',?_⟩
    intro a u v _ _ h
    rw [Nat.cast_add] at h
    have hx : 0 ≤ (r:ℤ)*(2*a+u+v) := by linarith
    have hy := nonneg_of_mul_nonneg_right hx (show (0:ℤ) < r by omega)
    have hz : (s:ℤ) = ↑(s/2 : ℕ)+↑(s/2 : ℕ) := by omega
    rw [hz]
    linarith [mul_nonneg (Int.natCast_nonneg (s/2)) hy]
  · refine ⟨s,0,by omega,?_⟩
    intro a u v h₁ _ h
    rw [Nat.add_comm r t,add_right_comm] at h
    simpa only [mul_add,Nat.cast_zero,zero_mul,_root_.add_zero] using
      mul_nonneg (Int.natCast_nonneg s) (minority hrt (by omega) h)

end HalfZero.Flex

namespace HalfZero.Flex

variable {a b c : Word} {n m r t : ℕ}

/-- The first two pieces are interchanged. The second cut has r copies of
its gap on the left and t on the right. -/
def Front (a b c : Word) (n r t : ℕ) : Prop :=
  ∃ i j : ℕ, n = i+j ∧
    Feasible ((z j ++ b ++ z r) ++ (a ++ z i) ++ (z t ++ c))

def Bill (a b c : Word) (n r t : ℕ) : Prop :=
  ∃ (x y : Label) (k : ℕ) (L M N : Ledger),
    Sweep (0,0) b x L ∧ Sweep x a y M ∧ Sweep y c (k,k) N ∧
    ∀ p, cheap p →
      0 ≤ total (L ++ M ++ N) p + (n:ℤ)*max (revenue y p) (revenue (0,0) p)
          + (r:ℤ)*revenue x p + (t:ℤ)*revenue y p

lemma Front.test (h : Front a b c n r t) : Bill a b c n r t := by
  obtain ⟨i,j,rfl,ht⟩ := h
  obtain ⟨k,Y,g,hg⟩ := copy ht
  simp only [← List.append_assoc] at g
  obtain ⟨y,_,N,g₁,hN,rfl⟩ := g.cut
  obtain ⟨_,g₂,rfl⟩ := g₁.peel
  obtain ⟨_,g₃,rfl⟩ := g₂.peel
  obtain ⟨x,_,M,g₄,hM,rfl⟩ := g₃.cut
  obtain ⟨_,g₅,rfl⟩ := g₄.peel
  obtain ⟨_,_,L,g₆,hL,rfl⟩ := g₅.cut
  obtain ⟨rfl,rfl⟩ := g₆.just_zeros
  refine ⟨x,y,k,L,M,N,hL,hM,hN,?_⟩
  intro p hp
  have ha := hg p hp
  simp only [total_append,total_blank] at ha ⊢
  have hu := taxed i j (revenue y p) (revenue (0,0) p)
  omega

lemma Bill.realize (h : Bill a b c n r t) : Front a b c n r t := by
  obtain ⟨x,y,k,L,M,N,hL,hM,hN,hp⟩ := h
  let W := L ++ M ++ N ++ List.replicate r x ++ List.replicate t y
  have hw : ∀ p, cheap p →
      0 ≤ total W p + (n:ℤ)*max (revenue y p) (revenue (0,0) p)
          + (↑(0:ℕ):ℤ)*max (revenue x p) (revenue (0,0) p) := by
    intro p h
    have hu := hp p h
    simp only [W,total_append,total_blank,Nat.cast_zero,zero_mul] at hu ⊢
    omega
  obtain ⟨i,j,c₀,d₀,hn,h₀,hpay⟩ := split_both W n 0 y x 0 0 hw
  have hc : c₀ = 0 := by omega
  have hd : d₀ = 0 := by omega
  refine ⟨i,j,hn,?_⟩
  have f := ((((blank (0,0) j).append hL).append (blank x r)).append
    (hM.append (blank y i))).append ((blank y t).append hN)
  apply f.finish
  intro p _
  have g := hpay p
  simp only [W,total_append,total_blank,hc,hd,Nat.cast_zero,zero_mul] at g ⊢
  omega

end HalfZero.Flex

namespace HalfZero.Flex

variable {a b c u v w : Word} {d s n m r t : ℕ}

theorem Front.rescale (hd : 0 < d) (hs : d%2 = 1 ∨ s%2 = 0)
    (hm : m ≤ 1) (he : d*m = r+t)
    (h : Front (stretch d a) (stretch d b) (stretch d c) (d*n) r t) :
    ∃ i j : ℕ, s*m = i+j ∧ Front (stretch s a) (stretch s b) (stretch s c) (s*n) i j := by
  obtain ⟨i,j,hij,grid⟩ := change_grid hd hs hm he
  obtain ⟨x,y,k,L,M,N,hL,hM,hN,pay⟩ := h.test
  obtain ⟨U,hu,tu⟩ := hL.shrink
  obtain ⟨V,hv,tv⟩ := hM.shrink
  obtain ⟨W,hw,tw⟩ := hN.shrink
  obtain ⟨L',hL',tL⟩ := hu.grow s
  obtain ⟨M',hM',tM⟩ := hv.grow s
  obtain ⟨N',hN',tN⟩ := hw.grow s
  refine ⟨i,j,hij,Bill.realize ⟨x,y,k,L',M',N',hL',hM',hN',?_⟩⟩
  intro p hp
  have g := pay p hp
  simp only [total_append,tu,tv,tw,tL,tM,tN,Nat.cast_mul,mul_assoc,← mul_add] at g ⊢
  have hx := price_bounds x hp
  have hy := price_bounds y hp
  exact grid _ _ _ (by omega) (by omega) g

def Prefix (w : Word) : Prop :=
  ∃ a b c, w = a ++ b ++ c ∧ Feasible (b ++ a ++ c)

lemma Front.prefix (h : Front a b c n r t) (hm : m = r+t) :
    Prefix (a ++ z n ++ b ++ z m ++ c) := by
  obtain ⟨i,j,rfl,ht⟩ := h
  refine ⟨a ++ z i,z j ++ b ++ z r,z t ++ c,?_,ht⟩
  rw [hm,z_add,z_add]
  simp only [List.append_assoc]

lemma Prefix.grow (s : ℕ) (h : Prefix w) : Prefix (stretch s w) := by
  obtain ⟨a,b,c,rfl,ht⟩ := h
  exact ⟨stretch s a,stretch s b,stretch s c,by rw [stretch_append,stretch_append],
    by simpa only [stretch_append] using grow_feasible s ht⟩

end HalfZero.Flex

namespace HalfZero.Flex

variable {a b c u v w : Word} {d s n m r t : ℕ}

lemma slide (hd : 0 < d) (hs : d%2 = 1 ∨ s%2 = 0)
    (hm : m ≤ 1) (he : d*m = r+t)
    (h : Front (stretch d a) (stretch d b) (stretch d c) (d*n) r t) :
    Prefix (stretch s (a ++ z n ++ b ++ z m ++ c)) := by
  obtain ⟨i,j,hij,g⟩ := h.rescale hd hs hm he
  simp only [stretch_append,stretch_gap]
  exact g.prefix hij

theorem Prefix.rescale (hd : 0 < d) (hs : d%2 = 1 ∨ s%2 = 0)
    (h : Prefix (stretch d w)) : Prefix (stretch s w) := by
  obtain ⟨a,b,c,he,ht⟩ := h
  rw [List.append_assoc] at he
  obtain ⟨p,q,e,i,j,_,hp,ha,hbc,hsum⟩ := inner_cut he
  rcases List.append_eq_append_iff.mp hbc.symm with ⟨B,hb,hq⟩|⟨B,hb,hq⟩
  · obtain ⟨u,v,f,r,t,hf,hv,hB,hc,hft⟩ := inner_cut hq
    have hg : Front (stretch d p) (stretch d u) (stretch d v) (d*e) r t := by
      refine ⟨i,j,hsum,?_⟩
      rw [ha,hb,hB,hc] at ht
      simpa only [List.append_assoc] using ht
    rw [hp,hv]
    simpa only [List.append_assoc] using slide hd hs hf hft hg
  · obtain ⟨r,t,rfl,rfl,hj⟩ := zero_split hb
    rw [ha,hq] at ht
    have hg : Front (stretch d p) (stretch d []) (stretch d q) (d*e) 0 0 := by
      refine ⟨i+t,r,by omega,?_⟩
      rw [z_add]
      simpa only [show stretch d [] = [] from rfl,show z 0 = [] from rfl,
        List.append_nil,List.nil_append,List.append_assoc] using ht
    rw [hp]
    simpa only [show z 0 = [] from rfl,List.append_nil] using
      slide (m:=0) hd hs (by decide) (by simp) hg

lemma stretch_one (w : Word) : stretch 1 w = w := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w x ih =>
    rw [stretch_append,ih]
    rcases (show x = 0 ∨ x = 1 from by fin_cases x <;> decide) with rfl|rfl <;> rfl

lemma stretch_rev (s : ℕ) (w : Word) : stretch s w.reverse = (stretch s w).reverse := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w x ih =>
    rw [List.reverse_append,stretch_append,stretch_append,ih,List.reverse_append]
    rcases (show x = 0 ∨ x = 1 from by fin_cases x <;> decide) with rfl|rfl
    · simp [stretch_zero,rev_z]
    · simp [stretch_first]

end HalfZero.Flex

namespace HalfZero.Flex

variable {w : Word} {d s : ℕ}

lemma six_orders (i j k : Fin 3) (h₁ : i ≠ j) (h₂ : i ≠ k) (h₃ : j ≠ k) :
    (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 0 ∧ j = 2 ∧ k = 1) ∨
    (i = 1 ∧ j = 0 ∧ k = 2) ∨ (i = 1 ∧ j = 2 ∧ k = 0) ∨
    (i = 2 ∧ j = 0 ∧ k = 1) ∨ (i = 2 ∧ j = 1 ∧ k = 0) := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> first | contradiction | decide

lemma classify (w : Word) :
    Blocks Feasible w ↔ Prefix w ∨ Prefix w.reverse ∨ Backwards w := by
  constructor
  · rintro ⟨a,b,c,rfl,σ,h⟩
    simp only [List.ofFn_succ,List.ofFn_zero] at h
    change Feasible [![a,b,c] (σ 0),![a,b,c] (σ 1),![a,b,c] (σ 2)].flatten at h
    have e := six_orders (σ 0) (σ 1) (σ 2) (σ.injective.ne (by decide))
      (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
    rcases e with ⟨x,y,z⟩|⟨x,y,z⟩|⟨x,y,z⟩|⟨x,y,z⟩|⟨x,y,z⟩|⟨x,y,z⟩ <;> rw [x,y,z] at h
    · change Feasible [a,b,c].flatten at h
      exact Or.inl ⟨[],[],a ++ b ++ c,rfl,by simpa using h⟩
    · change Feasible [a,c,b].flatten at h
      refine Or.inr (Or.inl ⟨c.reverse,b.reverse,a.reverse,by simp [List.append_assoc],?_⟩)
      simpa [List.append_assoc] using rev_feasible _ h
    · change Feasible [b,a,c].flatten at h
      exact Or.inl ⟨a,b,c,rfl,by simpa using h⟩
    · change Feasible [b,c,a].flatten at h
      exact Or.inl ⟨a,b ++ c,[],by simp [List.append_assoc],by simpa using h⟩
    · change Feasible [c,a,b].flatten at h
      exact Or.inl ⟨a ++ b,c,[],by simp [List.append_assoc],by simpa using h⟩
    · change Feasible [c,b,a].flatten at h
      exact Or.inr (Or.inr ⟨a,b,c,rfl,by simpa using h⟩)
  · rintro (⟨a,b,c,he,h⟩|⟨a,b,c,he,h⟩|h)
    · exact prefix_cut he h
    · refine ⟨c.reverse,b.reverse,a.reverse,by simpa [List.append_assoc] using congrArg List.reverse he,
        Equiv.swap 1 2,?_⟩
      simp only [List.ofFn_succ,List.ofFn_zero]
      change Feasible [c.reverse,a.reverse,b.reverse].flatten
      simpa [List.append_assoc] using rev_feasible _ h
    · exact h.cuts

theorem rescale (hd : 0 < d) (hs : d%2 = 1 ∨ s%2 = 0)
    (h : Blocks Feasible (stretch d w)) : Blocks Feasible (stretch s w) := by
  rw [classify,← stretch_rev] at h ⊢
  rcases h with g|g|g
  · exact Or.inl (g.rescale hd hs)
  · exact Or.inr (Or.inl (g.rescale hd hs))
  · exact Or.inr (Or.inr ((shrink hd g).grow s))

/-- The cuts in the stretched word are allowed anywhere in the copies. -/
theorem odd_stretch (w : Word) (d : ℕ) (hd : d%2 = 1) :
    Blocks Feasible (stretch d w) ↔ Blocks Feasible w := by
  constructor
  · intro h
    simpa only [stretch_one] using rescale (s:=1) (by omega) (Or.inl hd) h
  · intro h
    exact rescale (d:=1) (by decide) (Or.inl (by decide)) (by rw [stretch_one]; exact h)

theorem even_stretch (w : Word) (d : ℕ) (hd : 0 < d) (he : d%2 = 0) :
    Blocks Feasible (stretch d w) ↔ Blocks Feasible (stretch 2 w) :=
  ⟨rescale hd (Or.inr (by decide)),rescale (by decide) (Or.inr he)⟩

end HalfZero.Flex

namespace HalfZero.Flex

open Finset

/-- Without an equal-rank option, two choices per vertex always suffice. -/
theorem two_choices {V : Type} [Fintype V] (F : V → OptionPair)
    (ht : ∀ p, cheap p → 0 ≤ ∑ i, upper (F i) p) :
    ∃ a b : V → Bool, ∀ p,
      0 ≤ (∑ i, revenue (F i (a i)) p) + ∑ i, revenue (F i (b i)) p := by
  have hh : ∀ p, cheap p → ∃ c : V → Bool, 0 ≤ ∑ i, revenue (F i (c i)) p := by
    intro p hp
    let a := fun i => decide (revenue (F i false) p ≤ revenue (F i true) p)
    have h (i : V) : revenue (F i (a i)) p = upper (F i) p := by
      unfold a upper
      by_cases e : revenue (F i false) p ≤ revenue (F i true) p
      · simp [e]
      · simp [e,max_eq_left (le_of_not_ge e)]
    exact ⟨a,by simp only [h]; exact ht p hp⟩
  obtain ⟨f,hf⟩ := upper_perm F hh
  unfold Can at hf
  choose a b hab using hf
  refine ⟨a,fun i => b (f.symm i),?_⟩
  intro p
  let v (i : V) := revenue (F i (b (f.symm i))) p
  rw [← Equiv.sum_comp f v,← sum_add_distrib]
  apply sum_nonneg
  intro i _
  simp only [v,Equiv.symm_apply_apply,revenue]
  rcases hab i with e|e
  · rw [e]
    omega
  · rw [e]
    omega

theorem pair_lengths (L : Ledger) (n m : ℕ) (x y : Label)
    (ht : ∀ p, cheap p →
      0 ≤ total L p + (n:ℤ)*max (revenue y p) (revenue (0,0) p)
          + (m:ℤ)*max (revenue x p) (revenue y p)) :
    ∃ r t : ℕ, 2*m = r+t ∧ ∀ p,
      0 ≤ 2*(total L p + (n:ℤ)*max (revenue y p) (revenue (0,0) p))
          + (r:ℤ)*revenue x p + (t:ℤ)*revenue y p := by
  let F : ((Fin L.length ⊕ Fin n) ⊕ Fin m) → OptionPair :=
    Sum.elim (Sum.elim (fun i => fixed (L.get i)) (fun _ => either y (0,0)))
      (fun _ => either x y)
  have h : ∀ p, cheap p → 0 ≤ ∑ i, upper (F i) p := by
    intro p hp
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
    simpa only [F,Sum.elim_inl,Sum.elim_inr,upper,fixed,either,Bool.false_eq_true,if_false,
      if_true,max_self,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,total_fin] using ht p hp
  obtain ⟨a,b,hpay⟩ := two_choices F h
  have bound (u : ((Fin L.length ⊕ Fin n) ⊕ Fin m) → Bool) :
      ∃ i j : ℕ, m = i+j ∧ ∀ p : Price,
        (∑ v, revenue (F v (u v)) p) ≤
          total L p + (n:ℤ)*max (revenue y p) (revenue (0,0) p)
            + (i:ℤ)*revenue x p + (j:ℤ)*revenue y p := by
    obtain ⟨i,j,hij,he⟩ := count_choices (n:=m) (fun k => u (.inr k)) x y
    obtain ⟨c,d,hcd,hf⟩ := count_choices (n:=n) (fun k => u (.inl (.inr k))) y (0,0)
    refine ⟨i,j,hij,?_⟩
    intro p
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
    change (∑ i : Fin L.length, revenue (L.get i) p) +
      (∑ i : Fin n, revenue (either y (0,0) (u (.inl (.inr i)))) p) +
      (∑ i : Fin m, revenue (either x y (u (.inr i))) p) ≤ _
    rw [he,hf,total_fin]
    have h' := taxed c d (revenue y p) (revenue (0,0) p)
    rw [← hcd] at h'
    omega
  obtain ⟨r,t,ha,ha'⟩ := bound a
  obtain ⟨u,v,hb,hb'⟩ := bound b
  refine ⟨r+u,t+v,by omega,?_⟩
  intro p
  simp only [Nat.cast_add,add_mul]
  linarith [ha' p,hb' p,hpay p]

end HalfZero.Flex

namespace HalfZero.Flex

/-- Two prices forcing the cut to a single nonintegral half-integer. -/
def Locked (U : Price → ℤ) (x y : Label) (m : ℕ) : Prop :=
  ∃ p q, cheap p ∧ cheap q ∧
    revenue x p = 1 ∧ revenue y p = -1 ∧
    revenue x q = -1 ∧ revenue y q = 1 ∧
    U p + U q = 0 ∧ Odd (U p - m)

def Paid (U : Price → ℤ) (x y : Label) (r t : ℕ) : Prop :=
  ∀ p, cheap p → 0 ≤ U p + (r:ℤ)*revenue x p + (t:ℤ)*revenue y p

variable {U : Price → ℤ} {x y : Label} {r t m : ℕ}

lemma Paid.unlocked (h : Paid U x y r t) (he : m = r+t) : ¬ Locked U x y m := by
  rintro ⟨p,q,hp,hq,h₁,h₂,h₃,h₄,hu,z,hz⟩
  have ha := h p hp
  have hb := h q hq
  rw [h₁,h₂] at ha
  rw [h₃,h₄] at hb
  simp only [mul_neg,mul_one] at ha hb
  omega

lemma round_pair (he : 2*m = r+t) (h : Paid (fun p => 2*U p) x y r t)
    (hu : ¬ Locked U x y m) :
    ∃ i j : ℕ, m = i+j ∧ Paid U x y i j := by
  let i := r/2
  let j := t/2
  by_cases e : r%2 = 0
  · have er : r = 2*i := by unfold i; omega
    have et : t = 2*j := by unfold j; omega
    refine ⟨i,j,by omega,?_⟩
    intro p hp
    have g := h p hp
    rw [er,et,Nat.cast_mul,Nat.cast_mul] at g
    norm_num only [Nat.cast_ofNat] at g
    linarith
  have er : r = i+i+1 := by unfold i; omega
  have et : t = j+j+1 := by unfold j; omega
  by_cases ha : Paid U x y i (j+1)
  · exact ⟨i,j+1,by omega,ha⟩
  by_cases hb : Paid U x y (i+1) j
  · exact ⟨i+1,j,by omega,hb⟩
  exfalso
  apply hu
  unfold Paid at ha hb
  push Not at ha hb
  obtain ⟨p,hp,ha⟩ := ha
  obtain ⟨q,hq,hb⟩ := hb
  have ap := h p hp
  have aq := h q hq
  rw [er,et] at ap aq
  simp only [Nat.cast_add,Nat.cast_one,add_mul,one_mul] at ha hb ap aq
  have ep : revenue x p = 1 ∧ revenue y p = -1 := by
    have := price_bounds x hp
    have := price_bounds y hp
    omega
  have eq : revenue x q = -1 ∧ revenue y q = 1 := by
    have := price_bounds x hq
    have := price_bounds y hq
    omega
  refine ⟨p,q,hp,hq,ep.1,ep.2,eq.1,eq.2,?_⟩
  simp only [ep.1,ep.2,eq.1,eq.2,mul_one,mul_neg] at ha hb ap aq
  exact ⟨by omega, -(i:ℤ)-1,by omega⟩

end HalfZero.Flex

namespace HalfZero.Flex

def baseCost (L : Ledger) (n : ℕ) (y : Label) (p : Price) : ℤ :=
  total L p + (n:ℤ)*max (revenue y p) (revenue (0,0) p)

def Affordable (U : Price → ℤ) (x y : Label) (m : ℕ) : Prop :=
  ∀ p, cheap p → 0 ≤ U p + (m:ℤ)*max (revenue x p) (revenue y p)

theorem integer_test (L : Ledger) (n m : ℕ) (x y : Label) :
    (∃ i j : ℕ, m = i+j ∧ Paid (baseCost L n y) x y i j) ↔
      Affordable (baseCost L n y) x y m ∧ ¬ Locked (baseCost L n y) x y m := by
  constructor
  · rintro ⟨i,j,he,h⟩
    refine ⟨?_,h.unlocked he⟩
    intro p hp
    have e := taxed i j (revenue x p) (revenue y p)
    rw [← he] at e
    have hh := h p hp
    omega
  · rintro ⟨h,g⟩
    obtain ⟨r,t,he,hp⟩ := pair_lengths L n m x y h
    exact round_pair he (fun p _ => hp p) g

/-- The order B,A,C with one cut in each specified run, endpoints allowed. -/
def FrontCuts (a b c : Word) (n m : ℕ) : Prop :=
  ∃ r t : ℕ, m = r+t ∧ Front a b c n r t

def FrontTest (a b c : Word) (n m : ℕ) : Prop :=
  ∃ (x y : Label) (k : ℕ) (L M N : Ledger),
    Sweep (0,0) b x L ∧ Sweep x a y M ∧ Sweep y c (k,k) N ∧
    Affordable (baseCost (L ++ M ++ N) n y) x y m ∧
    ¬ Locked (baseCost (L ++ M ++ N) n y) x y m

/-- Both integer cut amounts have been eliminated. -/
theorem front_test (a b c : Word) (n m : ℕ) :
    FrontCuts a b c n m ↔ FrontTest a b c n m := by
  constructor
  · rintro ⟨r,t,he,h⟩
    obtain ⟨x,y,k,L,M,N,hL,hM,hN,hp⟩ := h.test
    exact ⟨x,y,k,L,M,N,hL,hM,hN,(integer_test _ _ _ _ _).mp ⟨r,t,he,hp⟩⟩
  · rintro ⟨x,y,k,L,M,N,hL,hM,hN,hp⟩
    obtain ⟨r,t,he,h⟩ := (integer_test _ _ _ _ _).mpr hp
    exact ⟨r,t,he,Bill.realize ⟨x,y,k,L,M,N,hL,hM,hN,h⟩⟩

end HalfZero.Flex

namespace HalfZero.Flex

open Boundary

/-- Scaling by two matters when the gaps and a prefix interchange
are prescribed. The original word has eight ones and two zeros. -/
theorem front_obstruction :
    ¬FrontCuts [1,1] [1] [1,1,1,1,1,0] 0 1 ∧
     FrontCuts [1,1] [1] [1,1,1,1,1,0,0] 0 2 := by
  constructor
  · rintro ⟨r,t,h₁,i,j,h₀,h⟩
    have hi : i = 0 := by omega
    have hj : j = 0 := by omega
    subst i j
    let ps : List Price := [row [-1,1,-1,1,0], row [1,-1,1,-1,0]]
    rw [feasible_iff] at h
    rcases (show r = 0 ∧ t = 1 ∨ r = 1 ∧ t = 0 from by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact reject_not_square (g:=[(3,2),(5,2)]) (ps:=ps) (by decide +kernel) h
    · exact reject_not_square (g:=[(1,2),(7,2)]) (ps:=ps) (by decide +kernel) h
  · refine ⟨1,1,rfl,0,0,rfl,feasible_of_square ?_⟩
    rw [square_select]
    refine ⟨fun i => decide (i = 0 ∨ i = 1 ∨ i = 3 ∨ i = 5 ∨ i = 6 ∨ i = 10),?_⟩
    decide +kernel

end HalfZero.Flex

namespace HalfZero.Strips
open Flex

variable {a b c g : List ℕ} {w : Word}

def Good (g : List ℕ) := Blocks Feasible (line g)

lemma end_line (a : List ℕ) (hb : b ≠ []) :
    line (a ++ b) = marks a ++ line b := by
  suffices hh : line (a ++ b) ++ [1] = (marks a ++ line b) ++ [1] from List.append_cancel_right hh
  have h : a ++ b ≠ [] := by simp [hb]
  rw [← marks_line _ h,List.append_assoc,← marks_line _ hb]
  simp [marks]

lemma start_line (ha : a ≠ []) (b : List ℕ) :
    line (a ++ b) = line a ++ afterMarks b := by
  cases a with
  | nil => contradiction
  | cons x a => simp [line,afterMarks]

lemma glue (ha : a ≠ []) (hb : b ≠ []) :
    line (a ++ b) = line a ++ [1] ++ line b := by
  rw [end_line a hb,marks_line a ha]

lemma across (ha : a ≠ []) (b : List ℕ) (hc : c ≠ []) :
    line (a ++ b ++ c) = line a ++ ([1] ++ marks b) ++ line c := by
  rw [end_line _ hc,show marks (a ++ b) = marks a ++ marks b by simp [marks],
    marks_line _ ha,List.append_assoc (line a) [1]]

/-- Move a prefix of the gap list after a second strip. -/
lemma swap_left (hc : c ≠ []) (h : Feasible (line (b ++ a ++ c))) :
    Good (a ++ b ++ c) := by
  unfold Good
  rw [end_line _ hc] at h ⊢
  simp only [marks,List.flatMap_append] at h ⊢
  exact prefix_cut rfl h

lemma swap_right (ha : a ≠ []) (h : Feasible (line (a ++ c ++ b))) :
    Good (a ++ b ++ c) := by
  have aux (b c : List ℕ) :
      line (a ++ b ++ c) = line a ++ afterMarks b ++ afterMarks c := by
    rw [List.append_assoc,start_line ha]
    simp [afterMarks]
  unfold Good
  rw [aux] at h ⊢
  refine ⟨_,_,_,rfl,Equiv.swap 1 2,?_⟩
  simp only [List.ofFn_succ,List.ofFn_zero]
  change Feasible [line a,afterMarks c,afterMarks b].flatten
  simpa using h

/-- All the zeros of the cut gaps go to the ends. -/
lemma swap_outer (ha : a ≠ []) (hc : c ≠ []) (h : Feasible (line (c ++ b ++ a))) :
    Good (a ++ b ++ c) := by
  rw [across hc b ha] at h
  exact Backwards.cuts ⟨_,_,_,across ha b hc,h⟩

lemma turn (h : Feasible (line (b ++ a))) : Good (a ++ b) := by
  by_cases ha : a = []
  · subst a
    simp only [List.append_nil] at h
    exact prefix_cut (a:=[]) (b:=[]) (c:=line b) rfl h
  by_cases hb : b = []
  · subst b
    rw [List.append_nil]
    exact prefix_cut (a:=[]) (b:=[]) (c:=line a) rfl h
  simpa only [List.append_nil] using swap_outer (b:=[]) ha hb (by simpa using h)

lemma rotate (h : Circle g) : Good g := by
  obtain ⟨a,b,rfl,h⟩ := h
  exact turn h

lemma opposite (h : Good g.reverse) : Good g := by
  unfold Good at h ⊢
  rw [← rev_line,classify,List.reverse_reverse] at h
  rw [classify]
  rcases h with h|h|⟨a,b,c,he,h⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · refine Or.inr (Or.inr ⟨c.reverse,b.reverse,a.reverse,?_,?_⟩)
    · simpa [List.append_assoc] using congrArg List.reverse he
    · simpa [List.append_assoc] using rev_feasible _ h

end HalfZero.Strips

namespace HalfZero.Strips
variable {a b c g : List ℕ}

/-- An even number of gaps can be placed at either end of a
successful rotation of the remaining odd number of gaps. -/
def Fits (a : List ℕ) := Feasible (line (a ++ [0])) ∨ Feasible (line (0::a))

lemma put_first (ha : a ≠ []) (hb : b ≠ []) (hf : Fits a) (hc : Circle b) :
    Good (a ++ b) := by
  obtain ⟨x,y,rfl,h⟩ := hc
  change Feasible (line (y ++ x)) at h
  have hn : y ++ x ≠ [] := by simpa [and_comm] using hb
  rcases hf with u|u
  · rw [glue ha (show [0] ≠ [] by decide)] at u
    change Feasible ((line a ++ [1]) ++ []) at u
    rw [List.append_nil] at u
    rw [← List.append_assoc]
    apply swap_right ha
    rw [List.append_assoc,glue ha hn]
    exact join_feasible u h
  · change Feasible (line ([0] ++ a)) at u
    rw [glue (show [0] ≠ [] by decide) ha] at u
    change Feasible ([1] ++ line a) at u
    have hh : Feasible (line ((y ++ x) ++ a)) := by
      rw [glue hn ha,List.append_assoc]
      exact join_feasible h u
    by_cases hy : y = []
    · subst y
      simp only [List.append_nil,List.nil_append] at hh ⊢
      exact turn hh
    rw [← List.append_assoc]
    exact swap_outer ha hy hh

lemma fit_two (a b : ℕ) : Fits [a,b] := by
  rcases le_total b a with h|h
  · exact Or.inl (layout1 a b 0 (by omega))
  · exact Or.inr (layout1 0 a b (by omega))

lemma fit_four (a b c d : ℕ) (h : a ≤ b+c ∨ d ≤ b+c) : Fits [a,b,c,d] := by
  unfold Fits
  by_cases e : d ≤ b+c ∧ b ≤ a+c+d
  · exact Or.inl (layout11 a b c d 0 (by omega) (by omega))
  · exact Or.inr (layout11 0 a b c d (by omega) (by omega))

end HalfZero.Strips

namespace HalfZero.Strips

lemma pk5 (a b c d e f g h i : ℕ) :
    Packet (([1] ++ z a ++ [1] ++ z b ++ [1] ++ z c ++ [1] ++ z d ++ [1]) ++ z e ++
      ([1] ++ z f ++ [1] ++ z g ++ [1] ++ z h ++ [1] ++ z i ++ [1])) (a+b+c+d) e (f+g+h+i) := by
  apply make_packet <;> simp [z,run,List.count_replicate] <;> omega

set_option maxHeartbeats 3400000 in
lemma layout12 (a b c d e f g : ℕ)
    (h0 : f ≤ g)
    (h1 : d+e+f ≤ b+c+g)
    (h2 : d ≤ b+c)
    (h3 : b ≤ a+c+d+e)
    : Feasible (line [a,b,c,d,e,f,g]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk1 b) c (by omega) (by omega)
  have s2 := step s1 (pk2 d e f) g (by omega) (by omega)
  have hs := finish s2 (by omega)
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 3400000 in
lemma layout21 (a b c d e f g : ℕ)
    (h0 : d ≤ e+f)
    (h1 : f ≤ c+d+e+g)
    (h2 : b+c+d ≤ a+e+f)
    (h3 : b ≤ a)
    : Feasible (line [a,b,c,d,e,f,g]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk2 b c d) e (by omega) (by omega)
  have s2 := step s1 (pk1 f) g (by omega) (by omega)
  have hs := finish s2 (by omega)
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 3400000 in
lemma layout211 (a b c d e f g h i : ℕ)
    (h0 : d ≤ e+f)
    (h1 : d+h ≤ e+f+g+i)
    (h2 : h ≤ f+g+i)
    (h3 : f ≤ c+d+e+g+h)
    (h4 : b+c+d ≤ a+e+f)
    (h5 : b+c+d+h ≤ a+e+f+g+i)
    (h6 : b ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk2 b c d) e (by omega) (by omega)
  have s2 := step s1 (pk1 f) g (by omega) (by omega)
  have s3 := step s2 (pk1 h) i (by omega) (by omega)
  have hs := finish s3 (by omega)
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 3400000 in
lemma layout121 (a b c d e f g h i : ℕ)
    (h0 : f ≤ g+h)
    (h1 : h ≤ e+f+g+i)
    (h2 : d+e+f ≤ b+c+g+h)
    (h3 : d ≤ b+c)
    (h4 : b ≤ a+c+d+e)
    (h5 : b+h ≤ a+c+d+e+f+g+i)
    : Feasible (line [a,b,c,d,e,f,g,h,i]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk1 b) c (by omega) (by omega)
  have s2 := step s1 (pk2 d e f) g (by omega) (by omega)
  have s3 := step s2 (pk1 h) i (by omega) (by omega)
  have hs := finish s3 (by omega)
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 3400000 in
lemma layout321 (a b c d e f g h i j k l m : ℕ)
    (h0 : e+f ≤ g+h+i)
    (h1 : e+f+l ≤ g+h+i+j+k+m)
    (h2 : j ≤ k+l)
    (h3 : l ≤ i+j+k+m)
    (h4 : h+i+j ≤ d+e+f+g+k+l)
    (h5 : h ≤ d+e+f+g)
    (h6 : b+c+d+e+f ≤ a+g+h+i)
    (h7 : b+c+d+e+f+l ≤ a+g+h+i+j+k+m)
    (h8 : b+c ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk3 b c d e f) g (by omega) (by omega)
  have s2 := step s1 (pk2 h i j) k (by omega) (by omega)
  have s3 := step s2 (pk1 l) m (by omega) (by omega)
  have hs := finish s3 (by omega)
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 3400000 in
lemma layout52 (a b c d e f g h i j k l m n o : ℕ)
    (h0 : g+h+i+j ≤ k+l+m)
    (h1 : n ≤ o)
    (h2 : l+m+n ≤ f+g+h+i+j+k+o)
    (h3 : l ≤ f+g+h+i+j+k)
    (h4 : b+c+d+e+f+g+h+i+j ≤ a+k+l+m)
    (h5 : b+c+d+e ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk5 b c d e f g h i j) k (by omega) (by omega)
  have s2 := step s1 (pk2 l m n) o (by omega) (by omega)
  have hs := finish s2 (by omega)
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 3400000 in
lemma layout34 (a b c d e f g h i j k l m n o : ℕ)
    (h0 : e+f ≤ g+h+i+j+k)
    (h1 : l+m+n ≤ o)
    (h2 : h+i+j+k+l+m+n ≤ d+e+f+g+o)
    (h3 : h+i+j ≤ d+e+f+g)
    (h4 : b+c+d+e+f ≤ a+g+h+i+j+k)
    (h5 : b+c ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk3 b c d e f) g (by omega) (by omega)
  have s2 := step s1 (pk4 h i j k l m n) o (by omega) (by omega)
  have hs := finish s2 (by omega)
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 3400000 in
lemma layout133 (a b c d e f g h i j k l m n o : ℕ)
    (h0 : g+h ≤ i+j+k+l)
    (h1 : m+n ≤ o)
    (h2 : j+k+l+m+n ≤ f+g+h+i+o)
    (h3 : j+k ≤ f+g+h+i)
    (h4 : d+e+f+g+h ≤ b+c+i+j+k+l)
    (h5 : d+e ≤ b+c)
    (h6 : b ≤ a+c+d+e+f)
    (h7 : b+j+k+l+m+n ≤ a+c+d+e+f+g+h+i+o)
    (h8 : b+j+k ≤ a+c+d+e+f+g+h+i)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk1 b) c (by omega) (by omega)
  have s2 := step s1 (pk3 d e f g h) i (by omega) (by omega)
  have s3 := step s2 (pk3 j k l m n) o (by omega) (by omega)
  have hs := finish s3 (by omega)
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 3400000 in
lemma layout331 (a b c d e f g h i j k l m n o : ℕ)
    (h0 : e+f ≤ g+h+i+j)
    (h1 : e+f+n ≤ g+h+i+j+k+l+m+o)
    (h2 : k+l ≤ m+n)
    (h3 : n ≤ j+k+l+m+o)
    (h4 : h+i+j+k+l ≤ d+e+f+g+m+n)
    (h5 : h+i ≤ d+e+f+g)
    (h6 : b+c+d+e+f ≤ a+g+h+i+j)
    (h7 : b+c+d+e+f+n ≤ a+g+h+i+j+k+l+m+o)
    (h8 : b+c ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk3 b c d e f) g (by omega) (by omega)
  have s2 := step s1 (pk3 h i j k l) m (by omega) (by omega)
  have s3 := step s2 (pk1 n) o (by omega) (by omega)
  have hs := finish s3 (by omega)
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 3400000 in
lemma layout1231 (a b c d e f g h i j k l m n o : ℕ)
    (h0 : f ≤ g+h+i+j)
    (h1 : f+n ≤ g+h+i+j+k+l+m+o)
    (h2 : k+l ≤ m+n)
    (h3 : n ≤ j+k+l+m+o)
    (h4 : h+i+j+k+l ≤ e+f+g+m+n)
    (h5 : h+i ≤ e+f+g)
    (h6 : d+e+f ≤ b+c+g+h+i+j)
    (h7 : d+e+f+n ≤ b+c+g+h+i+j+k+l+m+o)
    (h8 : d ≤ b+c)
    (h9 : b ≤ a+c+d+e)
    (h10 : b+h+i+j+k+l ≤ a+c+d+e+f+g+m+n)
    (h11 : b+h+i ≤ a+c+d+e+f+g)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk1 b) c (by omega) (by omega)
  have s2 := step s1 (pk2 d e f) g (by omega) (by omega)
  have s3 := step s2 (pk3 h i j k l) m (by omega) (by omega)
  have s4 := step s3 (pk1 n) o (by omega) (by omega)
  have hs := finish s4 (by omega)
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 3400000 in
lemma layout13111 (a b c d e f g h i j k l m n o : ℕ)
    (h0 : g+h ≤ i+j)
    (h1 : g+h+l ≤ i+j+k+m+n)
    (h2 : n ≤ l+m+o)
    (h3 : l ≤ j+k+m+n)
    (h4 : j ≤ f+g+h+i+k+l)
    (h5 : j+n ≤ f+g+h+i+k+l+m+o)
    (h6 : d+e+f+g+h ≤ b+c+i+j)
    (h7 : d+e+f+g+h+l ≤ b+c+i+j+k+m+n)
    (h8 : d+e ≤ b+c)
    (h9 : b ≤ a+c+d+e+f)
    (h10 : b+j ≤ a+c+d+e+f+g+h+i+k+l)
    (h11 : b+j+n ≤ a+c+d+e+f+g+h+i+k+l+m+o)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk1 b) c (by omega) (by omega)
  have s2 := step s1 (pk3 d e f g h) i (by omega) (by omega)
  have s3 := step s2 (pk1 j) k (by omega) (by omega)
  have s4 := step s3 (pk1 l) m (by omega) (by omega)
  have s5 := step s4 (pk1 n) o (by omega) (by omega)
  have hs := finish s5 (by omega)
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 3400000 in
lemma layout11131 (a b c d e f g h i j k l m n o : ℕ)
    (h0 : k+l ≤ m+n)
    (h1 : n ≤ j+k+l+m+o)
    (h2 : h+i+j+k+l ≤ f+g+m+n)
    (h3 : h+i ≤ f+g)
    (h4 : f ≤ d+e+g+h+i+j)
    (h5 : f+n ≤ d+e+g+h+i+j+k+l+m+o)
    (h6 : d ≤ b+c+e+f)
    (h7 : d+h+i+j+k+l ≤ b+c+e+f+g+m+n)
    (h8 : d+h+i ≤ b+c+e+f+g)
    (h9 : b ≤ a+c+d)
    (h10 : b+f ≤ a+c+d+e+g+h+i+j)
    (h11 : b+f+n ≤ a+c+d+e+g+h+i+j+k+l+m+o)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk1 b) c (by omega) (by omega)
  have s2 := step s1 (pk1 d) e (by omega) (by omega)
  have s3 := step s2 (pk1 f) g (by omega) (by omega)
  have s4 := step s3 (pk3 h i j k l) m (by omega) (by omega)
  have s5 := step s4 (pk1 n) o (by omega) (by omega)
  have hs := finish s5 (by omega)
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 3400000 in
lemma layout111121 (a b c d e f g h i j k l m n o : ℕ)
    (h0 : l ≤ m+n)
    (h1 : n ≤ k+l+m+o)
    (h2 : j+k+l ≤ h+i+m+n)
    (h3 : j ≤ h+i)
    (h4 : h ≤ f+g+i+j+k)
    (h5 : h+n ≤ f+g+i+j+k+l+m+o)
    (h6 : f ≤ d+e+g+h)
    (h7 : f+j+k+l ≤ d+e+g+h+i+m+n)
    (h8 : f+j ≤ d+e+g+h+i)
    (h9 : d ≤ b+c+e+f)
    (h10 : d+h ≤ b+c+e+f+g+i+j+k)
    (h11 : d+h+n ≤ b+c+e+f+g+i+j+k+l+m+o)
    (h12 : b ≤ a+c+d)
    (h13 : b+f ≤ a+c+d+e+g+h)
    (h14 : b+f+j+k+l ≤ a+c+d+e+g+h+i+m+n)
    (h15 : b+f+j ≤ a+c+d+e+g+h+i)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk1 b) c (by omega) (by omega)
  have s2 := step s1 (pk1 d) e (by omega) (by omega)
  have s3 := step s2 (pk1 f) g (by omega) (by omega)
  have s4 := step s3 (pk1 h) i (by omega) (by omega)
  have s5 := step s4 (pk2 j k l) m (by omega) (by omega)
  have s6 := step s5 (pk1 n) o (by omega) (by omega)
  have hs := finish s6 (by omega)
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 3400000 in
lemma layout1111111 (a b c d e f g h i j k l m n o : ℕ)
    (h0 : n ≤ l+m+o)
    (h1 : l ≤ j+k+m+n)
    (h2 : j ≤ h+i+k+l)
    (h3 : j+n ≤ h+i+k+l+m+o)
    (h4 : h ≤ f+g+i+j)
    (h5 : h+l ≤ f+g+i+j+k+m+n)
    (h6 : f ≤ d+e+g+h)
    (h7 : f+j ≤ d+e+g+h+i+k+l)
    (h8 : f+j+n ≤ d+e+g+h+i+k+l+m+o)
    (h9 : d ≤ b+c+e+f)
    (h10 : d+h ≤ b+c+e+f+g+i+j)
    (h11 : d+h+l ≤ b+c+e+f+g+i+j+k+m+n)
    (h12 : b ≤ a+c+d)
    (h13 : b+f ≤ a+c+d+e+g+h)
    (h14 : b+f+j ≤ a+c+d+e+g+h+i+k+l)
    (h15 : b+f+j+n ≤ a+c+d+e+g+h+i+k+l+m+o)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk1 b) c (by omega) (by omega)
  have s2 := step s1 (pk1 d) e (by omega) (by omega)
  have s3 := step s2 (pk1 f) g (by omega) (by omega)
  have s4 := step s3 (pk1 h) i (by omega) (by omega)
  have s5 := step s4 (pk1 j) k (by omega) (by omega)
  have s6 := step s5 (pk1 l) m (by omega) (by omega)
  have s7 := step s6 (pk1 n) o (by omega) (by omega)
  have hs := finish s7 (by omega)
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

end HalfZero.Strips

namespace HalfZero.Strips

def Near (a b c d e f : ℕ) := b+c ≤ a ∧ b+c+e+f ≤ d

def Far (a b c d e f : ℕ) := b+c ≤ d ∧ b+c+d ≤ a ∧ c+d+e ≤ f

/-- If neither of the first two even strips can be set aside, the
six gaps satisfy one of two systems of inequalities. -/
lemma first_six (a b c d e f : ℕ) (s : List ℕ) (hs : s.length = 9)
    (h : ¬Good (a::b::c::d::e::f::s)) :
    Near a b c d e f ∨ Far a b c d e f := by
  have h₄ : ¬(a ≤ b+c ∨ d ≤ b+c) := by
    intro ht
    apply h
    exact put_first (a:=[a,b,c,d]) (b:=e::f::s) (by simp) (by simp)
      (fit_four a b c d ht) (length11 _ (by simp [hs]))
  have h₆ : ¬Fits [a,b,c,d,e,f] := fun ht =>
    h (put_first (a:=[a,b,c,d,e,f]) (b:=s) (by simp)
      (by intro he; simp [he] at hs) ht (length9 s hs))
  by_cases hn : b+c+e+f ≤ d
  · exact Or.inl ⟨by omega,hn⟩
  by_cases hx : f ≤ d+e
  · exact (h₆ (Or.inl (layout111 a b c d e f 0
      (by omega) (by omega) (by omega) (by omega)))).elim
  by_cases hy : f ≤ c+d+e
  · exact (h₆ (Or.inl (layout21 a b c d e f 0
      (by omega) (by omega) (by omega) (by omega)))).elim
  by_cases hz : a ≤ b+c+d
  · exact (h₆ (Or.inr (layout12 0 a b c d e f
      (by omega) (by omega) (by omega) (by omega)))).elim
  exact Or.inr ⟨by omega,by omega,by omega⟩

end HalfZero.Strips

namespace HalfZero.Strips

set_option maxHeartbeats 5600000 in
lemma near_near (a b c d e f g h i j k l m n o : ℕ)
    (hx : Near a b c d e f) (hy : Near o n m l k j)
    (_h : l+b+c+e+f ≤ d+n+m+k+j)
    : Good [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o] := by
  obtain ⟨_x₁,_x₂⟩ := hx
  obtain ⟨_y₁,_y₂⟩ := hy
  by_cases h0 : i ≤ g+h+j+k
  · by_cases h1 : g ≤ e+f+h+i
    · refine swap_right (a:=[a,b]) (b:=[c,d,e,f,g,h,i,j,k,l]) (c:=[m,n,o]) (by simp) ?_
      apply layout1111111 a b m n o c d e f g h i j k l <;> omega
    · by_cases h2 : b+c+d+e+f ≤ a+g+h
      · refine put_first (a:=[a,b,c,d,e,f,g,h]) (b:=[i,j,k,l,m,n,o]) (by simp) (by simp) ?_ (length7 _ rfl)
        apply Or.inl
        apply layout31 a b c d e f g h 0 <;> omega
      · by_cases h3 : c+d+e ≤ a+b+f+g
        · refine put_first (a:=[a,b,c,d,e,f,g,h]) (b:=[i,j,k,l,m,n,o]) (by simp) (by simp) ?_ (length7 _ rfl)
          apply Or.inr
          apply layout121 0 a b c d e f g h <;> omega
        · by_cases h4 : a+b+c+h+i ≤ d+f+g+j+k+l
          · by_cases h5 : j+k+l+m+n ≤ a+b+c+d+o
            · by_cases h6 : j+k ≤ a+b+c+d
              · refine swap_left (a:=[a,b,c,d]) (b:=[e,f,g,h,i]) (c:=[j,k,l,m,n,o]) (by simp) ?_
                apply layout133 e f g h i a b c d j k l m n o <;> omega
              · refine swap_left (a:=[a,b,c,d]) (b:=[e,f,g,h,i,j,k]) (c:=[l,m,n,o]) (by simp) ?_
                apply layout133 e f g h i j k a b c d l m n o <;> omega
            · by_cases h6 : a+b+c+h+i ≤ d+e+g+o
              · by_cases h7 : o ≤ a+g+h+i+m+n
                · refine swap_outer (a:=[a,b,c,d,e,f]) (b:=[g,h,i]) (c:=[j,k,l,m,n,o]) (by simp) (by simp) ?_
                  apply layout11131 j k l m n o g h i a b c d e f <;> omega
                · refine swap_outer (a:=[a,b,c,d,e,f]) (b:=[g,h,i,j,k,l]) (c:=[m,n,o]) (by simp) (by simp) ?_
                  apply layout1111111 m n o g h i j k l a b c d e f <;> omega
              · refine swap_right (a:=[a]) (b:=[b,c,d,e,f]) (c:=[g,h,i,j,k,l,m,n,o]) (by simp) ?_
                apply layout1231 a g h i j k l m n o b c d e f <;> omega
          · refine swap_left (a:=[a,b,c,d]) (b:=[e,f,g,h,i,j]) (c:=[k,l,m,n,o]) (by simp) ?_
            apply layout133 e f g h i j a b c d k l m n o <;> omega
  · by_cases h1 : j+k+l+m+n ≤ h+i+o
    · apply opposite
      refine put_first (a:=[o,n,m,l,k,j,i,h]) (b:=[g,f,e,d,c,b,a]) (by simp) (by simp) ?_ (length7 _ rfl)
      apply Or.inl
      apply layout31 o n m l k j i h 0 <;> omega
    · by_cases h2 : k+l+m ≤ i+j+n+o
      · apply opposite
        refine put_first (a:=[o,n,m,l,k,j,i,h]) (b:=[g,f,e,d,c,b,a]) (by simp) (by simp) ?_ (length7 _ rfl)
        apply Or.inr
        apply layout121 0 o n m l k j i h <;> omega
      · by_cases h3 : g+h+m+n+o ≤ a+i+k+l
        · by_cases h4 : a ≤ b+c+g+h+i+o
          · refine swap_outer (a:=[a,b,c,d,e,f]) (b:=[g,h,i]) (c:=[j,k,l,m,n,o]) (by simp) (by simp) ?_
            apply layout13111 j k l m n o g h i a b c d e f <;> omega
          · by_cases h5 : b+c+m+n+o ≤ d+e+i+j+k+l
            · refine swap_right (a:=[a]) (b:=[b,c,d,e,f]) (c:=[g,h,i,j,k,l,m,n,o]) (by simp) ?_
              apply layout331 a g h i j k l m n o b c d e f <;> omega
            · refine swap_right (a:=[a,b]) (b:=[c,d]) (c:=[e,f,g,h,i,j,k,l,m,n,o]) (by simp) ?_
              apply layout52 a b e f g h i j k l m n o c d <;> omega
        · refine swap_right (a:=[a,b]) (b:=[c,d,e,f]) (c:=[g,h,i,j,k,l,m,n,o]) (by simp) ?_
          apply layout111121 a b g h i j k l m n o c d e f <;> omega

end HalfZero.Strips

namespace HalfZero.Strips

set_option maxHeartbeats 5600000 in
lemma near_far (a b c d e f g h i j k l m n o : ℕ)
    (hx : Near a b c d e f) (hy : Far o n m l k j)
    : Good [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o] := by
  obtain ⟨_x₁,_x₂⟩ := hx
  obtain ⟨_y₁,_y₂,_y₃⟩ := hy
  by_cases h0 : j ≤ h+i+k+l+m
  · by_cases h1 : h+l ≤ i+j+k
    · by_cases h2 : h ≤ i+j
      · apply opposite
        refine put_first (a:=[o,n,m,l,k,j,i,h]) (b:=[g,f,e,d,c,b,a]) (by simp) (by simp) ?_ (length7 _ rfl)
        apply Or.inl
        apply layout211 o n m l k j i h 0 <;> omega
      · by_cases h3 : h ≤ b+g+i+j
        · refine swap_right (a:=[a,b]) (b:=[c,d,e,f]) (c:=[g,h,i,j,k,l,m,n,o]) (by simp) ?_
          apply layout1111111 a b g h i j k l m n o c d e f <;> omega
        · refine swap_right (a:=[a,b]) (b:=[c,d,e,f,g,h,i,j]) (c:=[k,l,m,n,o]) (by simp) ?_
          apply layout1111111 a b k l m n o c d e f g h i j <;> omega
    · by_cases h2 : g ≤ e+f+h+i
      · refine swap_right (a:=[a,b]) (b:=[c,d,e,f,g,h,i,j,k,l]) (c:=[m,n,o]) (by simp) ?_
        apply layout1111111 a b m n o c d e f g h i j k l <;> omega
      · apply opposite
        refine put_first (a:=[o,n,m,l,k,j,i,h,g,f]) (b:=[e,d,c,b,a]) (by simp) (by simp) ?_ (length5 _ rfl)
        apply Or.inl
        apply layout11111 o n m l k j i h g f 0 <;> omega
  · by_cases h1 : e+f+g+h+i ≤ c+d+j+k
    · refine swap_right (a:=[a,b]) (b:=[c,d,e,f,g,h,i,j,k,l]) (c:=[m,n,o]) (by simp) ?_
      apply layout11131 a b m n o c d e f g h i j k l <;> omega
    · by_cases h2 : f+g+h ≤ d+e+i+j+k+l
      · apply opposite
        refine put_first (a:=[o,n,m,l,k,j,i,h,g,f,e,d]) (b:=[c,b,a]) (by simp) (by simp) ?_ (length3 _ rfl)
        apply Or.inl
        apply layout321 o n m l k j i h g f e d 0 <;> omega
      · by_cases h3 : b+c+d+e+f ≤ a+g+h
        · by_cases h4 : e+f ≤ g+h
          · by_cases h5 : h ≤ d+e+f+g
            · refine put_first (a:=[a,b,c,d,e,f,g,h]) (b:=[i,j,k,l,m,n,o]) (by simp) (by simp) ?_ (length7 _ rfl)
              apply Or.inl
              apply layout31 a b c d e f g h 0 <;> omega
            · refine swap_right (a:=[a,b]) (b:=[c,d,e,f,g,h,i,j,k,l]) (c:=[m,n,o]) (by simp) ?_
              apply layout1111111 a b m n o c d e f g h i j k l <;> omega
          · refine swap_left (a:=[a,b,c]) (b:=[d,e,f,g,h,i]) (c:=[j,k,l,m,n,o]) (by simp) ?_
            apply layout34 d e f g h i a b c j k l m n o <;> omega
        · by_cases h4 : a ≤ b+c+d
          · refine put_first (a:=[a,b,c,d,e,f,g,h]) (b:=[i,j,k,l,m,n,o]) (by simp) (by simp) ?_ (length7 _ rfl)
            apply Or.inr
            apply layout121 0 a b c d e f g h <;> omega
          · refine swap_left (a:=[a,b,c]) (b:=[d,e,f,g,h,i]) (c:=[j,k,l,m,n,o]) (by simp) ?_
            apply layout34 d e f g h i a b c j k l m n o <;> omega

end HalfZero.Strips

namespace HalfZero.Strips

set_option maxHeartbeats 5600000 in
lemma far_far (a b c d e f g h i j k l m n o : ℕ)
    (hx : Far a b c d e f) (hy : Far o n m l k j)
    (_h : l+b+c ≤ d+n+m)
    : Good [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o] := by
  obtain ⟨_x₁,_x₂,_x₃⟩ := hx
  obtain ⟨_y₁,_y₂,_y₃⟩ := hy
  by_cases h0 : f ≤ c+d+e+g+h
  · by_cases h1 : d+h ≤ e+f+g
    · by_cases h2 : h ≤ f+g
      · refine put_first (a:=[a,b,c,d,e,f,g,h]) (b:=[i,j,k,l,m,n,o]) (by simp) (by simp) ?_ (length7 _ rfl)
        apply Or.inl
        apply layout211 a b c d e f g h 0 <;> omega
      · by_cases h3 : i ≤ g+h+j+k
        · refine swap_left (a:=[a]) (b:=[b,c,d,e,f,g,h,i,j,k]) (c:=[l,m,n,o]) (by simp) ?_
          apply layout1111111 b c d e f g h i j k a l m n o <;> omega
        · apply opposite
          refine put_first (a:=[o,n,m,l,k,j,i,h]) (b:=[g,f,e,d,c,b,a]) (by simp) (by simp) ?_ (length7 _ rfl)
          apply Or.inl
          apply layout31 o n m l k j i h 0 <;> omega
    · by_cases h2 : i ≤ g+h+j+k
      · refine swap_left (a:=[a]) (b:=[b,c,d,e,f,g,h,i,j,k]) (c:=[l,m,n,o]) (by simp) ?_
        apply layout1111111 b c d e f g h i j k a l m n o <;> omega
      · apply opposite
        refine put_first (a:=[o,n,m,l,k,j,i,h]) (b:=[g,f,e,d,c,b,a]) (by simp) (by simp) ?_ (length7 _ rfl)
        apply Or.inl
        apply layout31 o n m l k j i h 0 <;> omega
  · by_cases h1 : i ≤ g+h+j+k
    · refine swap_left (a:=[a]) (b:=[b,c,d,e,f,g,h,i,j,k]) (c:=[l,m,n,o]) (by simp) ?_
      apply layout1111111 b c d e f g h i j k a l m n o <;> omega
    · apply opposite
      refine put_first (a:=[o,n,m,l,k,j,i,h]) (b:=[g,f,e,d,c,b,a]) (by simp) (by simp) ?_ (length7 _ rfl)
      apply Or.inl
      apply layout31 o n m l k j i h 0 <;> omega

end HalfZero.Strips

namespace HalfZero.Strips

theorem fifteen (a b c d e f g h i j k l m n o : ℕ) :
    Good [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o] := by
  by_contra ht
  have ha := first_six a b c d e f [g,h,i,j,k,l,m,n,o] rfl ht
  have hrev : ¬Good [o,n,m,l,k,j,i,h,g,f,e,d,c,b,a] := fun t => ht (opposite t)
  have hb := first_six o n m l k j [i,h,g,f,e,d,c,b,a] rfl hrev
  rcases ha with ha|ha <;> rcases hb with hb|hb
  · rcases le_total (l+b+c+e+f) (d+n+m+k+j) with h₁|h₁
    · exact ht (near_near _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha hb h₁)
    · exact hrev (near_near _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb ha h₁)
  · exact ht (near_far _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha hb)
  · exact hrev (near_far _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb ha)
  · rcases le_total (l+b+c) (d+n+m) with h₁|h₁
    · exact ht (far_far _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha hb h₁)
    · exact hrev (far_far _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb ha h₁)

lemma length15 (s : List ℕ) (h : s.length = 15) : Good s := by
  rcases s with _|⟨a,s⟩
  · simp at h
  rcases s with _|⟨b,s⟩
  · simp at h
  rcases s with _|⟨c,s⟩
  · simp at h
  rcases s with _|⟨d,s⟩
  · simp at h
  rcases s with _|⟨e,s⟩
  · simp at h
  rcases s with _|⟨f,s⟩
  · simp at h
  rcases s with _|⟨g,s⟩
  · simp at h
  rcases s with _|⟨h,s⟩
  · simp at h
  rcases s with _|⟨i,s⟩
  · simp at h
  rcases s with _|⟨j,s⟩
  · simp at h
  rcases s with _|⟨k,s⟩
  · simp at h
  rcases s with _|⟨l,s⟩
  · simp at h
  rcases s with _|⟨m,s⟩
  · simp at h
  rcases s with _|⟨n,s⟩
  · simp at h
  rcases s with _|⟨o,s⟩
  · simp at h
  simp at h
  subst s
  exact fifteen _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

lemma via_line {w : Word} {n : ℕ} (h : w.count 1 = n)
    (ht : ∀ s : List ℕ, s.length = n+1 → Good s) : Blocks Feasible w := by
  obtain ⟨g,t,hg,hl⟩ := to_marks w
  have hn : (g ++ [t]).length = n+1 := by simp [hl,h]
  have v := ht _ hn
  unfold Good at v
  rw [end_line g (by simp)] at v
  rw [hg]
  simpa only [line,afterMarks,List.flatMap_nil,List.append_nil] using v

end HalfZero.Strips

namespace HalfZero

/-- Two original cuts suffice for the price test with at most fourteen
ones. Any number of zeros is permitted. -/
theorem h1_fourteen (w : Word) (he : Even (w.count 1)) (h : w.count 1 ≤ 14) :
    Blocks Feasible w := by
  by_cases hn : w.count 1 ≤ 12
  · exact h1_twelve w he hn
  · obtain ⟨r,hr⟩ := he
    exact Strips.via_line (n:=14) (by omega) Strips.length15

end HalfZero
