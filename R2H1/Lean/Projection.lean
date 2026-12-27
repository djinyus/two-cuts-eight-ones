import Sixteen

namespace HalfZero.Projection
open Flex OMA.S_shuffle_square_two_cuts

variable {a b d n : ℕ} {u v w : Word}

/-- Round a count to the nearest multiple of the dilation, in units of
that dilation. A tie cannot occur at an odd dilation. -/
def shrinkRank (d x : ℕ) := (x+d/2)/d

lemma shrink_mono (d : ℕ) : Monotone (shrinkRank d) :=
  fun _ _ h => Nat.div_le_div_right (Nat.add_le_add_right h _)

/-- The two rounded ranks still sum to the original rank. -/
lemma sum_rank (hd : d%2 = 1) (h : a+b = d*n) :
    shrinkRank d a + shrinkRank d b = n := by
  have hp : 0 < d := by omega
  have r := Nat.mod_add_div (a+d/2) d
  have s := Nat.mod_add_div (b+d/2) d
  have u := Nat.mod_lt (a+d/2) hp
  have v := Nat.mod_lt (b+d/2) hp
  have z : d/2+d/2+1 = d := by omega
  unfold shrinkRank
  apply le_antisymm
  · by_contra! hlt
    have e := Nat.mul_le_mul_left d hlt
    rw [Nat.mul_succ,Nat.mul_add d ((a+d/2)/d) _] at e
    omega
  · by_contra! hlt
    have e := Nat.mul_le_mul_left d hlt
    rw [Nat.mul_succ,Nat.mul_add d ((a+d/2)/d) _] at e
    omega

/-- Apply a change of cumulative zero rank to a strand with initial
rank s. Other letters are copied in their existing order. -/
def project (f : ℕ → ℕ) (s : ℕ) : Word → Word
  | [] => []
  | x :: w => if x = 0 then z (f (s+1)-f s) ++ project f (s+1) w
      else x :: project f s w

lemma project_run {f : ℕ → ℕ} (hm : Monotone f) (s k : ℕ) (w : Word) :
    project f s (z k ++ w) = z (f (s+k)-f s) ++ project f (s+k) w := by
  induction k generalizing s with
  | zero => simp [z,run]
  | succ k ih =>
    rw [show z (k+1) = 0::z k from List.replicate_succ,List.cons_append,
      project,if_pos rfl,ih,← List.append_assoc,← z_add]
    have h := hm (show s ≤ s+1 by omega)
    have h' := hm (show s+1 ≤ s+1+k by omega)
    rw [show s+k.succ = s+1+k by omega,
      show f (s+1)-f s + (f (s+1+k)-f (s+1)) = f (s+1+k)-f s by omega]

lemma agree (hd : d%2 = 1) {i j : ℕ} (h : a+b = d*n) (hij : d = i+j) :
    (shrinkRank d (a+i)-shrinkRank d a) +
    (shrinkRank d (b+j)-shrinkRank d b) = 1 := by
  have h₀ := sum_rank hd h
  have h₁ := sum_rank (a:=a+i) (b:=b+j) (n:=n+1) hd (by rw [Nat.mul_succ]; omega)
  have h₂ := shrink_mono d (show a ≤ a+i by omega)
  have h₃ := shrink_mono d (show b ≤ b+j by omega)
  omega

lemma take_one {i j : ℕ} (h : i+j=1) (t : Mix u v w) :
    Mix (z i ++ u) (z j ++ v) (0::w) := by
  rcases (show i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .right t
  · exact .left t

lemma recover (hd : d%2 = 1) (h : a+b = d*n) (t : Mix u v (stretch d w)) :
    Mix (project (shrinkRank d) a u) (project (shrinkRank d) b v) w := by
  induction w generalizing a b n u v with
  | nil =>
    change Mix u v [] at t
    cases t
    exact .nil
  | cons x w ih =>
    fin_cases x
    · change Mix u v (z d ++ stretch d w) at t
      obtain ⟨i,j,u',v',hij,rfl,rfl,ht⟩ := split_run (a:=0) (n:=d) t
      change Mix (project (shrinkRank d) a (z i ++ u')) (project (shrinkRank d) b (z j ++ v')) (0::w)
      rw [project_run (shrink_mono _),project_run (shrink_mono _)]
      refine take_one (agree hd h hij) (ih (n:=n+1) ?_ ht)
      rw [Nat.mul_succ]
      omega
    · change Mix u v (1 :: stretch d w) at t
      cases t with
      | left ht =>
        simp only [project,one_ne_zero,if_false]
        exact .left (ih h ht)
      | right ht =>
        simp only [project,one_ne_zero,if_false]
        exact .right (ih h ht)

lemma substitute (f : Bit → Word) (t : Mix u v w) :
    Mix (u.flatMap f) (v.flatMap f) (w.flatMap f) := by
  induction t with
  | nil => exact .nil
  | @left a _ _ _ _ ih => exact (one_side (f a)).app ih
  | @right a _ _ _ _ ih => exact (one_side (f a)).flip.app ih

lemma square_map (f : Bit → Word) (t : IsShuffleSquare w) :
    IsShuffleSquare (w.flatMap f) := by
  obtain ⟨_,h⟩ := square_mix t
  exact (substitute f h).square

theorem odd_square (w : Word) (hd : d%2 = 1) :
    IsShuffleSquare (stretch d w) ↔ IsShuffleSquare w := by
  constructor
  · intro h
    obtain ⟨_,t⟩ := square_mix h
    exact (recover hd (show 0+0 = d*0 by simp) t).square
  · exact square_map (fun x => if x = 0 then z d else [1])

end HalfZero.Projection

namespace HalfZero.Projection
open Flex OMA.S_shuffle_square_two_cuts

variable {x y d : ℕ} {u v w : Word}

lemma stretch_mul (x y : ℕ) (w : Word) :
    stretch x (stretch y w) = stretch (x*y) w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [show a::w = [a] ++ w by rfl,stretch_append,stretch_append,stretch_append,ih]
    fin_cases a
    · change stretch x (stretch y [0]) ++ _ = stretch (x*y) [0] ++ _
      rw [stretch_zero,stretch_zero,stretch_gap]
    · rfl

theorem even_square (w : Word) (hp : 0 < d) (hd : d%2 = 0) :
    IsShuffleSquare (stretch d w) ↔ Feasible w := by
  have e : d = 2*(d/2) := by omega
  have eq : stretch d w = expand (stretch (d/2) w) := by
    rw [← double,stretch_mul]
    exact congrArg (fun k => stretch k w) e
  rw [eq,← feasible_iff]
  exact ⟨shrink_feasible (by omega),grow_feasible _⟩

lemma exchange (w : Word) : IsShuffleSquare (w.map complement) ↔ IsShuffleSquare w := by
  have hh (t : Word) (h : IsShuffleSquare t) : IsShuffleSquare (t.map complement) := by
    have e : t.map complement = t.flatMap (fun x => [complement x]) := by
      clear h
      induction t with
      | nil => rfl
      | cons x t ih =>
        simp only [List.map_cons,List.flatMap_cons,List.singleton_append]
        exact congrArg _ ih
    rw [e]
    exact square_map _ h
  exact ⟨fun h => invert w ▸ hh _ h,hh _⟩

/-- Dilation of the two kinds of symbols by independent factors. -/
def inflate (x y : ℕ) (w : Word) :=
  w.flatMap (fun a => if a = 0 then z x else run 1 y)

lemma exchange_run (a : Bit) (n : ℕ) :
    (run a n).map complement = run (complement a) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show run a (n+1) = a::run a n from List.replicate_succ,List.map_cons,ih]
    rfl

lemma exchange_order (x y : ℕ) (w : Word) :
    (inflate x y w).map complement = inflate y x (w.map complement) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    unfold inflate at *
    rw [List.map_cons,List.flatMap_cons,List.flatMap_cons,List.map_append,ih]
    fin_cases a
    · exact congrArg (· ++ inflate y x (w.map complement)) (exchange_run 0 x)
    · exact congrArg (· ++ inflate y x (w.map complement)) (exchange_run 1 y)

lemma grow_zeros (x y : ℕ) (w : Word) :
    stretch x (inflate 1 y w) = inflate x y w := by
  have hz (n : ℕ) : stretch x (run 1 n) = run 1 n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [run_add,stretch_append,ih]
      rfl
  induction w with
  | nil => rfl
  | cons a w ih =>
    unfold inflate at *
    rw [List.flatMap_cons,List.flatMap_cons,stretch_append,ih]
    fin_cases a
    · exact congrArg (· ++ inflate x y w) (stretch_zero x)
    · exact congrArg (· ++ inflate x y w) (hz y)

lemma inflate_one (x : ℕ) (w : Word) : inflate x 1 w = stretch x w := rfl

lemma remove_ones (x : ℕ) (w : Word) (hy : y%2 = 1) :
    IsShuffleSquare (inflate x y w) ↔ IsShuffleSquare (stretch x w) := by
  rw [← exchange,exchange_order,← grow_zeros,odd_square _ hy,← exchange_order,
    exchange,inflate_one]

lemma mixed (w : Word) (hx : 0 < x) (ex : x%2 = 0) (hy : y%2 = 1) :
    IsShuffleSquare (inflate x y w) ↔ Feasible w :=
  (remove_ones x w hy).trans (even_square w hx ex)

lemma duplicate (x y : ℕ) (w : Word) :
    Mix (inflate x y w) (inflate x y w) (inflate (x+x) (y+y) w) := by
  have same (a : Bit) (d : ℕ) : Mix (run a d) (run a d) (run a (d+d)) := by
    rw [run_add]
    simpa using (one_side (run a d)).app (one_side (run a d)).flip
  induction w with
  | nil => exact .nil
  | cons a w ih =>
    fin_cases a
    · exact (same 0 x).app ih
    · exact (same 1 y).app ih

/-- For a fixed word, only the parities of the two positive factors
matter. The mixed cases are the two price tests. -/
theorem parity_table (w : Word) (hx : 0 < x) (hy : 0 < y) :
    IsShuffleSquare (inflate x y w) ↔
      if x%2 = 0 then (if y%2 = 0 then True else Feasible w)
      else (if y%2 = 0 then Feasible (w.map complement) else IsShuffleSquare w) := by
  by_cases ex : x%2 = 0
  · rw [if_pos ex]
    by_cases ey : y%2 = 0
    · rw [if_pos ey,iff_true]
      have h := (duplicate (x/2) (y/2) w).square
      rw [show x/2+x/2=x by omega,show y/2+y/2=y by omega] at h
      exact h
    · rw [if_neg ey]
      exact mixed _ hx ex (by omega)
  · rw [if_neg ex]
    by_cases ey : y%2 = 0
    · rw [if_pos ey,← exchange,exchange_order]
      exact mixed _ hy ey (by omega)
    · rw [if_neg ey,remove_ones _ _ (by omega)]
      exact odd_square _ (by omega)

end HalfZero.Projection

namespace HalfZero.Projection
open Flex OMA.S_shuffle_square_two_cuts OMA.R_shuffle_square_two_cuts_R2

variable {x y : ℕ} {a b c w : Word}

lemma inflate_append (x y : ℕ) (u v : Word) :
    inflate x y (u++v) = inflate x y u ++ inflate x y v := by
  simp [inflate]

lemma double_after (x y : ℕ) (w : Word) :
    expand (inflate x y w) = inflate (2*x) y w := by
  rw [← double,← grow_zeros x y,stretch_mul,grow_zeros]

theorem test_table (w : Word) (hx : 0 < x) (hy : 0 < y) :
    Feasible (inflate x y w) ↔ y%2 = 0 ∨ Feasible w := by
  rw [feasible_iff,double_after,parity_table w (by omega) hy,
    if_pos (show (2*x)%2 = 0 by omega)]
  by_cases h : y%2 = 0 <;> simp [h]

lemma through_blocks {P Q : Word → Prop} (f : Word → Word)
    (hf : ∀ a b, f (a++b) = f a ++ f b)
    (h : Blocks P w) (t : ∀ u, P u → Q (f u)) : Blocks Q (f w) := by
  obtain ⟨a,b,c,rfl,σ,hp⟩ := h
  refine ⟨f a,f b,f c,by rw [hf,hf],σ,?_⟩
  have he (i : Fin 3) : f (![a,b,c] i) = ![f a,f b,f c] i := by
    fin_cases i <;> rfl
  have hh := t _ hp
  simp only [List.ofFn_succ,List.ofFn_zero,List.flatten_cons,List.flatten_nil,
    List.append_nil] at hh ⊢
  simp only [hf,he] at hh
  exact hh

theorem increase (h : Blocks Feasible w) (hx : 0 < x) (hy : 0 < y) :
    Blocks Feasible (inflate x y w) :=
  through_blocks (inflate x y) (inflate_append x y) h
    (fun u hu => (test_table u hx hy).mpr (Or.inr hu))

/-- The even-dilation corollary yields an actual shuffle square. -/
theorem square_cuts (h : Blocks Feasible w) (hx : 0 < x) (ex : x%2 = 0)
    (hy : 0 < y) : Blocks IsShuffleSquare (inflate x y w) := by
  refine through_blocks (inflate x y) (inflate_append x y) h ?_
  intro u hu
  rw [parity_table u hx hy,if_pos ex]
  split <;> trivial

theorem original_grid (w : Word) (hx : 0 < x) (ex : x%2 = 0) (hy : y%2 = 1) :
    Blocks (fun u => IsShuffleSquare (inflate x y u)) w ↔ Blocks Feasible w := by
  have e : (fun u => IsShuffleSquare (inflate x y u)) = Feasible :=
    funext (fun u => propext (mixed u hx ex hy))
  rw [e]

/-- Every mixed choice of factors gives an equivalent two-cut target
when the cuts are made before the dilation. -/
theorem alternative (hx : 0 < x) (ex : x%2 = 0) (hy : y%2 = 1) :
    H1 ↔ ∀ w : Word, (∀ d, Even (w.count d)) →
      Blocks (fun u => IsShuffleSquare (inflate x y u)) w := by
  simp only [original_grid _ hx ex hy]
  rfl

end HalfZero.Projection

namespace HalfZero.Projection
open OMA.S_shuffle_square_two_cuts

/-- Both counts can be arbitrarily large. For example, each of the
ones in the base word may be replaced by the same odd number of ones. -/
theorem family (w : Word) (h : Even (w.count 1)) (hn : w.count 1 ≤ 16)
    (x y : ℕ) (hx : 0 < x) (hy : 0 < y) : Blocks Feasible (inflate x y w) :=
  increase (h1_sixteen w h hn) hx hy

/-- When zeros are repeated an even number of times, the same cuts
give a genuine shuffle square. -/
theorem square_family (w : Word) (h : Even (w.count 1)) (hn : w.count 1 ≤ 16)
    (x y : ℕ) (hx : 0 < x) (hy : 0 < y) (ex : x%2 = 0) :
    Blocks IsShuffleSquare (inflate x y w) :=
  square_cuts (h1_sixteen w h hn) hx ex hy

end HalfZero.Projection
