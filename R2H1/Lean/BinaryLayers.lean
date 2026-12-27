import UniformGaps

/-! # Binary layers that work for every marking

Number the 2n+1 gaps from 0 to 2n. We place one extra zero, or none,
in each gap. Ask when this addition has nonnegative revenue for every
balanced marking and every unit price. The marking is now universal.
-/

namespace HalfZero.Masks
open Finset Flex Pad

abbrev Weights := ℕ → ℕ
abbrev Curve := ℕ → Label

structure Path (n : ℕ) (T : Curve) : Prop where
  start : T 0 = (0,0)
  step : ∀ i < 2*n, T (i+1) = ((T i).1+1,(T i).2) ∨ T (i+1) = ((T i).1,(T i).2+1)
  finish : T (2*n) = (n,n)

def Safe (n : ℕ) (g : Weights) :=
  ∀ T, Path n T → ∀ p : Price, (∀ i, -1 ≤ p i ∧ p i ≤ 1) →
    0 ≤ ∑ i ∈ range (2*n+1), (g i : ℤ) * revenue (T i) p

def Bits (n : ℕ) (g : Weights) := ∀ i ≤ 2*n, g i ≤ 1

def Dense (n : ℕ) (g : Weights) := 2*n ≤ ∑ i ∈ range (2*n+1), g i

def Edges (n : ℕ) (g : Weights) :=
  g 1 + g 2 ≤ g 0 ∧ g (2*n-1) + g (2*n-2) ≤ g (2*n) ∧
  ∀ i, 3 ≤ i → i+3 ≤ 2*n → g i = 0

def shift (g : Weights) : Weights := fun i => g (i+2)

variable {n : ℕ} {T : Curve} {g : Weights} {p : Price}

lemma Path.le (h : Path n T) (i j : ℕ) (hi : i ≤ j) (hj : j ≤ 2*n) :
    (T i).1 ≤ (T j).1 ∧ (T i).2 ≤ (T j).2 := by
  induction j,hi using Nat.le_induction with
  | base => exact ⟨le_rfl,le_rfl⟩
  | succ j hs ih =>
    obtain ⟨a,b⟩ := ih (by omega)
    rcases h.step j (by omega) with he|he <;> rw [he] <;> dsimp <;> omega

lemma Path.cost (h : Path n T) (p : Price) (i : ℕ) (hi : i ≤ 2*n) :
    Controls (0,0) (T i) p
      ((∑ j ∈ range i, revenue (T j) p) - balance (T i) p) := by
  induction i with
  | zero =>
    rw [h.start]
    simp only [balance,range_zero,sum_empty,sub_zero]
    refine ⟨le_rfl,?_⟩
    intro t a b
    constructor
    · intro k _ hk
      rw [Nat.eq_zero_of_le_zero hk,zero_add]
      exact a
    · intro k _ hk
      rw [Nat.eq_zero_of_le_zero hk,zero_add]
      exact b
  | succ i ih =>
    have u := ih (by omega)
    rw [sum_range_succ]
    rcases h.step i (by omega) with e|e
    · rw [e]
      apply u.red.weaken
      simp only [balance,sum_range_succ]
      omega
    · rw [e]
      apply u.blue.weaken
      simp only [balance,sum_range_succ]
      omega

lemma Path.full (h : Path n T) (p : Price) :
    let S := ∑ i ∈ range (2*n+1), revenue (T i) p
    0 ≤ S ∧ ∀ i ≤ 2*n, revenue (T i) p ≤ S := by
  dsimp only
  have hc := h.cost p (2*n) le_rfl
  have hb : balance (n,n) p = 0 := by simp [balance]
  rw [h.finish,hb,sub_zero] at hc
  obtain ⟨hn,hb'⟩ := margin hc
  rw [sum_range_succ,h.finish]
  refine ⟨hn,?_⟩
  intro i hi
  have ht := h.le i (2*n) hi le_rfl
  rw [h.finish] at ht
  exact max_le (hb' _ ht.1).2 (by have := (hb' _ ht.2).1; omega)

/-- One missing gap is harmless, independently of the marking. -/
theorem Dense.safe (hd : Dense n g) (hm : Bits n g) : Safe n g := by
  intro T h p _
  let f i := revenue (T i) p
  let S := ∑ i ∈ range (2*n+1), f i
  have hp : 0 ≤ S ∧ ∀ i ≤ 2*n, f i ≤ S := h.full p
  have hsum : (2*n : ℤ) ≤ ∑ i ∈ range (2*n+1), (g i : ℤ) := by
    unfold Dense at hd
    exact_mod_cast hd
  have hw : (∑ i ∈ range (2*n+1), (f i - (g i : ℤ)*f i)) ≤
      ∑ i ∈ range (2*n+1), (1-(g i : ℤ))*S := by
    apply sum_le_sum
    intro i hi
    have hu : i ≤ 2*n := Nat.le_of_lt_succ (mem_range.mp hi)
    rw [show f i - (g i : ℤ)*f i = (1-(g i : ℤ))*f i by rw [sub_mul,one_mul]]
    exact mul_le_mul_of_nonneg_left (hp.2 i hu) (by have := hm i hu; omega)
  rw [sum_sub_distrib,← sum_mul,sum_sub_distrib] at hw
  have htop : (∑ _i ∈ range (2*n+1), (1:ℤ)) - (∑ i ∈ range (2*n+1), (g i : ℤ)) ≤ 1 := by
    simp only [sum_const,card_range,nsmul_eq_mul,mul_one]
    omega
  have he := hw.trans (mul_le_mul_of_nonneg_right htop hp.1)
  rw [one_mul] at he
  change S - _ ≤ S at he
  change 0 ≤ ∑ i ∈ range (2*n+1), (g i : ℤ)*f i
  omega

end HalfZero.Masks

namespace HalfZero.Masks
open Finset Flex

variable {n : ℕ} {T : Curve} {g : Weights}

lemma end_payment {a b c : ℕ} {x y z : ℤ} (hg : b+c ≤ a)
    (hx : 0 ≤ x) (hy : -x ≤ y) (hz : -x ≤ z) :
    0 ≤ (a:ℤ)*x + (b:ℤ)*y + (c:ℤ)*z := by
  have he : (b:ℤ)*x + (c:ℤ)*x ≤ (a:ℤ)*x := by
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by omega) hx
  have hb := mul_le_mul_of_nonneg_left hy (Int.natCast_nonneg b)
  have hc := mul_le_mul_of_nonneg_left hz (Int.natCast_nonneg c)
  rw [mul_neg] at hb hc
  omega

lemma sum_six (f : ℕ → ℤ) (N : ℕ) (hn : 6 ≤ N)
    (hf : ∀ i, 3 ≤ i → i+3 ≤ N → f i = 0) :
    ∑ i ∈ range (N+1), f i =
      f 0 + f 1 + f 2 + f N + f (N-1) + f (N-2) := by
  have hz : (∑ i ∈ range (N-5), f (3+i)) = 0 := by
    apply sum_eq_zero
    intro i hi
    have := mem_range.mp hi
    exact hf _ (by omega) (by omega)
  have h₃ : (∑ i ∈ range 3, f i) = f 0 + f 1 + f 2 := by simp [sum_range_succ]
  have h₄ : (∑ i ∈ range (N-2), f i) = f 0 + f 1 + f 2 := by
    rw [show N-2 = 3+(N-5) by omega,sum_range_add,h₃,hz,Int.add_zero]
  rw [show N+1 = N-2+1+1+1 by omega,sum_range_succ,sum_range_succ,sum_range_succ,
    h₄,show N-2+1+1 = N by omega,show N-2+1 = N-1 by omega]
  omega

/-- Two marks after the start or before the end, one rank still
equals the corresponding endpoint rank or the two ranks agree. -/
theorem Edges.safe (he : Edges n g) (hn : 3 ≤ n) : Safe n g := by
  intro T h p _
  rw [sum_six (fun i => (g i : ℤ)*revenue (T i) p) (2*n) (by omega) (by
    intro i hi hj
    rw [he.2.2 i hi hj,Nat.cast_zero,zero_mul])]
  have hs : 0 ≤ (g 0 : ℤ)*revenue (T 0) p + (g 1 : ℤ)*revenue (T 1) p +
      (g 2 : ℤ)*revenue (T 2) p := by
    apply end_payment he.1
    · rw [h.start]; dsimp [revenue]; omega
    · rcases h.step 0 (by omega) with H|H <;> rw [H,h.start] <;> dsimp [revenue] <;> omega
    · rcases h.step 1 (by omega) with H|H <;> rw [H] <;>
        rcases h.step 0 (by omega) with K|K <;> rw [K,h.start] <;> dsimp [revenue] <;> omega
  have ht : 0 ≤ (g (2*n) : ℤ)*revenue (T (2*n)) p +
      (g (2*n-1) : ℤ)*revenue (T (2*n-1)) p + (g (2*n-2) : ℤ)*revenue (T (2*n-2)) p := by
    have a := h.step (2*n-1) (by omega)
    rw [show 2*n-1+1 = 2*n by omega,h.finish] at a
    have b := h.step (2*n-2) (by omega)
    rw [show 2*n-2+1 = 2*n-1 by omega] at b
    rw [h.finish]
    apply end_payment he.2.1
    · dsimp [revenue]; omega
    · have hq : (T (2*n-1)).1 = n ∨ (T (2*n-1)).2 = n := by
        rcases a with h|h
        · exact Or.inr (congrArg Prod.snd h).symm
        · exact Or.inl (congrArg Prod.fst h).symm
      rcases hq with h|h <;> dsimp [revenue] <;> rw [h] <;> omega
    · have hq : (T (2*n-2)).1 = n ∨ (T (2*n-2)).2 = n ∨
          (T (2*n-2)).1 = (T (2*n-2)).2 := by
        rcases b with u|u <;> rw [u] at a <;> simp only [Prod.mk.injEq] at a <;> omega
      rcases hq with h|h|h <;> dsimp [revenue] <;> rw [h] <;> omega
  omega

end HalfZero.Masks

namespace HalfZero.Masks
open Finset Flex

variable {n : ℕ} {T : Curve} {g : Weights}

/-- Suppress the charge of a new final pair by choosing its order. -/
theorem Safe.left (hs : Safe (n+1) g) : Safe n g := by
  intro T h p hp
  let q : Price := fun i => if i ≤ n then p i else 0
  let z : Label := if 0 ≤ p n then (n+1,n) else (n,n+1)
  let F : Curve := fun i => if i ≤ 2*n then T i else
    if i = 2*n+1 then z else (n+1,n+1)
  have he (i) (hi : i ≤ 2*n) : F i = T i := if_pos hi
  have ha : F (2*n+1) = z := by simp [F]
  have hb : F (2*n+2) = (n+1,n+1) := by
    simp [F,show ¬ 2*n+2 ≤ 2*n by omega]
  have ht : Path (n+1) F := by
    refine ⟨(he 0 (Nat.zero_le _)).trans h.start,?_,by rw [show 2*(n+1) = 2*n+2 by omega,hb]⟩
    intro i hi
    rcases lt_trichotomy i (2*n) with hl|rfl|hr
    · rw [he i (by omega),he (i+1) (by omega)]
      exact h.step i hl
    · rw [he (2*n) le_rfl,h.finish,ha]
      unfold z
      split <;> simp
    · rw [show i = 2*n+1 by omega,hb,ha]
      unfold z
      split <;> simp
  have hh := hs _ ht q (by intro i; unfold q; split; exact hp i; decide)
  have hf : revenue (F (2*n+1)) q = 0 := by
    rw [ha]
    unfold z
    split <;> simp [revenue,q] <;> omega
  have hg : revenue (F (2*n+2)) q = 0 := by rw [hb]; simp [revenue,q]
  rw [show 2*(n+1)+1 = 2*n+1+1+1 by omega,sum_range_succ,sum_range_succ,hf,hg,
    mul_zero,mul_zero,Int.add_zero,Int.add_zero] at hh
  refine hh.trans_eq (sum_congr rfl ?_)
  intro i hi
  have hj : i ≤ 2*n := Nat.le_of_lt_succ (mem_range.mp hi)
  have hc := h.le i (2*n) hj le_rfl
  rw [h.finish] at hc
  rw [he _ hj]
  dsimp only [revenue,q]
  rw [if_pos hc.1,if_pos hc.2]

/-- At the first two new steps the old price list starts at index one. -/
theorem Safe.right (hs : Safe (n+1) g) : Safe n (shift g) := by
  intro T h p hp
  let q : Price := fun i => if i = 0 then 0 else p (i-1)
  let z : Label := if 0 ≤ p 0 then (0,1) else (1,0)
  let F : Curve := fun i => if i = 0 then (0,0) else
    if i = 1 then z else ((T (i-2)).1+1,(T (i-2)).2+1)
  have he (i) : F (i+2) = ((T i).1+1,(T i).2+1) := by simp [F]
  have ha : F 0 = (0,0) := by rfl
  have hb : F 1 = z := by rfl
  have ht : Path (n+1) F := by
    refine ⟨ha,?_,by rw [show 2*(n+1) = 2*n+2 by omega,he,h.finish]⟩
    rintro (_|_|i) hi
    · rw [ha,hb]
      unfold z
      split <;> simp
    · rw [show 1+1 = 0+2 from rfl,he,h.start,hb]
      unfold z
      split <;> simp
    · change F (i+1+2) = ((F (i+2)).1+1,(F (i+2)).2) ∨
        F (i+1+2) = ((F (i+2)).1,(F (i+2)).2+1)
      rw [he,he]
      rcases h.step i (by omega) with u|u <;> rw [u] <;> simp
  have hh := hs _ ht q (by intro i; unfold q; split; decide; exact hp _)
  have hf : revenue (F 1) q = 0 := by
    rw [hb]
    unfold z
    split <;> simp [revenue,q] <;> omega
  have hg : revenue (F 0) q = 0 := by rw [ha]; simp [revenue,q]
  rw [show 2*(n+1)+1 = 2+(2*n+1) by omega,sum_range_add,
    sum_range_succ _ 1, sum_range_succ _ 0] at hh
  simp only [hf,hg,range_zero,sum_empty,mul_zero,zero_add] at hh
  refine hh.trans_eq (sum_congr rfl ?_)
  intro i _
  rw [Nat.add_comm 2,he]
  simp [revenue,q,shift]

end HalfZero.Masks

namespace HalfZero.Masks
open Flex Finset

def peak (n : ℕ) : Curve := fun i => (min i n,i-n)

lemma peak_path (n : ℕ) : Path n (peak n) := by
  constructor
  · simp [peak]
  · intro i hi
    by_cases h : i < n
    · left; simp only [peak,Prod.mk.injEq]; omega
    · right; simp only [peak,Prod.mk.injEq]; omega
  · simp only [peak,Prod.mk.injEq]; omega

variable {g : Weights}

/- Eight tests on consecutive windows suffice at twelve marks. -/
lemma column0 (h : Safe 3 g) :
    g 2 + g 3 + g 4 ≤ g 0 + g 1 + g 5 + g 6 := by
  let p : Price := fun i =>
    if i = 0 then 1 else if i = 1 then 1 else if i = 2 then -1 else if i = 3 then -1 else 0
  have he := h _ (peak_path _) p (by
    intro i
    unfold p
    split_ifs <;> decide)
  norm_num [Finset.sum_range_succ,peak,revenue,p] at he
  omega

lemma column1 (h : Safe 2 g) :
    g 2 + g 3 ≤ g 0 + g 1 + g 4 := by
  let p : Price := fun i =>
    if i = 0 then 1 else if i = 1 then 1 else if i = 2 then -1 else 0
  have he := h _ (peak_path _) p (by
    intro i
    unfold p
    split_ifs <;> decide)
  norm_num [Finset.sum_range_succ,peak,revenue,p] at he
  omega

lemma column2 (h : Safe 4 g) :
    g 1 + g 2 + g 3 + g 4 ≤ g 0 + g 5 + g 6 + g 7 + g 8 := by
  let p : Price := fun i =>
    if i = 0 then 1 else if i = 1 then -1 else if i = 2 then -1 else if i = 3 then -1 else if i = 4 then -1 else 0
  have he := h _ (peak_path _) p (by
    intro i
    unfold p
    split_ifs <;> decide)
  norm_num [Finset.sum_range_succ,peak,revenue,p] at he
  omega

lemma column3 (h : Safe 2 g) :
    g 1 ≤ g 0 + g 3 := by
  let p : Price := fun i =>
    if i = 0 then 1 else if i = 1 then -1 else if i = 2 then 0 else 0
  have he := h _ (peak_path _) p (by
    intro i
    unfold p
    split_ifs <;> decide)
  norm_num [Finset.sum_range_succ,peak,revenue,p] at he
  omega

lemma column4 (h : Safe 5 g) :
    g 2 + g 4 + g 5 + g 6 + g 8 ≤ g 0 + g 1 + g 3 + g 7 + g 9 + g 10 := by
  let p : Price := fun i =>
    if i = 0 then 1 else if i = 1 then 1 else if i = 2 then -1 else if i = 3 then 1 else if i = 4 then -1 else if i = 5 then -1 else 0
  have he := h _ (peak_path _) p (by
    intro i
    unfold p
    split_ifs <;> decide)
  norm_num [Finset.sum_range_succ,peak,revenue,p] at he
  omega

lemma column5 (h : Safe 3 g) :
    g 1 + g 2 + g 3 ≤ g 0 + g 4 + g 5 + g 6 := by
  let p : Price := fun i =>
    if i = 0 then 1 else if i = 1 then -1 else if i = 2 then -1 else if i = 3 then -1 else 0
  have he := h _ (peak_path _) p (by
    intro i
    unfold p
    split_ifs <;> decide)
  norm_num [Finset.sum_range_succ,peak,revenue,p] at he
  omega

lemma column6 (h : Safe 6 g) :
    g 2 + g 5 + g 6 + g 7 + g 9 + g 10 ≤ g 0 + g 1 + g 3 + g 4 + g 8 + g 11 + g 12 := by
  let p : Price := fun i =>
    if i = 0 then 1 else if i = 1 then 1 else if i = 2 then -1 else if i = 3 then 1 else if i = 4 then 1 else if i = 5 then -1 else if i = 6 then -1 else 0
  have he := h _ (peak_path _) p (by
    intro i
    unfold p
    split_ifs <;> decide)
  norm_num [Finset.sum_range_succ,peak,revenue,p] at he
  omega

lemma column7 (h : Safe 4 g) :
    g 4 + g 5 + g 6 + g 7 ≤ g 0 + g 1 + g 2 + g 3 + g 8 := by
  let p : Price := fun i =>
    if i = 0 then 1 else if i = 1 then 1 else if i = 2 then 1 else if i = 3 then 1 else if i = 4 then -1 else 0
  have he := h _ (peak_path _) p (by
    intro i
    unfold p
    split_ifs <;> decide)
  norm_num [Finset.sum_range_succ,peak,revenue,p] at he
  omega

end HalfZero.Masks

namespace HalfZero.Masks
open Finset
variable {g : Weights}

lemma either {a : ℕ} (h : a ≤ 1) : a = 0 ∨ a = 1 := by omega

lemma edgeSix (h : g 1 + g 2 ≤ g 0 ∧ g 11 + g 10 ≤ g 12 ∧
    g 3 + g 4 + g 5 + g 6 + g 7 + g 8 + g 9 = 0) : Edges 6 g := by
  refine ⟨h.1,h.2.1,?_⟩
  intro i hi hj
  have he : i ≤ 9 := by omega
  interval_cases i <;> omega

lemma denseSix (h : 12 ≤ g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 +
    g 7 + g 8 + g 9 + g 10 + g 11 + g 12) : Dense 6 g := by
  unfold Dense
  norm_num [Finset.sum_range_succ]
  exact h

/- The branches use only individual bit values and the eight inequalities
from the peak paths. Columns may start at any even gap. -/
set_option maxHeartbeats 6000000 in
theorem six (h : Safe 6 g) (b : Bits 6 g) : Dense 6 g ∨ Edges 6 g := by
  have b0 := b 0 (by decide)
  have b1 := b 1 (by decide)
  have b2 := b 2 (by decide)
  have b3 := b 3 (by decide)
  have b4 := b 4 (by decide)
  have b5 := b 5 (by decide)
  have b6 := b 6 (by decide)
  have b7 := b 7 (by decide)
  have b8 := b 8 (by decide)
  have b9 := b 9 (by decide)
  have b10 := b 10 (by decide)
  have b11 := b 11 (by decide)
  have b12 := b 12 (by decide)
  have c0_0 : g 2 + g 3 + g 4 ≤ g 0 + g 1 + g 5 + g 6 := column0 h.left.left.left
  have c0_2 : g 4 + g 5 + g 6 ≤ g 2 + g 3 + g 7 + g 8 := column0 h.right.left.left
  have c0_4 : g 6 + g 7 + g 8 ≤ g 4 + g 5 + g 9 + g 10 := column0 h.right.right.left
  have c0_6 : g 8 + g 9 + g 10 ≤ g 6 + g 7 + g 11 + g 12 := column0 h.right.right.right
  have c1_0 : g 2 + g 3 ≤ g 0 + g 1 + g 4 := column1 h.left.left.left.left
  have c1_2 : g 4 + g 5 ≤ g 2 + g 3 + g 6 := column1 h.right.left.left.left
  have c1_4 : g 6 + g 7 ≤ g 4 + g 5 + g 8 := column1 h.right.right.left.left
  have c1_6 : g 8 + g 9 ≤ g 6 + g 7 + g 10 := column1 h.right.right.right.left
  have c1_8 : g 10 + g 11 ≤ g 8 + g 9 + g 12 := column1 h.right.right.right.right
  have c2_0 : g 1 + g 2 + g 3 + g 4 ≤ g 0 + g 5 + g 6 + g 7 + g 8 := column2 h.left.left
  have c2_2 : g 3 + g 4 + g 5 + g 6 ≤ g 2 + g 7 + g 8 + g 9 + g 10 := column2 h.right.left
  have c2_4 : g 5 + g 6 + g 7 + g 8 ≤ g 4 + g 9 + g 10 + g 11 + g 12 := column2 h.right.right
  have c3_0 : g 1 ≤ g 0 + g 3 := column3 h.left.left.left.left
  have c3_2 : g 3 ≤ g 2 + g 5 := column3 h.right.left.left.left
  have c3_4 : g 5 ≤ g 4 + g 7 := column3 h.right.right.left.left
  have c3_6 : g 7 ≤ g 6 + g 9 := column3 h.right.right.right.left
  have c3_8 : g 9 ≤ g 8 + g 11 := column3 h.right.right.right.right
  have c4_0 : g 2 + g 4 + g 5 + g 6 + g 8 ≤ g 0 + g 1 + g 3 + g 7 + g 9 + g 10 := column4 h.left
  have c4_2 : g 4 + g 6 + g 7 + g 8 + g 10 ≤ g 2 + g 3 + g 5 + g 9 + g 11 + g 12 := column4 h.right
  have c5_0 : g 1 + g 2 + g 3 ≤ g 0 + g 4 + g 5 + g 6 := column5 h.left.left.left
  have c5_2 : g 3 + g 4 + g 5 ≤ g 2 + g 6 + g 7 + g 8 := column5 h.right.left.left
  have c5_4 : g 5 + g 6 + g 7 ≤ g 4 + g 8 + g 9 + g 10 := column5 h.right.right.left
  have c5_6 : g 7 + g 8 + g 9 ≤ g 6 + g 10 + g 11 + g 12 := column5 h.right.right.right
  have c6_0 : g 2 + g 5 + g 6 + g 7 + g 9 + g 10 ≤ g 0 + g 1 + g 3 + g 4 + g 8 + g 11 + g 12 := column6 h
  have c7_0 : g 4 + g 5 + g 6 + g 7 ≤ g 0 + g 1 + g 2 + g 3 + g 8 := column7 h.left.left
  have c7_2 : g 6 + g 7 + g 8 + g 9 ≤ g 2 + g 3 + g 4 + g 5 + g 10 := column7 h.right.left
  have c7_4 : g 8 + g 9 + g 10 + g 11 ≤ g 4 + g 5 + g 6 + g 7 + g 12 := column7 h.right.right
  rcases either b5 with e5|e5
  · rcases either b3 with e3|e3
    · rcases either b2 with e2|e2
      · rcases either b6 with e6|e6
        · rcases either b4 with e4|e4
          · rcases either b7 with e7|e7
            · rcases either b8 with e8|e8
              · rcases either b9 with e9|e9
                · rcases either b10 with e10|e10
                  · rcases either b0 with e0|e0
                    · rcases either b1 with e1|e1
                      · rcases either b11 with e11|e11
                        · right; apply edgeSix; clear * - e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 b12; omega
                        · rcases either b12 with e12|e12
                          · clear * - c1_8 e8 e9 e10 e11 e12; omega
                          · right; apply edgeSix; clear * - e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12; omega
                      · clear * - c2_0 e0 e1 e2 e3 e4 e5 e6 e7 e8; omega
                    · rcases either b1 with e1|e1
                      · rcases either b11 with e11|e11
                        · right; apply edgeSix; clear * - e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 b12; omega
                        · rcases either b12 with e12|e12
                          · clear * - c1_8 e8 e9 e10 e11 e12; omega
                          · right; apply edgeSix; clear * - e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12; omega
                      · rcases either b11 with e11|e11
                        · right; apply edgeSix; clear * - e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 b12; omega
                        · rcases either b12 with e12|e12
                          · clear * - c1_8 e8 e9 e10 e11 e12; omega
                          · right; apply edgeSix; clear * - e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12; omega
                  · rcases either b11 with e11|e11
                    · rcases either b12 with e12|e12
                      · clear * - c0_6 e6 e7 e8 e9 e10 e11 e12; omega
                      · rcases either b0 with e0|e0
                        · rcases either b1 with e1|e1
                          · right; apply edgeSix; clear * - e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12; omega
                          · clear * - c2_0 e0 e1 e2 e3 e4 e5 e6 e7 e8; omega
                        · right; apply edgeSix; clear * - e0 b1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12; omega
                    · clear * - c1_8 e8 e9 e10 e11 b12; omega
                · rcases either b10 with e10|e10
                  · clear * - c1_6 e6 e7 e8 e9 e10; omega
                  · clear * - c7_4 e4 e5 e6 e7 e8 e9 e10 b11 b12; omega
              · rcases either b9 with e9|e9
                · rcases either b10 with e10|e10
                  · clear * - c0_4 e4 e5 e6 e7 e8 e9 e10; omega
                  · clear * - c7_4 e4 e5 e6 e7 e8 e9 e10 b11 b12; omega
                · clear * - c1_6 e6 e7 e8 e9 b10; omega
            · rcases either b8 with e8|e8
              · clear * - c1_4 e4 e5 e6 e7 e8; omega
              · clear * - c7_2 e2 e3 e4 e5 e6 e7 e8 b9 b10; omega
          · clear * - c1_2 e2 e3 e4 e5 e6; omega
        · rcases either b4 with e4|e4
          · rcases either b7 with e7|e7
            · rcases either b8 with e8|e8
              · clear * - c0_2 e2 e3 e4 e5 e6 e7 e8; omega
              · clear * - c7_2 e2 e3 e4 e5 e6 e7 e8 b9 b10; omega
            · clear * - c1_4 e4 e5 e6 e7 b8; omega
          · rcases either b7 with e7|e7
            · clear * - c0_2 e2 e3 e4 e5 e6 e7 b8; omega
            · rcases either b8 with e8|e8
              · clear * - c0_2 e2 e3 e4 e5 e6 e7 e8; omega
              · clear * - c4_2 e2 e3 e4 e5 e6 e7 e8 b9 b10 b11 b12; omega
      · rcases either b0 with e0|e0
        · rcases either b1 with e1|e1
          · rcases either b4 with e4|e4
            · clear * - c1_0 e0 e1 e2 e3 e4; omega
            · clear * - c0_0 e0 e1 e2 e3 e4 e5 b6; omega
          · clear * - c3_0 e0 e1 e3; omega
        · rcases either b1 with e1|e1
          · rcases either b4 with e4|e4
            · rcases either b6 with e6|e6
              · rcases either b7 with e7|e7
                · rcases either b8 with e8|e8
                  · rcases either b9 with e9|e9
                    · rcases either b10 with e10|e10
                      · rcases either b11 with e11|e11
                        · right; apply edgeSix; clear * - e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 b12; omega
                        · rcases either b12 with e12|e12
                          · clear * - c1_8 e8 e9 e10 e11 e12; omega
                          · right; apply edgeSix; clear * - e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12; omega
                      · rcases either b11 with e11|e11
                        · rcases either b12 with e12|e12
                          · clear * - c0_6 e6 e7 e8 e9 e10 e11 e12; omega
                          · right; apply edgeSix; clear * - e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12; omega
                        · clear * - c1_8 e8 e9 e10 e11 b12; omega
                    · rcases either b10 with e10|e10
                      · clear * - c1_6 e6 e7 e8 e9 e10; omega
                      · clear * - c7_4 e4 e5 e6 e7 e8 e9 e10 b11 b12; omega
                  · rcases either b9 with e9|e9
                    · rcases either b10 with e10|e10
                      · clear * - c0_4 e4 e5 e6 e7 e8 e9 e10; omega
                      · clear * - c7_4 e4 e5 e6 e7 e8 e9 e10 b11 b12; omega
                    · clear * - c1_6 e6 e7 e8 e9 b10; omega
                · rcases either b8 with e8|e8
                  · clear * - c1_4 e4 e5 e6 e7 e8; omega
                  · rcases either b9 with e9|e9
                    · clear * - c0_4 e4 e5 e6 e7 e8 e9 b10; omega
                    · clear * - c7_2 e2 e3 e4 e5 e6 e7 e8 e9 b10; omega
              · rcases either b7 with e7|e7
                · rcases either b8 with e8|e8
                  · clear * - c1_4 e4 e5 e6 e7 e8; omega
                  · rcases either b9 with e9|e9
                    · clear * - c0_4 e4 e5 e6 e7 e8 e9 b10; omega
                    · clear * - c7_2 e2 e3 e4 e5 e6 e7 e8 e9 b10; omega
                · clear * - c1_4 e4 e5 e6 e7 b8; omega
            · rcases either b6 with e6|e6
              · clear * - c0_0 e0 e1 e2 e3 e4 e5 e6; omega
              · rcases either b7 with e7|e7
                · rcases either b8 with e8|e8
                  · clear * - c0_2 e2 e3 e4 e5 e6 e7 e8; omega
                  · clear * - c4_0 e0 e1 e2 e3 e4 e5 e6 e7 e8 b9 b10; omega
                · rcases either b8 with e8|e8
                  · clear * - c1_4 e4 e5 e6 e7 e8; omega
                  · rcases either b9 with e9|e9
                    · clear * - c0_4 e4 e5 e6 e7 e8 e9 b10; omega
                    · clear * - c7_2 e2 e3 e4 e5 e6 e7 e8 e9 b10; omega
          · rcases either b4 with e4|e4
            · rcases either b6 with e6|e6
              · clear * - c5_0 e0 e1 e2 e3 e4 e5 e6; omega
              · rcases either b7 with e7|e7
                · rcases either b8 with e8|e8
                  · clear * - c1_4 e4 e5 e6 e7 e8; omega
                  · rcases either b9 with e9|e9
                    · clear * - c0_4 e4 e5 e6 e7 e8 e9 b10; omega
                    · clear * - c7_2 e2 e3 e4 e5 e6 e7 e8 e9 b10; omega
                · clear * - c1_4 e4 e5 e6 e7 b8; omega
            · rcases either b6 with e6|e6
              · rcases either b7 with e7|e7
                · clear * - c2_0 e0 e1 e2 e3 e4 e5 e6 e7 b8; omega
                · rcases either b8 with e8|e8
                  · clear * - c2_0 e0 e1 e2 e3 e4 e5 e6 e7 e8; omega
                  · rcases either b9 with e9|e9
                    · clear * - c3_6 e6 e7 e9; omega
                    · rcases either b10 with e10|e10
                      · clear * - c1_6 e6 e7 e8 e9 e10; omega
                      · rcases either b11 with e11|e11
                        · clear * - c0_6 e6 e7 e8 e9 e10 e11 b12; omega
                        · clear * - c7_4 e4 e5 e6 e7 e8 e9 e10 e11 b12; omega
              · rcases either b7 with e7|e7
                · rcases either b8 with e8|e8
                  · clear * - c0_2 e2 e3 e4 e5 e6 e7 e8; omega
                  · rcases either b9 with e9|e9
                    · clear * - c4_0 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 b10; omega
                    · rcases either b10 with e10|e10
                      · clear * - c1_6 e6 e7 e8 e9 e10; omega
                      · rcases either b11 with e11|e11
                        · clear * - c0_6 e6 e7 e8 e9 e10 e11 b12; omega
                        · clear * - c7_4 e4 e5 e6 e7 e8 e9 e10 e11 b12; omega
                · rcases either b8 with e8|e8
                  · clear * - c1_4 e4 e5 e6 e7 e8; omega
                  · rcases either b9 with e9|e9
                    · clear * - c0_4 e4 e5 e6 e7 e8 e9 b10; omega
                    · clear * - c7_2 e2 e3 e4 e5 e6 e7 e8 e9 b10; omega
    · rcases either b2 with e2|e2
      · clear * - c3_2 e2 e3 e5; omega
      · rcases either b4 with e4|e4
        · rcases either b0 with e0|e0
          · clear * - c1_0 e0 b1 e2 e3 e4; omega
          · rcases either b1 with e1|e1
            · clear * - c1_0 e0 e1 e2 e3 e4; omega
            · clear * - c5_0 e0 e1 e2 e3 e4 e5 b6; omega
        · rcases either b0 with e0|e0
          · clear * - c0_0 e0 b1 e2 e3 e4 e5 b6; omega
          · rcases either b1 with e1|e1
            · clear * - c0_0 e0 e1 e2 e3 e4 e5 b6; omega
            · rcases either b6 with e6|e6
              · clear * - c0_0 e0 e1 e2 e3 e4 e5 e6; omega
              · rcases either b7 with e7|e7
                · clear * - c2_0 e0 e1 e2 e3 e4 e5 e6 e7 b8; omega
                · rcases either b8 with e8|e8
                  · clear * - c1_4 e4 e5 e6 e7 e8; omega
                  · rcases either b9 with e9|e9
                    · clear * - c0_4 e4 e5 e6 e7 e8 e9 b10; omega
                    · rcases either b10 with e10|e10
                      · clear * - c0_4 e4 e5 e6 e7 e8 e9 e10; omega
                      · rcases either b11 with e11|e11
                        · clear * - c4_2 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 b12; omega
                        · rcases either b12 with e12|e12
                          · clear * - c4_2 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12; omega
                          · left; apply denseSix; clear * - e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12; omega
  · rcases either b4 with e4|e4
    · rcases either b7 with e7|e7
      · clear * - c3_4 e4 e5 e7; omega
      · rcases either b6 with e6|e6
        · rcases either b9 with e9|e9
          · clear * - c3_6 e6 e7 e9; omega
          · rcases either b8 with e8|e8
            · rcases either b10 with e10|e10
              · clear * - c5_4 e4 e5 e6 e7 e8 e9 e10; omega
              · rcases either b11 with e11|e11
                · clear * - c3_8 e8 e9 e11; omega
                · rcases either b12 with e12|e12
                  · clear * - c1_8 e8 e9 e10 e11 e12; omega
                  · rcases either b3 with e3|e3
                    · rcases either b2 with e2|e2
                      · clear * - c1_2 e2 e3 e4 e5 e6; omega
                      · clear * - c6_0 b0 b1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12; omega
                    · rcases either b2 with e2|e2
                      · clear * - c5_2 e2 e3 e4 e5 e6 e7 e8; omega
                      · rcases either b0 with e0|e0
                        · clear * - c1_0 e0 b1 e2 e3 e4; omega
                        · rcases either b1 with e1|e1
                          · clear * - c1_0 e0 e1 e2 e3 e4; omega
                          · clear * - c5_0 e0 e1 e2 e3 e4 e5 e6; omega
            · rcases either b10 with e10|e10
              · clear * - c1_6 e6 e7 e8 e9 e10; omega
              · rcases either b11 with e11|e11
                · clear * - c0_6 e6 e7 e8 e9 e10 e11 b12; omega
                · clear * - c7_4 e4 e5 e6 e7 e8 e9 e10 e11 b12; omega
        · rcases either b8 with e8|e8
          · clear * - c1_4 e4 e5 e6 e7 e8; omega
          · rcases either b9 with e9|e9
            · clear * - c0_4 e4 e5 e6 e7 e8 e9 b10; omega
            · rcases either b10 with e10|e10
              · clear * - c0_4 e4 e5 e6 e7 e8 e9 e10; omega
              · rcases either b11 with e11|e11
                · clear * - c2_4 e4 e5 e6 e7 e8 e9 e10 e11 b12; omega
                · rcases either b12 with e12|e12
                  · clear * - c2_4 e4 e5 e6 e7 e8 e9 e10 e11 e12; omega
                  · rcases either b3 with e3|e3
                    · clear * - c7_2 b2 e3 e4 e5 e6 e7 e8 e9 e10; omega
                    · rcases either b2 with e2|e2
                      · clear * - c7_2 e2 e3 e4 e5 e6 e7 e8 e9 e10; omega
                      · rcases either b0 with e0|e0
                        · clear * - c1_0 e0 b1 e2 e3 e4; omega
                        · rcases either b1 with e1|e1
                          · clear * - c1_0 e0 e1 e2 e3 e4; omega
                          · left; apply denseSix; clear * - e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12; omega
    · rcases either b3 with e3|e3
      · rcases either b6 with e6|e6
        · clear * - c1_2 b2 e3 e4 e5 e6; omega
        · rcases either b2 with e2|e2
          · clear * - c0_2 e2 e3 e4 e5 e6 b7 b8; omega
          · rcases either b7 with e7|e7
            · clear * - c0_2 e2 e3 e4 e5 e6 e7 b8; omega
            · rcases either b8 with e8|e8
              · clear * - c0_2 e2 e3 e4 e5 e6 e7 e8; omega
              · rcases either b0 with e0|e0
                · clear * - c4_0 e0 b1 e2 e3 e4 e5 e6 e7 e8 b9 b10; omega
                · rcases either b1 with e1|e1
                  · clear * - c4_0 e0 e1 e2 e3 e4 e5 e6 e7 e8 b9 b10; omega
                  · rcases either b9 with e9|e9
                    · clear * - c4_0 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 b10; omega
                    · rcases either b10 with e10|e10
                      · clear * - c4_0 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10; omega
                      · rcases either b11 with e11|e11
                        · clear * - c4_2 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 b12; omega
                        · rcases either b12 with e12|e12
                          · clear * - c4_2 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12; omega
                          · left; apply denseSix; clear * - e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12; omega
      · rcases either b2 with e2|e2
        · rcases either b6 with e6|e6
          · clear * - c1_2 e2 e3 e4 e5 e6; omega
          · rcases either b7 with e7|e7
            · clear * - c0_2 e2 e3 e4 e5 e6 e7 b8; omega
            · rcases either b8 with e8|e8
              · clear * - c0_2 e2 e3 e4 e5 e6 e7 e8; omega
              · rcases either b9 with e9|e9
                · clear * - c2_2 e2 e3 e4 e5 e6 e7 e8 e9 b10; omega
                · rcases either b10 with e10|e10
                  · clear * - c2_2 e2 e3 e4 e5 e6 e7 e8 e9 e10; omega
                  · rcases either b11 with e11|e11
                    · clear * - c4_2 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 b12; omega
                    · rcases either b12 with e12|e12
                      · clear * - c4_2 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12; omega
                      · rcases either b0 with e0|e0
                        · clear * - c7_0 e0 b1 e2 e3 e4 e5 e6 e7 e8; omega
                        · rcases either b1 with e1|e1
                          · clear * - c7_0 e0 e1 e2 e3 e4 e5 e6 e7 e8; omega
                          · left; apply denseSix; clear * - e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12; omega
        · rcases either b6 with e6|e6
          · rcases either b7 with e7|e7
            · clear * - c5_2 e2 e3 e4 e5 e6 e7 b8; omega
            · rcases either b0 with e0|e0
              · clear * - c0_0 e0 b1 e2 e3 e4 e5 e6; omega
              · rcases either b1 with e1|e1
                · clear * - c0_0 e0 e1 e2 e3 e4 e5 e6; omega
                · rcases either b8 with e8|e8
                  · clear * - c2_0 e0 e1 e2 e3 e4 e5 e6 e7 e8; omega
                  · rcases either b9 with e9|e9
                    · clear * - c3_6 e6 e7 e9; omega
                    · rcases either b10 with e10|e10
                      · clear * - c1_6 e6 e7 e8 e9 e10; omega
                      · rcases either b11 with e11|e11
                        · clear * - c0_6 e6 e7 e8 e9 e10 e11 b12; omega
                        · rcases either b12 with e12|e12
                          · clear * - c0_6 e6 e7 e8 e9 e10 e11 e12; omega
                          · left; apply denseSix; clear * - e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12; omega
          · rcases either b7 with e7|e7
            · rcases either b8 with e8|e8
              · clear * - c0_2 e2 e3 e4 e5 e6 e7 e8; omega
              · rcases either b9 with e9|e9
                · clear * - c2_2 e2 e3 e4 e5 e6 e7 e8 e9 b10; omega
                · rcases either b10 with e10|e10
                  · clear * - c1_6 e6 e7 e8 e9 e10; omega
                  · rcases either b0 with e0|e0
                    · clear * - c4_0 e0 b1 e2 e3 e4 e5 e6 e7 e8 e9 e10; omega
                    · rcases either b1 with e1|e1
                      · clear * - c4_0 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10; omega
                      · rcases either b11 with e11|e11
                        · clear * - c0_6 e6 e7 e8 e9 e10 e11 b12; omega
                        · rcases either b12 with e12|e12
                          · clear * - c0_6 e6 e7 e8 e9 e10 e11 e12; omega
                          · left; apply denseSix; clear * - e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12; omega
            · rcases either b8 with e8|e8
              · rcases either b9 with e9|e9
                · clear * - c2_2 e2 e3 e4 e5 e6 e7 e8 e9 b10; omega
                · rcases either b10 with e10|e10
                  · clear * - c2_2 e2 e3 e4 e5 e6 e7 e8 e9 e10; omega
                  · rcases either b0 with e0|e0
                    · clear * - c6_0 e0 b1 e2 e3 e4 e5 e6 e7 e8 e9 e10 b11 b12; omega
                    · rcases either b1 with e1|e1
                      · clear * - c6_0 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 b11 b12; omega
                      · rcases either b11 with e11|e11
                        · clear * - c3_8 e8 e9 e11; omega
                        · rcases either b12 with e12|e12
                          · clear * - c1_8 e8 e9 e10 e11 e12; omega
                          · left; apply denseSix; clear * - e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12; omega
              · rcases either b9 with e9|e9
                · rcases either b10 with e10|e10
                  · clear * - c0_4 e4 e5 e6 e7 e8 e9 e10; omega
                  · rcases either b11 with e11|e11
                    · clear * - c2_4 e4 e5 e6 e7 e8 e9 e10 e11 b12; omega
                    · rcases either b12 with e12|e12
                      · clear * - c1_8 e8 e9 e10 e11 e12; omega
                      · rcases either b0 with e0|e0
                        · clear * - c4_0 e0 b1 e2 e3 e4 e5 e6 e7 e8 e9 e10; omega
                        · rcases either b1 with e1|e1
                          · clear * - c4_0 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10; omega
                          · left; apply denseSix; clear * - e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12; omega
                · rcases either b10 with e10|e10
                  · rcases either b11 with e11|e11
                    · clear * - c2_4 e4 e5 e6 e7 e8 e9 e10 e11 b12; omega
                    · rcases either b12 with e12|e12
                      · clear * - c2_4 e4 e5 e6 e7 e8 e9 e10 e11 e12; omega
                      · rcases either b0 with e0|e0
                        · clear * - c4_0 e0 b1 e2 e3 e4 e5 e6 e7 e8 e9 e10; omega
                        · rcases either b1 with e1|e1
                          · clear * - c4_0 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10; omega
                          · left; apply denseSix; clear * - e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12; omega
                  · rcases either b11 with e11|e11
                    · rcases either b12 with e12|e12
                      · clear * - c0_6 e6 e7 e8 e9 e10 e11 e12; omega
                      · rcases either b0 with e0|e0
                        · clear * - c6_0 e0 b1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12; omega
                        · rcases either b1 with e1|e1
                          · clear * - c6_0 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12; omega
                          · left; apply denseSix; clear * - e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12; omega
                    · rcases either b12 with e12|e12
                      · rcases either b0 with e0|e0
                        · clear * - c6_0 e0 b1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12; omega
                        · rcases either b1 with e1|e1
                          · clear * - c6_0 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12; omega
                          · left; apply denseSix; clear * - e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12; omega
                      · rcases either b0 with e0|e0
                        · rcases either b1 with e1|e1
                          · clear * - c0_0 e0 e1 e2 e3 e4 e5 e6; omega
                          · left; apply denseSix; clear * - e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12; omega
                        · left; apply denseSix; clear * - e0 b1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12; omega

end HalfZero.Masks

namespace HalfZero.Masks
open Finset Flex

variable {n : ℕ} {g : Weights}

/- If two overlapping windows each permit just one omission, the
only remaining obstruction involves a gap at each end. -/
set_option maxHeartbeats 1000000 in
theorem ends (hn : 4 ≤ n) (h : Safe n g) :
    g (n-1) + g n + g (n+1) ≤ g 0 + g 1 + g (2*n-1) + g (2*n) := by
  let p : Price := fun i => if i ≤ 1 then 1 else if n ≤ i+1 then -1 else 0
  have hc := h _ (peak_path _) p (by intro i; unfold p; split_ifs <;> decide)
  let d (j i : ℕ) : ℤ := if i = j then g i else 0
  have hz (j : ℕ) (hj : j ≤ 2*n) :
      ∑ i ∈ range (2*n+1), d j i = (g j : ℤ) := by simp [d,show j < 2*n+1 by omega]
  have hv : (∑ i ∈ range (2*n+1), (g i : ℤ) * revenue (peak n i) p) =
      ∑ i ∈ range (2*n+1), (d 0 i + d 1 i + d (2*n-1) i + d (2*n) i -
        (d (n-1) i + d n i + d (n+1) i)) := by
    refine sum_congr rfl ?_
    intro i hi
    have hh := mem_range.mp hi
    have ht : i = 0 ∨ i = 1 ∨ i = n-1 ∨ i = n ∨ i = n+1 ∨ i = 2*n-1 ∨
        i = 2*n ∨ 2 ≤ i ∧ i+1 < n ∨ n+1 < i ∧ i+1 < 2*n := by omega
    rcases ht with H|H|H|H|H|H|H|H|H <;>
      simp (disch := omega) only [d,revenue,peak,p,if_pos,if_neg] <;> norm_num
  rw [hv,sum_sub_distrib] at hc
  simp only [sum_add_distrib] at hc
  rw [hz 0 (by omega),hz 1 (by omega),hz (2*n-1) (by omega),hz (2*n) (by omega),
    hz (n-1) (by omega),hz n (by omega),hz (n+1) (by omega)] at hc
  omega

def Almost (n : ℕ) (g : Weights) := ∀ i j, i < j → j ≤ 2*n → 1 ≤ g i + g j

theorem Dense.almost (hd : Dense n g) (hb : Bits n g) : Almost n g := by
  intro i j hi hj
  by_contra he
  have hf : ∀ k ∈ range (2*n+1),
      g k + (if k = i then 1 else 0) + (if k = j then 1 else 0) ≤ 1 := by
    intro k hk
    have hu := hb k (Nat.le_of_lt_succ (mem_range.mp hk))
    by_cases u : k = i
    · subst k
      rw [if_pos rfl,if_neg (by omega : i ≠ j)]
      omega
    by_cases v : k = j
    · subst k
      rw [if_neg u,if_pos rfl]
      omega
    rw [if_neg u,if_neg v]
    omega
  have hs := sum_le_sum hf
  have ha : i < 2*n+1 := by omega
  have hc : j < 2*n+1 := by omega
  simp [sum_add_distrib,ha,hc] at hs
  unfold Dense at hd
  omega

theorem Almost.dense (h : Almost n g) : Dense n g := by
  by_cases hx : ∃ j ≤ 2*n, g j = 0
  · obtain ⟨j,hj,hz⟩ := hx
    have hf : ∀ i ∈ range (2*n+1), 1 ≤ g i + (if i = j then 1 else 0) := by
      intro i hi
      have := mem_range.mp hi
      rcases lt_trichotomy i j with u|u|u
      · have := h i j u hj
        omega
      · rw [if_pos u]; omega
      · have := h j i u (by omega)
        omega
    have hs := sum_le_sum hf
    simp [sum_add_distrib,show j < 2*n+1 by omega] at hs
    unfold Dense
    omega
  · have hf : ∀ i ∈ range (2*n+1), 1 ≤ g i := by
      intro i hi
      have := mem_range.mp hi
      by_contra hc
      exact hx ⟨i,by omega,by omega⟩
    have hs := sum_le_sum hf
    simp at hs
    unfold Dense
    omega

end HalfZero.Masks

namespace HalfZero.Masks
open Finset Flex

variable {n : ℕ} {g : Weights}

lemma overlap (hn : 6 ≤ n) (h : Safe (n+1) g) (b : Bits (n+1) g)
    (l : Almost n g) (r : Almost n (shift g)) : Almost (n+1) g := by
  intro i j hi hj
  by_cases hu : j ≤ 2*n
  · exact l i j hi hu
  by_cases hv : 2 ≤ i
  · have hh := r (i-2) (j-2) (by omega) (by omega)
    rw [shift,shift,Nat.sub_add_cancel hv,Nat.sub_add_cancel (by omega : 2 ≤ j)] at hh
    exact hh
  by_contra hf
  have hh (t) (ht : n ≤ t) (hk : t ≤ n+2) : 1 ≤ g t := by
    have := l i t (by omega) (by omega)
    omega
  have a : g 0 + g 1 ≤ 1 := by
    have hb := b 0 (by omega)
    have hc := b 1 (by omega)
    rcases (show i = 0 ∨ i = 1 by omega) with e|e <;> rw [e] at hf <;> omega
  have c : g (2*(n+1)-1) + g (2*(n+1)) ≤ 1 := by
    have hb := b (2*(n+1)-1) (by omega)
    have hc := b (2*(n+1)) le_rfl
    rcases (show j = 2*(n+1)-1 ∨ j = 2*(n+1) by omega) with e|e <;> rw [e] at hf <;> omega
  have hx := hh (n+1-1) (by omega) (by omega)
  have hy := hh (n+1) (by omega) (by omega)
  have hz := hh (n+1+1) (by omega) (by omega)
  have := ends (by omega) h
  omega

lemma overlap_edges (hn : 6 ≤ n)
    (l : Edges n g) (r : Edges n (shift g)) : Edges (n+1) g := by
  refine ⟨l.1,?_,?_⟩
  · have he := r.2.1
    unfold shift at he
    rw [show 2*n-1+2 = 2*(n+1)-1 by omega,show 2*n-2+2 = 2*(n+1)-2 by omega,
      show 2*n+2 = 2*(n+1) by omega] at he
    exact he
  · intro i hi hj
    by_cases hk : i+3 ≤ 2*n
    · exact l.2.2 i hi hk
    have ht := r.2.2 (i-2) (by omega) (by omega)
    rw [shift,Nat.sub_add_cancel (by omega : 2 ≤ i)] at ht
    exact ht

theorem classify (hn : 6 ≤ n) (b : Bits n g) (h : Safe n g) :
    Almost n g ∨ Edges n g := by
  induction n, hn using Nat.le_induction generalizing g with
  | base =>
    exact (six h b).imp (fun hd => hd.almost b) id
  | succ n hn ih =>
    have hl := ih (g:=g) (fun i hi => b i (by omega)) h.left
    have hr := ih (g:=shift g) (fun i hi => b (i+2) (by omega)) h.right
    rcases hl with l|l <;> rcases hr with r|r
    · exact Or.inl (overlap hn h b l r)
    · have h₃ : g 5 = 0 := r.2.2 3 le_rfl (by omega)
      have h₄ : g 6 = 0 := r.2.2 4 (by decide) (by omega)
      have := l 5 6 (by decide) (by omega)
      omega
    · have h₃ := l.2.2 3 le_rfl (by omega)
      have h₄ := l.2.2 4 (by decide) (by omega)
      have ht : 1 ≤ g 3 + g 4 := r 1 2 (by decide) (by omega)
      omega
    · exact Or.inr (overlap_edges hn l r)

/-- For at least twelve ones, a binary layer works for all balanced
markings exactly when it misses at most one gap or is supported
at the two ends subject to the stated capacity bounds. -/
theorem safe_iff (hn : 6 ≤ n) (b : Bits n g) :
    Safe n g ↔ Almost n g ∨ Edges n g := by
  refine ⟨classify hn b,?_⟩
  rintro (hd|he)
  · exact hd.dense.safe b
  · exact he.safe (by omega)

/-- In particular, away from the boundary configurations, deleting
two or more positions from a uniform layer cannot be justified
uniformly in the marking. -/
theorem sharp (hn : 6 ≤ n) (b : Bits n g) {i j k : ℕ}
    (hi : i < j) (hj : j ≤ 2*n) (h₁ : g i = 0) (h₂ : g j = 0)
    (hk : 3 ≤ k) (hm : k+3 ≤ 2*n) (h₃ : g k = 1) : ¬ Safe n g := by
  intro h
  rcases classify hn b h with hd|he
  · have := hd i j hi hj
    omega
  · have := he.2.2 k hk hm
    omega

end HalfZero.Masks

namespace HalfZero.Masks
open Flex Finset

def Wing (a b c x : Label) : Prop :=
  Compatible a b ∧ (Compatible c x ∨ c.1 = c.2 ∧ x.1 = x.2) ∨
  Compatible a c ∧ Compatible b x ∨ a.1 = a.2 ∧ Compatible b c ∧ x.1 = x.2

lemma pair_pay {a b : Label} (p : Price) (h : Compatible a b) :
    0 ≤ revenue a p + revenue b p := by
  dsimp only [revenue]
  rcases h with h|h <;> rw [h] <;> omega

lemma Wing.pay {a b c x : Label} (h : Wing a b c x) (p : Price) :
    0 ≤ revenue a p + revenue b p + revenue c p + revenue x p := by
  rcases h with ⟨ab,cx|⟨hc,hx⟩⟩|⟨ac,bx⟩|⟨ha,bc,hx⟩
  · have := pair_pay p ab
    have := pair_pay p cx
    omega
  · have := pair_pay p ab
    have := pair_pay (a:=c) (b:=c) p (Or.inl hc)
    have := pair_pay (a:=x) (b:=x) p (Or.inl hx)
    omega
  · have := pair_pay p ac
    have := pair_pay p bx
    omega
  · have := pair_pay (a:=a) (b:=a) p (Or.inl ha)
    have := pair_pay p bc
    have := pair_pay (a:=x) (b:=x) p (Or.inl hx)
    omega

lemma Path.index {n : ℕ} {T : Curve} (h : Path n T) (i : ℕ) (hi : i ≤ 2*n) :
    (T i).1 + (T i).2 = i := by
  induction i with
  | zero => rw [h.start]; rfl
  | succ i ih =>
    have := ih (by omega)
    rcases h.step i (by omega) with e|e <;> rw [e] <;> dsimp <;> omega

set_option maxHeartbeats 1500000 in
lemma exchange {T : Curve} (h : Path 5 T) :
    (Wing (T 0) (T 1) (T 2) (T 4) ∧ Wing (T 10) (T 9) (T 8) (T 6)) ∨
    (Wing (T 0) (T 1) (T 2) (T 6) ∧ Wing (T 10) (T 9) (T 8) (T 4)) := by
  have a := h.index 1 (by decide)
  have b := h.index 2 (by decide)
  have c := h.index 4 (by decide)
  have d := h.index 6 (by decide)
  have e := h.index 8 (by decide)
  have f := h.index 9 (by decide)
  have ab := h.le 1 2 (by decide) (by decide)
  have bc := h.le 2 4 (by decide) (by decide)
  have cd := h.le 4 6 (by decide) (by decide)
  have de := h.le 6 8 (by decide) (by decide)
  have ef := h.le 8 9 (by decide) (by decide)
  have fg := h.le 9 10 (by decide) (by decide)
  have hg : T 10 = (5,5) := h.finish
  rw [h.start,hg]
  rw [hg] at fg
  clear h
  simp only [Wing, Compatible]
  grind

/-- At ten marks the three gaps 3, 5 and 7 may all be absent. -/
def ten : Weights := fun i => if i = 3 ∨ i = 5 ∨ i = 7 then 0 else 1

theorem ten_safe : Safe 5 ten := by
  intro T h p _
  norm_num [Finset.sum_range_succ,ten]
  rcases exchange h with ⟨a,b⟩|⟨a,b⟩ <;>
    have h₁ := a.pay p <;> have h₂ := b.pay p <;> omega

theorem ten_exception : Safe 5 ten ∧ Bits 5 ten ∧ ¬ Dense 5 ten ∧ ¬ Edges 5 ten := by
  refine ⟨ten_safe,?_,?_,?_⟩
  · intro i _
    unfold ten
    split <;> decide
  · norm_num [Dense,Finset.sum_range_succ,ten]
  · intro h
    have := h.2.2 4 (by decide) (by decide)
    norm_num [ten] at this

end HalfZero.Masks
