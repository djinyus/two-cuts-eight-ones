import Potential

namespace Shuf.Potential
open OMA.S_shuffle_square_two_cuts
open Gaps
variable {s n k a b : ℕ} {u v : List ℕ} {p : Price} {x : Bin}

def outer (p : Price) (t : List Bool) :=
  max (fee p 0 0) (fee p (t.count true) (t.count false))

def ceiling (p : Price) (s : ℕ) (u : List ℕ) (t : List Bool) :=
  (s:ℤ)*outer p t + tally p (if front t then 1 else 0)
    (if front t then 0 else 1) u t.tail

theorem necessary (h : IsShuffleSquare (spell (a::u) ++ List.replicate b 0)) :
    ∃ t : List Bool, t.length = (a::u).length ∧ t.count true = t.count false ∧
      ∀ p : Price, 0 ≤ ceiling p (a+b) u t := by
  obtain ⟨x,hx⟩ := (square_iff_weave _).mp h
  obtain ⟨t,ht,hr,hb,hs⟩ := extract hx
  refine ⟨t,ht,hr.trans hb.symm,?_⟩
  intro p
  have ha := mul_le_mul_of_nonneg_left (le_max_left (fee p 0 0)
    (fee p (t.count true) (t.count false))) (Int.natCast_nonneg a)
  have he := mul_le_mul_of_nonneg_left (le_max_right (fee p 0 0)
    (fee p (t.count true) (t.count false))) (Int.natCast_nonneg b)
  have h0 := hs p 0 0
  simp only [tally,Nat.zero_add,hr,hb,ceiling,outer,Nat.cast_add] at ha he h0 ⊢
  linarith

def Near (k s a : ℕ) := (a-k*s)+(k*s-a)

def distortion (k : ℕ) : List ℕ → List ℕ → ℕ
  | s::u, a::v => Near k s a + distortion k u v
  | _, _ => 0

def UnitPrice (p : Price) := ∀ i, -1 ≤ p i ∧ p i ≤ 1

lemma UnitPrice.fee (h : UnitPrice p) (i j : ℕ) :
    -1 ≤ Potential.fee p i j ∧ Potential.fee p i j ≤ 1 := by
  have := h i
  have := h j
  unfold Potential.fee
  omega

lemma scale1 {c : ℤ} (hc : -1 ≤ c ∧ c ≤ 1) (k s a : ℕ) :
    (a:ℤ)*c ≤ (k:ℤ)*(↑s*c) + ↑(Near k s a) := by
  have ht : (a:ℤ)*c ≤ (↑(k*s:ℕ):ℤ)*c + ↑(Near k s a) := by
    unfold Near
    rcases (show c = -1 ∨ c = 0 ∨ c = 1 by omega) with rfl|rfl|rfl <;>
      simp only [mul_neg,mul_one,mul_zero] <;> omega
  simpa only [Nat.cast_mul,mul_assoc] using ht

lemma scale_tally (hp : UnitPrice p) (hl : u.length = v.length)
    (k i j : ℕ) (t : List Bool) :
    tally p i j v t ≤ (k:ℤ)*tally p i j u t + ↑(distortion k u v) := by
  induction u generalizing v i j t with
  | nil =>
    have hv := List.length_eq_zero_iff.mp hl.symm
    subst v
    simp [tally,distortion]
  | cons s u ih =>
    cases v with
    | nil => simp at hl
    | cons a v =>
      have h := ih (v:=v) (by simpa using hl)
        (if front t then i+1 else i) (if front t then j else j+1) t.tail
      have g := scale1 (hp.fee i j) k s a
      simp only [tally,distortion,Nat.cast_add]
      linarith

lemma scale_ceiling (hp : UnitPrice p) (hl : u.length = v.length)
    (k s a : ℕ) (t : List Bool) :
    ceiling p a v t ≤ (k:ℤ)*ceiling p s u t + ↑(distortion k (s::u) (a::v)) := by
  have hu : -1 ≤ outer p t ∧ outer p t ≤ 1 := by
    have := hp.fee 0 0
    have := hp.fee (t.count true) (t.count false)
    unfold outer
    omega
  have h := scale_tally hp hl k (if front t then 1 else 0) (if front t then 0 else 1) t.tail
  have g := scale1 hu k s a
  simp only [ceiling,distortion,Nat.cast_add]
  linarith

def Barrier (s : ℕ) (u : List ℕ) :=
  ∀ t : List Bool, t.length = u.length + 1 → t.count true = t.count false →
    ∃ p : Price, UnitPrice p ∧ ceiling p s u t < 0

lemma robust (hb : Barrier s u) (hl : u.length = v.length)
    (hd : distortion k (s::u) ((a+b)::v) < k) :
    ¬ IsShuffleSquare (spell (a::v) ++ List.replicate b 0) := by
  intro hs
  obtain ⟨t,ht,he,hp⟩ := necessary hs
  obtain ⟨p,h1,h2⟩ := hb t (by simpa [hl] using ht) he
  have h3 := hp p
  have h4 := scale_ceiling h1 hl k s (a+b) t
  have ht' := mul_le_mul_of_nonneg_left (show ceiling p s u t ≤ -1 by omega)
    (Int.natCast_nonneg k)
  simp only [mul_neg,mul_one] at ht'
  omega

#print axioms robust
end Shuf.Potential
