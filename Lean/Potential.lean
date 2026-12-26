import GoalTen

namespace Shuf.Potential
open OMA.S_shuffle_square_two_cuts
open Gaps

variable {i j m n : ℕ} {x y w : Bin} {gs : List ℕ}

def spell : List ℕ → Bin
  | [] => []
  | g::v => z g (1::spell v)

lemma spell_app (u v : List ℕ) : spell (u++v) = spell u ++ spell v := by
  induction u with
  | nil => simp [spell]
  | cons g u ih => simp [spell,ih,z]

lemma split_zero (h : Weave x y (z m w)) :
    ∃ a b u v, m = a+b ∧ x = z a u ∧ y = z b v ∧ Weave u v w := by
  induction m generalizing x y with
  | zero => exact ⟨0,0,x,y,rfl,rfl,rfl,h⟩
  | succ m ih =>
    rw [show z (m+1) w = 0::z m w by simp [z,List.replicate_succ]] at h
    cases h with
    | left h =>
      obtain ⟨a,b,u,v,ha,rfl,rfl,t⟩ := ih h
      exact ⟨a+1,b,u,v,by omega,by simp [z,List.replicate_succ],rfl,t⟩
    | right h =>
      obtain ⟨a,b,u,v,ha,rfl,rfl,t⟩ := ih h
      exact ⟨a,b+1,u,v,by omega,rfl,by simp [z,List.replicate_succ],t⟩

abbrev Price := ℕ → ℤ

def score (p : Price) : ℕ → Bin → ℤ
  | _, [] => 0
  | i, a::u => if a = 1 then score p (i+1) u else p i + score p i u

lemma score_zero (p : Price) (i n : ℕ) (u : Bin) :
    score p i (z n u) = (n:ℤ)*p i + score p i u := by
  induction n with
  | zero => simp [z_zero]
  | succ n ih =>
    rw [show z (n+1) u = 0::z n u by simp [z,List.replicate_succ]]
    simp [score,ih]
    ring

def fee (p : Price) (i j : ℕ) := max (p i) (-p j)

def front (t : List Bool) := t.headD false

def tally (p : Price) : ℕ → ℕ → List ℕ → List Bool → ℤ
  | _, _, [], _ => 0
  | i, j, g::v, t =>
    (g:ℤ)*fee p i j +
    tally p (if front t then i+1 else i) (if front t then j else j+1) v t.tail

lemma dominate (p : Price) (i j a b : ℕ) :
    (a:ℤ)*p i - (b:ℤ)*p j ≤ (↑(a+b:ℕ):ℤ)*fee p i j := by
  have ha := mul_le_mul_of_nonneg_left (le_max_left (p i) (-p j)) (Int.natCast_nonneg a)
  have hb := mul_le_mul_of_nonneg_left (le_max_right (p i) (-p j)) (Int.natCast_nonneg b)
  unfold fee
  push_cast
  linarith

@[simp] lemma marks_zero (m : ℕ) : (List.replicate m (0:Fin 2)).count 1 = 0 :=
  List.count_eq_zero.mpr (by simp)

theorem extract (h : Weave x y (spell gs ++ List.replicate n 0)) :
    ∃ t : List Bool, t.length = gs.length ∧ t.count true = x.count 1 ∧
      t.count false = y.count 1 ∧
      ∀ p i j, score p i x - score p j y ≤
        tally p i j gs t + (n:ℤ)*fee p (i + x.count 1) (j + y.count 1) := by
  induction gs generalizing x y with
  | nil =>
    have h' : Weave x y (z n []) := by simpa [spell,z] using h
    obtain ⟨a,b,u,v,rfl,rfl,rfl,hh⟩ := split_zero h'
    cases hh
    refine ⟨[],rfl,by simp [z],by simp [z],?_⟩
    intro p i j
    rw [score_zero,score_zero]
    simpa [tally,z,score] using dominate p i j a b
  | cons g gs ih =>
    have h' : Weave x y (z g (1::(spell gs ++ List.replicate n 0))) :=
      by simpa [spell,z] using h
    obtain ⟨a,b,u,v,rfl,rfl,rfl,hh⟩ := split_zero h'
    cases hh with
    | left hh =>
      obtain ⟨t,ht,hu,hv,he⟩ := ih hh
      refine ⟨true::t,by simp [ht],by simp [z,hu],
        by simp [z,hv],?_⟩
      intro p i j
      rw [score_zero,score_zero]
      have ht' := add_le_add (dominate p i j a b) (he p (i+1) j)
      simp [score,tally,front,z,add_assoc,add_comm,add_left_comm] at ht' ⊢
      linarith
    | right hh =>
      obtain ⟨t,ht,hu,hv,he⟩ := ih hh
      refine ⟨false::t,by simp [ht],by simp [z,hu],
        by simp [z,hv],?_⟩
      intro p i j
      rw [score_zero,score_zero]
      have ht' := add_le_add (dominate p i j a b) (he p i (j+1))
      simp [score,tally,front,z,add_assoc,add_comm,add_left_comm] at ht' ⊢
      linarith

#print axioms extract
end Shuf.Potential
