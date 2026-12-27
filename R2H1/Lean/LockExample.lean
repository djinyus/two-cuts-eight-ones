import R2H1

/-!
# An example for the single-zero repair question

With x = 1, y = 11 and z = 111110, neither insertion site works on its
own, even if the marking can change. One copy at each site works when
zeros are doubled. Both original input orders give ordinary squares
after a new rotation.
-/

namespace HalfZero.LockExample

open OMA.S_shuffle_square_two_cuts

def x : Word := [1]
def y : Word := [1,1]
def z : Word := [1,1,1,1,1,0]

def red (k : ℕ) := (k+1)/2
def blue (k : ℕ) := k/2
def pay (p : Price) (k : ℕ) := max (p (red k)) (-p (blue k))
def unitPrice (p : Price) := ∀ j, -1 ≤ p j ∧ p j ≤ 1

/-- All upper tests pass. Two tests require incompatible whole placements. -/
theorem locked (W : Word → Price → ℤ) (hn : ∀ p, W [] p = 0)
    (hs : ∀ v a p, W (v ++ [a]) p = W v p + if a = 0 then p (v.count 1) else 0) :
    let v := x ++ y ++ z
    let l := x.count 1
    let r := (x++y).count 1
    let F := fun p => W v (pay p)
    Monotone red ∧ Monotone blue ∧ (∀ k, red k + blue k = k) ∧
    red (v.count 1) = blue (v.count 1) ∧ Odd (v.count 0) ∧
    (∀ p, unitPrice p → 0 ≤ F p + max (pay p l) (pay p r)) ∧
    (∃ p, unitPrice p ∧ F p = 0 ∧ pay p l = -1 ∧ pay p r = 1) ∧
    (∃ q, unitPrice q ∧ F q = 0 ∧ pay q l = 1 ∧ pay q r = -1) := by
  intro v l r F
  have zero (n : ℕ) (p : Price) : W (List.replicate n 1) p = 0 := by
    induction n with
    | zero => exact hn p
    | succ n ih =>
      rw [List.replicate_succ',hs,ih,if_neg (by decide)]
      rfl
  have bill (p : Price) : F p = max (p 4) (-p 4) := by
    change W (List.replicate 8 1 ++ [0]) (pay p) = _
    rw [hs,zero,if_pos rfl,zero_add]
    rfl
  have hl (p : Price) : pay p l = max (p 1) (-p 0) := by
    unfold pay
    rw [show red l = 1 by dsimp only [l]; decide,show blue l = 0 by dsimp only [l]; decide]
  have hr (p : Price) : pay p r = max (p 2) (-p 1) := by
    unfold pay
    rw [show red r = 2 by dsimp only [r]; decide,show blue r = 1 by dsimp only [r]; decide]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro a b hab
    unfold red
    omega
  · intro a b hab
    unfold blue
    omega
  · intro k
    unfold red blue
    omega
  · change red 8 = blue 8
    decide
  · change Odd 1
    exact ⟨0,rfl⟩
  · intro p _
    rw [bill,hl,hr]
    omega
  · let p : Price := fun k => if k = 0 then 1 else if k = 1 then -1 else 0
    refine ⟨p,?_,(bill p).trans ?_,?_,?_⟩
    · intro k
      unfold p
      split_ifs <;> omega
    · rfl
    · rw [hl]; rfl
    · rw [hr]; rfl
  · let q : Price := fun k => if k = 1 then 1 else if k = 2 then -1 else 0
    refine ⟨q,?_,(bill q).trans ?_,?_,?_⟩
    · intro k
      unfold q
      split_ifs <;> omega
    · rfl
    · rw [hl]; rfl
    · rw [hr]; rfl

/-- An odd first separation prevents any marking from paying for the
first zero. The last zero has both ranks equal to four. -/
lemma fails (w : Word) (i : ℕ) (hi : i = 1 ∨ i = 3)
    (hlen : w.length = 10) (ho : w.count 1 = 8)
    (hz : places w 0 = {i,9}) (first : Orbit.level w i = i)
    (last : Orbit.level w 9 = 8) : ¬ Feasible w := by
  rintro ⟨A,hA,hcard,h⟩
  have h₁ := Orbit.rank_split hA (i:=i) (by omega)
  have h₂ := Orbit.rank_split hA (i:=9) (by omega)
  have h₃ := Orbit.places_card w 1
  have h₄ := Finset.card_sdiff_of_subset hA
  have h₅ := Orbit.rank_bound A 9
  have h₆ := Orbit.rank_bound (places w 1 \ A) 9
  obtain ⟨f,_,hf⟩ := Orbit.inject_perm h
  obtain ⟨hm,hc⟩ := hf i (by simp [hz])
  simp only [hz,Finset.mem_insert,Finset.mem_singleton] at hm
  rcases hm with he|he <;> rw [he] at hc <;> omega

theorem neither_site :
    ¬ Feasible (x ++ [0] ++ y ++ z) ∧ ¬ Feasible (x ++ y ++ [0] ++ z) :=
  ⟨fails _ 1 (Or.inl rfl) rfl rfl (by decide) rfl rfl,
   fails _ 3 (Or.inr rfl) rfl rfl (by decide) rfl rfl⟩

/-- At scale two one of the two new zeros goes to each site. -/
theorem half_split : Mix [1,0,1,1,1,0] [1,0,1,1,1,0]
    (expand x ++ [0] ++ expand y ++ [0] ++ expand z) := by
  change Mix _ _ [1,0,1,1,0,1,1,1,1,1,0,0]
  exact .left (.left (.right (.left (.right (.left (.left (.right (.right (.right (.left (.right (.nil))))))))))))

lemma common : Mix [1,0,1,1,1] [1,0,1,1,1] [1,0,1,1,1,0,1,1,1,1] :=
  .left (.left (.right (.left (.left (.right (.left (.right (.right (.right (.nil))))))))))

/-- A different rotation of each input gives the same ordinary square. -/
theorem repaired (w : Word)
    (hw : w = y ++ x ++ [0] ++ z ∨ w = x ++ [0] ++ z ++ y) :
    Blocks (fun u => IsShuffleSquare u ∧ Feasible u) w := by
  rcases hw with rfl | rfl
  · exact prefix_cut (a:=[1,1,1,0,1,1,1,1]) (b:=[1,0]) (c:=[]) rfl
      ⟨common.square,common.feasible⟩
  · exact prefix_cut (a:=[1,0,1,1,1,1]) (b:=[1,0,1,1]) (c:=[]) rfl
      ⟨common.square,common.feasible⟩

end HalfZero.LockExample
