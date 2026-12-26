import PotBound

namespace Shuf.Potential

/-! A small collection of prices suffices. They are hints only.
All choices of which copy receives each mark are checked. -/

def candidates : List (List ℤ) := [
  [0,0,0,-1,1], [0,0,0,1,-1], [0,-1,1,-1,0], [0,1,-1,1,0],
  [-1,1,1,0,-1], [1,-1,-1,0,1], [-1,-1,1,1,1], [1,1,-1,-1,-1],
  [-1,0,-1,1,1], [1,0,1,-1,-1], [-1,1,0,1,-1], [1,-1,0,-1,-1],
  [-1,-1,1,0,-1], [-1,1,-1,0,-1], [-1,-1,-1,1,-1], [-1,1,1,-1,-1]]

def price (v : List ℤ) (i : ℕ) := max (-1) (min 1 (v[i]?.getD 0))

def assignments : ℕ → List (List Bool)
  | 0 => [[]]
  | n+1 => (assignments n).map (true :: ·) ++ (assignments n).map (false :: ·)

lemma assignments_mem (t : List Bool) : t ∈ assignments t.length := by
  induction t with
  | nil => simp [assignments]
  | cons c t ih => cases c <;> simp [assignments,ih]

def check (s : ℕ) (u : List ℕ) : Bool :=
  (assignments (u.length+1)).all fun t =>
    (!(t.count true == t.count false)) ||
      (candidates.any fun v => decide (ceiling (price v) s u t < 0))

lemma barrier_check {s : ℕ} {u : List ℕ} (h : check s u = true) : Barrier s u := by
  intro t ht he
  have hm := assignments_mem t
  rw [ht] at hm
  obtain ⟨v,_,hv⟩ : ∃ v ∈ candidates, ceiling (price v) s u t < 0 := by
    simpa [he] using List.all_eq_true.mp h t hm
  refine ⟨price v,?_,hv⟩
  intro i
  unfold price
  omega

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
theorem barrier0 : Barrier 9 [5,0,9,2,1,0,0] :=
  barrier_check (by decide +kernel)

theorem barrier1 : Barrier 5 [0,9,2,1,0,0,9] :=
  barrier_check (by decide +kernel)

theorem barrier2 : Barrier 0 [9,2,1,0,0,9,5] :=
  barrier_check (by decide +kernel)

theorem barrier3 : Barrier 9 [2,1,0,0,9,5,0] :=
  barrier_check (by decide +kernel)

theorem barrier4 : Barrier 2 [1,0,0,9,5,0,9] :=
  barrier_check (by decide +kernel)

theorem barrier5 : Barrier 1 [0,0,9,5,0,9,2] :=
  barrier_check (by decide +kernel)

theorem barrier6 : Barrier 0 [0,9,5,0,9,2,1] :=
  barrier_check (by decide +kernel)

theorem barrier7 : Barrier 0 [9,5,0,9,2,1,0] :=
  barrier_check (by decide +kernel)

#print axioms barrier7
end Shuf.Potential
