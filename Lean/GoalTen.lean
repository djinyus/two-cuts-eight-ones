import Ten
import Minimum

namespace Shuf
open OMA.S_shuffle_square_two_cuts
variable {w : Bin}

theorem Cut2.map (f : Fin 2 → Fin 2) (h : Cut2 w) : Cut2 (w.map f) := by
  obtain ⟨a,b,c,rfl,hs⟩ := h
  refine ⟨a.map f,b.map f,c.map f,by simp,?_⟩
  simp only [square_iff_run] at hs ⊢
  rcases hs with g|g|g
  · exact Or.inl (by simpa using g.map f)
  · exact Or.inr (Or.inl (by simpa using g.map f))
  · exact Or.inr (Or.inr (by simpa using g.map f))

lemma count_swap (f : Equiv.Perm (Fin 2)) (v : Bin) (b : Fin 2) :
    (v.map f).count (f b) = v.count b := by
  induction v with
  | nil => rfl
  | cons a t ih =>
    rw [List.map_cons,List.count_cons,List.count_cons,ih]
    simp

theorem Cut2.realize (ht : Cut2 w) :
    ∃ a b c : List (Fin 2), w = a ++ b ++ c ∧ ∃ σ : Equiv.Perm (Fin 3),
      IsShuffleSquare (List.ofFn fun i => ![a, b, c] (σ i)).flatten := by
  obtain ⟨a,b,c,hw,hs⟩ := ht
  refine ⟨a,b,c,hw,?_⟩
  rcases hs with h|h|h
  · refine ⟨Equiv.swap 0 1, ?_⟩
    simp only [List.ofFn_succ,List.ofFn_zero]
    change IsShuffleSquare [b,a,c].flatten
    simpa using h
  · refine ⟨Equiv.swap 1 2, ?_⟩
    simp only [List.ofFn_succ,List.ofFn_zero]
    change IsShuffleSquare [a,c,b].flatten
    simpa using h
  · refine ⟨Equiv.swap 0 2, ?_⟩
    simp only [List.ofFn_succ,List.ofFn_zero]
    change IsShuffleSquare [c,b,a].flatten
    simpa using h

theorem minority_ten (he : ∀ a, Even (w.count a)) {d : Fin 2} (h : w.count d ≤ 10) :
    Cut2 w := by
  let f := Equiv.swap d (1:Fin 2)
  have he' : ∀ a, Even ((w.map f).count a) := by
    intro a
    obtain ⟨b,rfl⟩ := f.surjective a
    exact (count_swap f w b).symm ▸ he b
  have hd : (w.map f).count 1 ≤ 10 := by
    have hg := count_swap f w d
    rw [show f d = 1 from Equiv.swap_apply_left _ _] at hg
    omega
  simpa [List.map_map,Function.comp_def] using
    (at_most_ten he' hd).map f.symm

/-- Two cuts with at most ten occurrences of either letter, in
the precise notation of the Left to Solve statement. -/
theorem goal_ten (w : List (Fin 2)) (he : ∀ c, Even (w.count c))
    (h : ∃ c, w.count c ≤ 10) :
    ∃ a b c : List (Fin 2), w = a ++ b ++ c ∧ ∃ σ : Equiv.Perm (Fin 3),
      IsShuffleSquare (List.ofFn fun i => ![a, b, c] (σ i)).flatten := by
  obtain ⟨d,h⟩ := h
  exact (minority_ten he h).realize

#print axioms goal_ten
end Shuf
