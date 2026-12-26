import Bound
import GapTable
import Ring

/-! Complete any gap with short runs by a short zero block on the left
and a short one block on the right. Five of each always suffice.
-/
namespace Shuf
open OMA.S_shuffle_square_two_cuts

variable {α : Type} {q w r : List α}

theorem init_queue (q : List α) : Run [] q q := by
  induction q using List.reverseRecOn with
  | nil => exact .nil _
  | append_singleton q a ih => exact ih.join (.step (.push _ _) (.nil _))

theorem drain_queue (q : List α) : Run q q [] := by
  induction q with
  | nil => exact .nil _
  | cons a q ih => exact .step (.pop _ _) ih

theorem Run.close (h : Run q w r) : Run [] (q ++ w ++ r) [] :=
  ((init_queue q).join h).join (drain_queue r)

theorem opposite {w : Word} (h : NoTriple w) :
    ∃ i ≤ 5, ∃ j ≤ 5, Run [] (List.replicate i false ++ w ++ List.replicate j true) [] := by
  obtain ⟨i,hi,j,hj,g⟩ := Row.mono_bound gapTable_ok h
  exact ⟨i,hi,j,hj,g.close⟩

theorem opposite_fin {w : Bin} {d e : Fin 2} (he : d ≠ e) (h : NoTriple w) :
    ∃ i ≤ 5, ∃ j ≤ 5, Run [] (List.replicate i d ++ w ++ List.replicate j e) [] := by
  obtain ⟨v,rfl⟩ := relabel d w
  have ee : e = 1-d := by fin_cases d <;> fin_cases e <;> simp_all
  obtain ⟨i,hi,j,hj,g⟩ := opposite h.of_map
  exact ⟨i,hi,j,hj,by simpa [lab,ee] using g.map (lab d)⟩

def sharp : Word := [true,false,true,true,false,true,true,false,false]

theorem no_four :
    NoTriple sharp ∧
    ∀ i ≤ 4, ∀ j ≤ 4,
      ¬ IsShuffleSquare (List.replicate i false ++ sharp ++ List.replicate j true) := by
  constructor
  · intro l r a h
    have := congrArg List.length h
    simp [sharp] at this
    have h' : (sharp.drop l.length).take 3 = [a,a,a] := by simp [h]
    have hl : l.length ≤ 6 := by omega
    generalize l.length = n at hl h'
    interval_cases n <;> cases a <;> revert h' <;> decide +kernel
  · have all : ∀ i : Fin 5, ∀ j : Fin 5,
        test (List.replicate i.val false ++ sharp ++ List.replicate j.val true) [] = false := by
      decide +kernel
    intro i hi j hj g
    have hs := test_iff.mpr ((square_iff_run _).mp g)
    have ht := all ⟨i,by omega⟩ ⟨j,by omega⟩
    exact Bool.false_ne_true (ht.symm.trans hs)

#print axioms opposite_fin
#print axioms no_four
end Shuf
