import Ring

/-! No shuffle-square rotation. Use forward reachability and prune any
queue that cannot be discharged in the available positions. -/
namespace Shuf
open OMA.S_shuffle_square_two_cuts
section
variable {α : Type} {q w z x y : List α}

theorem Weave.right_sub (h : Weave x y w) : y.Sublist w := by
  induction h with
  | nil => exact .slnil
  | left _ ih => exact .cons _ ih
  | right _ ih => exact .cons_cons _ ih

lemma sublist_before (h : (q++z).Sublist w) :
    q.Sublist (w.take (w.length-z.length)) := by
  induction w generalizing q with
  | nil =>
    have := h.length_le
    simp at this
    simp [this.1]
  | cons a w ih =>
    cases q with
    | nil => simp
    | cons b q =>
      have e := h.length_le
      simp only [List.length_append,List.length_cons] at e
      rw [List.length_cons,show w.length + 1 - z.length = w.length - z.length + 1 by omega,
        List.take_succ_cons]
      rw [List.cons_append] at h
      cases h with
      | cons a h => exact .cons _ (ih h)
      | cons_cons a h => exact .cons_cons _ (ih h)

lemma Run.before (h : Run q w []) :
    q.Sublist (w.take ((w.length+q.length)/2)) := by
  obtain ⟨z,hz⟩ := h.spell
  have he := hz.size
  rw [List.length_append] at he
  rw [show (w.length+q.length)/2 = w.length-z.length by omega]
  exact sublist_before hz.right_sub


end

namespace Check

def moves (a : Fin 2) (w q : Bin) : List Bin :=
  (if (q ++ [a]).isSublist (w.take ((w.length+(q ++ [a]).length)/2))
   then [q ++ [a]] else []) ++
  (match q with
   | [] => []
   | b::t => if a == b then [t] else [])

def possible : Bin → List Bin → Bool
  | [], s => s.contains []
  | a::w, s => possible w (s.flatMap (moves a w)).dedup

theorem finds {q w : Bin} {s : List Bin} (hs : q ∈ s) (h : Run q w []) :
    possible w s = true := by
  induction w generalizing q s with
  | nil =>
    cases h
    simpa [possible] using hs
  | cons a w ih =>
    cases h with
    | @step _ r _ _ _ e f =>
      rw [possible]
      refine ih (q:=r) ?_ f
      apply List.mem_dedup.mpr
      refine List.mem_flatMap.mpr ⟨q,hs,?_⟩
      unfold moves
      rw [List.mem_append]
      cases e with
      | push =>
        left
        rw [if_pos (List.isSublist_iff_sublist.mpr f.before)]
        simp
      | pop =>
        right
        simp

def nonrotating (w : Bin) : Bool :=
  (List.range (w.length+1)).all fun i => !(possible (w.drop i ++ w.take i) [[]])

theorem sound {w : Bin} (h : nonrotating w = true) : ¬ RotOK w := by
  rintro ⟨x,y,rfl,hxy⟩
  have hx := List.all_eq_true.mp h x.length
    (List.mem_range.mpr (by simp))
  have g : possible (y ++ x) [[]] = true :=
    finds (by simp) ((square_iff_run _).mp hxy)
  simp [g] at hx

#print axioms sound
end Check
end Shuf
