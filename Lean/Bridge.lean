import Attach

/-!
Rotation at position 0, 1 or 2 for every even doubly binary word.
The first letter may in fact be arbitrary. The no-triple hypothesis
is needed only after removing that letter.
-/

namespace Shuf
open OMA.S_shuffle_square_two_cuts

abbrev Bin := List (Fin 2)

def lab (d : Fin 2) (a : Bool) : Fin 2 := if a then 1-d else d

theorem relabel (d : Fin 2) (w : Bin) : ∃ v : Word, w = v.map (lab d) := by
  induction w with
  | nil => exact ⟨[],rfl⟩
  | cons a t ih =>
    obtain ⟨v,rfl⟩ := ih
    obtain ⟨b,rfl⟩ : ∃ b, a = lab d b := by fin_cases a <;> fin_cases d <;> decide
    exact ⟨b::v,rfl⟩

theorem count_lab (d : Fin 2) (b : Bool) (v : Word) :
    (v.map (lab d)).count (lab d b) = v.count b := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    rw [List.map_cons,List.count_cons,List.count_cons,ih]
    have : (lab d a == lab d b) = (a == b) := by fin_cases d <;> cases a <;> cases b <;> decide
    rw [this]

theorem NoTriple.of_map {α β : Type} {v : List α} {f : α → β}
    (h : NoTriple (v.map f)) : NoTriple v := by
  rintro a b c rfl
  exact h (a.map f) (b.map f) (f c) (by simp)

theorem NoTriple.tail {α : Type} {w : List α} {d : α} (h : NoTriple (d::w)) :
    NoTriple w := by
  rintro a b c rfl
  exact h (d::a) b c rfl

theorem short_rotation {d : Fin 2} {w : Bin}
    (he : ∀ a, Even ((d::w).count a)) (ht : NoTriple w) :
    ∃ x y : Bin, d::w = x ++ y ∧ x.length ≤ 2 ∧ IsShuffleSquare (y ++ x) := by
  obtain ⟨v,rfl⟩ := relabel d w
  have hp (b : Bool) : ((false::v).count b) % 2 = 0 := by
    rw [← count_lab d b]
    exact Nat.even_iff.mp (he (lab d b))
  have h₀ := hp false
  have h₁ := hp true
  simp at h₀ h₁
  rcases ends_odd ht.of_map h₁ (by omega) with rfl | g | g
  · refine ⟨[d,lab d true],exc.tail.map (lab d),rfl,by simp,?_⟩
    rw [square_iff_run]
    simpa [lab] using exc_repair.1.map (lab d)
  · refine ⟨[],d::v.map (lab d),rfl,by simp,?_⟩
    rw [List.append_nil,square_iff_run]
    simpa [lab] using g.map (lab d)
  · refine ⟨[d],v.map (lab d),rfl,by simp,?_⟩
    rw [square_iff_run]
    simpa [lab] using g.map (lab d)

theorem doubly_binary {w : Bin} (he : ∀ a, Even (w.count a)) (ht : NoTriple w) :
    ∃ x y : Bin, w = x ++ y ∧ x.length ≤ 2 ∧ IsShuffleSquare (y ++ x) := by
  cases w with
  | nil => exact ⟨[],[],rfl,by decide, (square_iff_run _).mpr (.nil _)⟩
  | cons d w => exact short_rotation he ht.tail

#print axioms short_rotation
#print axioms doubly_binary
end Shuf
