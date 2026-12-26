import CutBase
import Rows

/-! Small exact tests and padding by even blocks. -/
namespace Shuf
open OMA.S_shuffle_square_two_cuts

variable {α : Type} {q w : List α}

section
variable [DecidableEq α]

def test : List α → List α → Bool
  | [], q => q.isEmpty
  | a::v, q =>
    (match q with
    | b::t => (a == b) && test v t
    | [] => false) || test v (q++[a])

theorem test_iff : test w q = true ↔ Run q w [] := by
  induction w generalizing q with
  | nil =>
    constructor
    · cases q <;> simp [test]
      exact .nil _
    · intro h
      cases h
      rfl
  | cons a w ih =>
    rw [test.eq_def, Bool.or_eq_true]
    constructor
    · rintro (h|h)
      · cases q with
        | nil => contradiction
        | cons b t =>
          obtain ⟨hb,hf⟩ := Bool.and_eq_true_iff.mp h
          obtain rfl := eq_of_beq hb
          exact .step (.pop _ _) (ih.mp hf)
      · exact .step (.push _ _) (ih.mp h)
    · intro h
      cases h with
      | step e f =>
        cases e with
        | push => exact Or.inr (ih.mpr f)
        | pop => exact Or.inl (Bool.and_eq_true_iff.mpr ⟨by simp,ih.mpr f⟩)

end

theorem doubles (a : α) (m : ℕ) : Run [] (List.replicate (2*m) a) [] := by
  induction m with
  | zero => exact .nil _
  | succ m ih =>
    rw [Nat.mul_succ,List.replicate_succ,List.replicate_succ]
    exact .step (.push _ _) (.step (.pop _ _) ih)

theorem extra (h : Run [] w []) (a : α) (m : ℕ) :
    Run [] (w ++ List.replicate (2*m) a) [] :=
  h.join (doubles a m)

theorem exc_negative : ¬ IsShuffleSquare (false::exc) ∧ ¬ IsShuffleSquare (exc++[false]) := by
  simp only [square_iff_run,← test_iff]
  decide +kernel

theorem exc_repair : Run [] (exc.tail ++ [false,true]) [] ∧ Run [] (false::exc++[false,false]) [] := by
  simp only [← test_iff]
  decide +kernel

#print axioms exc_negative
#print axioms exc_repair

end Shuf
