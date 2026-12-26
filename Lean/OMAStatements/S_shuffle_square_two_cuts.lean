import Mathlib

/-!
Definitions adapted from the Left to Solve formalization by @nlhoahiep (Apache-2.0).
The target is recorded here as a proposition, with no asserted proof.
See NOTICE for the original source and attribution.
-/

namespace OMA.S_shuffle_square_two_cuts

/-- The letters of `w` at the positions in `S`, in order. -/
def pick {α : Type*} (w : List α) (S : Finset ℕ) : List α :=
  ((List.range w.length).filter (· ∈ S)).filterMap fun i => w[i]?

/-- `w` is a shuffle square: its positions split into two sets spelling the same word. -/
def IsShuffleSquare {α : Type*} [DecidableEq α] (w : List α) : Prop :=
  ∃ S : Finset ℕ, pick w S = pick w ((Finset.range w.length) \ S)

/-- Every binary word with an even number of each letter can be cut into three pieces that,
rearranged, form a shuffle square. -/
def Conjecture : Prop := ∀ w : List (Fin 2), (∀ c, Even (w.count c)) →
    ∃ a b c : List (Fin 2), w = a ++ b ++ c ∧ ∃ σ : Equiv.Perm (Fin 3),
      IsShuffleSquare (List.ofFn fun i => ![a, b, c] (σ i)).flatten

end OMA.S_shuffle_square_two_cuts
