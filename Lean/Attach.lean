import Machine
import Cert
import Packet

/-!
The leading zero may instead be saved for the end. The short
exception is the only word with odd zero count for which neither
choice works. With a longer initial zero block, at most one zero
has to be retained at the start.
-/
namespace Shuf
open OMA.S_shuffle_square_two_cuts

theorem endpoints {w : Word} (h : NoTriple w) (h₁ : w.count true % 2 = 0) :
    w = exc ∨ Reach w [] ∨ Reach w [false] :=
  Row.sound certificate_ok h h₁

theorem ends_odd {w : Word} (h : NoTriple w) (h₁ : w.count true % 2 = 0)
    (h₀ : w.count false % 2 = 1) :
    w = exc ∨ Run [] (false::w) [] ∨ Run [] (w++[false]) [] := by
  rcases endpoints h h₁ with e | (p | p) | (p | p)
  · exact Or.inl e
  · have := p.count false
    simp [h₀] at this
  · exact Or.inr (Or.inl (.step (.push _ _) p))
  · exact Or.inr (Or.inr (p.join (.step (.pop _ _) (.nil _))))
  · have := p.count false
    simp at this
    omega

theorem ends_even {w : Word} (h : NoTriple w) (h₁ : w.count true % 2 = 0)
    (h₀ : w.count false % 2 = 0) :
    Run [] w [] ∨ Run [] (false::w++[false]) [] := by
  rcases endpoints h h₁ with e | (p | p) | (p | p)
  · subst w
    have : exc.count false % 2 ≠ 0 := by decide +kernel
    exact (this h₀).elim
  · exact Or.inl p
  · have := p.count false
    simp at this
    omega
  · have := p.count false
    simp [h₀] at this
  · exact Or.inr (.step (.push _ _) (p.join (.step (.pop _ _) (.nil _))))

theorem odd_exception_iff {w : Word} (h : NoTriple w) (h₁ : w.count true % 2 = 0)
    (h₀ : w.count false % 2 = 1) :
    (¬ IsShuffleSquare (false::w) ∧ ¬ IsShuffleSquare (w++[false])) ↔ w = exc := by
  refine ⟨?_,fun e => e.symm ▸ exc_negative⟩
  rw [square_iff_run,square_iff_run]
  intro hw
  exact (ends_odd h h₁ h₀).resolve_right (fun g => g.elim hw.1 hw.2)

theorem padded {w : Word} {k : ℕ} (h : NoTriple w) (h₁ : w.count true % 2 = 0)
    (h₀ : (k + w.count false) % 2 = 0) (hk : 2 ≤ k) :
    Run [] (w ++ List.replicate k false) [] ∨
    Run [] (false::w ++ List.replicate (k-1) false) [] := by
  by_cases e : k % 2 = 0
  · rcases ends_even h h₁ (by omega) with p|p
    · left
      have g := extra p false (k/2)
      rwa [show 2*(k/2) = k by omega] at g
    · right
      rw [show k-1 = 2*((k-2)/2)+1 by omega,List.replicate_succ]
      simpa using extra p false ((k-2)/2)
  · rcases ends_odd h h₁ (by omega) with rfl|p|p
    · right
      rw [show k-1 = 2*((k-3)/2)+2 by omega,List.replicate_succ,List.replicate_succ]
      simpa using extra exc_repair.2 false ((k-3)/2)
    · right
      rw [show k-1 = 2*(k/2) by omega]
      exact extra p false (k/2)
    · left
      have g := extra p false (k/2)
      rw [List.append_assoc,List.singleton_append] at g
      have eq : List.replicate k false = false :: List.replicate (2*(k/2)) false := by
        conv =>
          lhs
          rw [show k = 2*(k/2)+1 by omega,List.replicate_succ]
      rwa [eq]

#print axioms endpoints
#print axioms odd_exception_iff
#print axioms padded
end Shuf
