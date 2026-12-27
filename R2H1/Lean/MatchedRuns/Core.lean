import RunReduction
import Projection

/-! # Constructing two-cut squares from paired runs

A run may be split into several consecutive parts. Each part can occur on
either of the two strands. Interleaving lists of whole parts is sufficient.
-/

namespace HalfZero.Arcs
open OMA.S_shuffle_square_two_cuts Runs

lemma flat {x y w : List Word} (h : Inter x y w) : Mix x.flatten y.flatten w.flatten := by
  induction h with
  | start => exact .nil
  | fst _ ih => exact (one_side _).app ih
  | snd _ ih => exact (one_side _).flip.app ih

variable {w : Word} (a b c : List Word) {s : List Word}

lemma acb (h : w = a.flatten ++ b.flatten ++ c.flatten)
    (k : Inter s s (a ++ c ++ b)) : Blocks IsShuffleSquare w := by
  refine ⟨_,_,_,h,Equiv.swap 1 2,?_⟩
  simp only [List.ofFn_succ,List.ofFn_zero]
  change IsShuffleSquare [a.flatten,c.flatten,b.flatten].flatten
  simpa using (flat k).square

lemma bac (h : w = a.flatten ++ b.flatten ++ c.flatten)
    (k : Inter s s (b ++ a ++ c)) : Blocks IsShuffleSquare w := by
  exact prefix_cut h (by simpa using (flat k).square)

lemma cba (h : w = a.flatten ++ b.flatten ++ c.flatten)
    (k : Inter s s (c ++ b ++ a)) : Blocks IsShuffleSquare w := by
  refine ⟨_,_,_,h,Equiv.swap 0 2,?_⟩
  simp only [List.ofFn_succ,List.ofFn_zero]
  change IsShuffleSquare [c.flatten,b.flatten,a.flatten].flatten
  simpa using (flat k).square

def Twelve (a b c d e f g h i j k l : ℕ) :=
  Blocks IsShuffleSquare (run 0 a ++ run 1 g ++ run 0 b ++ run 1 h ++ run 0 c ++
    run 1 i ++ run 0 d ++ run 1 j ++ run 0 e ++ run 1 k ++ run 0 f ++ run 1 l)

end HalfZero.Arcs

namespace HalfZero.Arcs
open OMA.S_shuffle_square_two_cuts Projection

def changes (c : Bit) : Word → ℕ
  | [] => 0
  | x :: w => changes x w + if c = x then 0 else 1

/-- Count the maximal nonempty constant subwords. -/
def runCount : Word → ℕ
  | [] => 0
  | x :: w => changes x w + 1

def bands (c : Bit) : List ℕ → Word
  | [] => []
  | k :: ks => run c k ++ bands (complement c) ks

lemma empty_bands (n : ℕ) (c : Bit) : bands c (List.replicate n 0) = [] := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,bands,ih]
    rfl

lemma padded (w : Word) (c : Bit) (n : ℕ) (h : changes c w ≤ n) :
    ∃ ks : List ℕ, ks.length = n + 1 ∧ w = bands c ks := by
  induction w generalizing c n with
  | nil =>
    exact ⟨List.replicate _ 0,List.length_replicate,(empty_bands _ _).symm⟩
  | cons x w ih =>
    rw [changes] at h
    by_cases e : c = x
    · subst c
      obtain ⟨ks,hs,hw⟩ := ih x n (by omega)
      rcases ks with _ | ⟨k,ks⟩
      · simp at hs
      refine ⟨(k+1)::ks,hs,?_⟩
      rw [hw,bands,bands]
      simp only [run,List.replicate_succ,List.cons_append]
    · rw [if_neg e] at h
      have ex : complement c = x := by fin_cases c <;> fin_cases x <;> first | rfl | contradiction
      obtain ⟨ks,hs,hw⟩ := ih x (n-1) (by omega)
      rcases ks with _ | ⟨k,ks⟩
      · simp at hs
      refine ⟨0::(k+1)::ks,by simp only [List.length_cons] at hs ⊢; omega,?_⟩
      rw [bands,ex,bands,hw,bands]
      simp only [run,List.replicate_succ,List.replicate_zero,List.nil_append,List.cons_append]

lemma swap_bands (ks : List ℕ) (c : Bit) :
    (bands c ks).map complement = bands (complement c) ks := by
  induction ks generalizing c with
  | nil => rfl
  | cons k ks ih =>
    rw [bands,bands,List.map_append,exchange_run,ih]

lemma swap_square {w : Word} (h : Blocks IsShuffleSquare w) :
    Blocks IsShuffleSquare (w.map complement) :=
  through_blocks (fun u => u.map complement) (fun _ _ => List.map_append) h
    (fun u => (exchange u).mpr)

lemma small_runs {n : ℕ}
    (hs : ∀ ks : List ℕ, ks.length = n + 1 → (∀ d, Even ((bands 0 ks).count d)) →
      Blocks IsShuffleSquare (bands 0 ks))
    (w : Word) (he : ∀ d, Even (w.count d)) (h : runCount w ≤ n+1) :
    Blocks IsShuffleSquare w := by
  have rep : ∃ (c : Bit) (ks : List ℕ), ks.length = n+1 ∧ w = bands c ks := by
    cases w with
    | nil => exact ⟨0,List.replicate _ 0,List.length_replicate,(empty_bands _ _).symm⟩
    | cons x w =>
      exact ⟨x,padded (x::w) x n (by simpa [changes,runCount] using h)⟩
  obtain ⟨c,ks,hk,rfl⟩ := rep
  fin_cases c
  · exact hs ks hk he
  · have eq : (bands 1 ks).map complement = bands 0 ks := swap_bands ks 1
    have hh : ∀ d, Even ((bands 0 ks).count d) := by
      intro d
      rw [← eq]
      fin_cases d
      · change Even (((bands 1 ks).map complement).count 0)
        rw [← complement_count,invert]
        exact he _
      · change Even (((bands 1 ks).map complement).count 1)
        rw [complement_count]
        exact he _
    have ht := swap_square (hs ks hk hh)
    rw [← eq,invert] at ht
    exact ht

lemma price_of_ordinary {w : Word} (h : Blocks IsShuffleSquare w) :
    Blocks Feasible w := by
  obtain ⟨a,b,c,e,p,hp⟩ := h
  exact ⟨a,b,c,e,p,feasible_of_square hp⟩

end HalfZero.Arcs
