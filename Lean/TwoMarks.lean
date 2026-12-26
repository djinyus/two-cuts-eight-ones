import Coverage
import Packet

namespace Shuf
open OMA.S_shuffle_square_two_cuts
variable {α : Type} {q t : List α}

theorem push_many (t q : List α) : Run t q (t++q) := by
  induction q generalizing t with
  | nil => simpa using Run.nil t
  | cons a q ih =>
    exact .step (.push _ _) (by simpa using ih (t++[a]))

theorem pop_many (q t : List α) : Run (q++t) q t := by
  induction q with
  | nil => exact .nil _
  | cons a q ih => exact .step (.pop _ _) ih

def Cut2 (w : Bin) : Prop :=
  ∃ a b c : Bin, w = a ++ b ++ c ∧
    (IsShuffleSquare (b ++ a ++ c) ∨ IsShuffleSquare (a ++ c ++ b) ∨
     IsShuffleSquare (c ++ b ++ a))

theorem reverse_square {w : Bin} (h : IsShuffleSquare w) : IsShuffleSquare w.reverse := by
  rw [square_iff_run] at h ⊢
  exact h.back

theorem Cut2.reverse {w : Bin} (h : Cut2 w) : Cut2 w.reverse := by
  obtain ⟨a,b,c,rfl,hs⟩ := h
  refine ⟨c.reverse,b.reverse,a.reverse,by simp,?_⟩
  rcases hs with h|h|h
  · exact Or.inr (Or.inl (by simpa using reverse_square h))
  · exact Or.inl (by simpa using reverse_square h)
  · exact Or.inr (Or.inr (by simpa using reverse_square h))

namespace Gaps

variable {a b c d e f g h i q : ℕ}

theorem two_forward (h : a ≤ b) :
    Run [] (two a b) (List.replicate (b-a) 0) := by
  let A : Bin := List.replicate a 0
  let X : Bin := List.replicate (b-a) 0
  have p := push_many ([]:Bin) (A++[1])
  have t := (pop_many A [1]).join ((push_many [1] X).join
    (show Run ([1]++X) [1] X from .step (.pop _ _) (.nil _)))
  have eq : List.replicate b (0 : Fin 2) = A ++ X := by
    unfold A X
    rw [← List.replicate_add,Nat.add_sub_of_le h]
  simpa only [two,z,eq,A,X,List.nil_append,List.append_assoc,List.singleton_append]
    using p.join t

theorem two_backward (h : b ≤ a) :
    Run (List.replicate ((a-b)%2) 0) (two a b) [] := by
  let Z := fun n => List.replicate n (0:Fin 2)
  let q := (a-b)%2
  let k := (a-b)/2
  have p : Run (Z q) (Z q) [] := by simpa using pop_many (Z q) []
  have t : Run ([]:Bin) (Z b++[1]) (Z b++[1]) := push_many [] _
  have g : Run (Z b++[1]) (Z b++[1]) [] := by simpa using pop_many (Z b++[1]) []
  have eq : List.replicate a (0:Fin 2) = Z q ++ Z (2*k) ++ Z b := by
    unfold Z
    rw [← List.replicate_add,← List.replicate_add]
    unfold q k
    congr 1
    omega
  simpa only [two,z,eq,Z,q,List.append_assoc,List.singleton_append] using
    (p.join (doubles _ k)).join (t.join g)

theorem right_buffer {u v : Bin} (g : Run [] u (List.replicate q 0))
    (p : Buffer q v) : Cut2 (u++v) := by
  obtain ⟨b,c,rfl,r⟩ := p
  refine ⟨u,b,c,by simp,Or.inr (Or.inl ?_)⟩
  rw [square_iff_run,List.append_assoc]
  exact g.join r

theorem left_buffer {u v : Bin} (g : Run (List.replicate q 0) u [])
    (p : Buffer q v.reverse) : Cut2 (u++v) := by
  obtain ⟨b,c,hv,r⟩ := p
  have hv' : v = c.reverse ++ b.reverse := by
    simpa using congrArg List.reverse hv
  refine ⟨u,c.reverse,b.reverse,by simp [hv'],Or.inr (Or.inr ?_)⟩
  rw [square_iff_run]
  exact Run.join (by simpa using r.back) g

end Gaps
end Shuf
