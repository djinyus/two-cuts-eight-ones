import CutBase
import Rows

namespace Shuf
open OMA.S_shuffle_square_two_cuts

def NoTriple {α : Type} (w : List α) : Prop :=
  ∀ (u v : List α) (a : α), w ≠ u ++ [a,a,a] ++ v

def Reach (w q : Word) : Prop := Run [] w q ∨ Run [false] w q

theorem Reach.next {w p q : Word} {a : Bool} (hr : Reach w p)
    (e : q = p ++ [a] ∨ p = a :: q) : Reach (w ++ [a]) q := by
  have g : Run p [a] q := by
    rcases e with rfl | rfl
    · exact .step (.push _ _) (.nil _)
    · exact .step (.pop _ _) (.nil _)
  exact hr.imp (·.join g) (·.join g)

namespace Row

variable {r t : Row} {w v : Word} {a : Bool} {rs : List Row}

def Holds (r : Row) (w : Word) : Prop :=
  (∃ x : Word, w = x ++ r.suf) ∧ r.par = w.count true % 2 ∧
  (r.history = none ∨ r.history = some w) ∧ ∀ q ∈ r.bag, Reach w q

theorem start (h : r.goodStart = true) : r.Holds [] := by
  simp only [goodStart,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,
    Bool.or_eq_true] at h
  obtain ⟨⟨⟨s,e⟩,p⟩,b⟩ := h
  refine ⟨⟨[],by simp [s]⟩,by simp [e],Or.inr p,?_⟩
  intro q hq
  rcases b q hq with rfl | rfl
  · exact Or.inl (.nil _)
  · exact Or.inr (.nil _)

theorem evolve (h : r.Holds w) (g : stepOK r a t = true) :
    t.Holds (w ++ [a]) := by
  simp only [stepOK,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,List.all_eq_true,
    List.any_eq_true] at g
  obtain ⟨⟨⟨s,e⟩,p⟩,b⟩ := g
  obtain ⟨⟨x,hx⟩,e₀,p₀,b₀⟩ := h
  refine ⟨?_,?_,?_,?_⟩
  · rcases s with s | s
    · exact ⟨w, by rw [s]⟩
    · exact ⟨x, by simp [hx,s]⟩
  · rw [e,e₀,List.count_append]
    cases a <;> simp
  · rcases p with p | p
    · exact Or.inl p
    · rcases p₀ with p₀ | p₀
      · exact Or.inl (by simp [p,p₀])
      · exact Or.inr (by simp [p,p₀])
  · intro q hq
    obtain ⟨z,hz,hstep⟩ := b q hq
    exact (b₀ z hz).next hstep

theorem advance {i : ℕ} (h : r.Holds w) (g : legal rs r a i = true)
    (nt : NoTriple (w ++ a :: v)) : ∃ t ∈ rs, t.Holds (w ++ [a]) := by
  simp only [legal,Bool.or_eq_true,beq_iff_eq] at g
  rcases g with g | g
  · obtain ⟨x,hx⟩ := h.1
    exact (nt x v a (by simp [hx,g])).elim
  · cases e : rs[i]? with
    | none => simp [e] at g
    | some t =>
      exact ⟨t,List.mem_of_getElem? e,evolve h (by simpa [e] using g)⟩

theorem terminal (h : r.Holds w) (g : r.goodEnd = true)
    (hp : w.count true % 2 = 0) : w = exc ∨ Reach w [] ∨ Reach w [false] := by
  obtain ⟨_,e,p,b⟩ := h
  simp [goodEnd,e,hp] at g
  rcases g with (g | g) | g
  · rcases p with p | p <;> simp [p] at g
    exact Or.inl g
  · exact Or.inr (Or.inl (b _ g))
  · exact Or.inr (Or.inr (b _ g))

theorem sound (h : check rs = true) (nt : NoTriple w)
    (hp : w.count true % 2 = 0) : w = exc ∨ Reach w [] ∨ Reach w [false] := by
  simp only [check,Bool.and_eq_true,List.all_eq_true] at h
  have go : ∀ (u v : Word), ∀ r ∈ rs, Holds r u → w = u ++ v →
      w = exc ∨ Reach w [] ∨ Reach w [false] := by
    intro u v
    induction v generalizing u with
    | nil =>
      intro r hr hr' hw
      rw [List.append_nil] at hw
      subst u
      exact terminal hr' (h.2 r hr).1.1 hp
    | cons a v ih =>
      intro r hr hr' hw
      obtain ⟨⟨_,hl⟩,hq⟩ := h.2 r hr
      have g : legal rs r a (if a then r.right else r.left) = true := by
        cases a
        · exact hl
        · exact hq
      obtain ⟨t,ht,ht'⟩ := advance hr' g (hw ▸ nt : NoTriple (u ++ a::v))
      exact ih (u ++ [a]) t ht ht' (by simp [hw])
  cases rs with
  | nil => simp at h
  | cons r rs =>
    have h₀ : goodStart r = true := by simpa using h.1
    exact go [] w r (by simp) (start h₀) (by simp)

end Row
end Shuf
