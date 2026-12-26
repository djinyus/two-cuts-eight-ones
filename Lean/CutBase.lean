import OMAStatements.S_shuffle_square_two_cuts

/-! # Exact connection between two selected subsequences and a shuffle -/
namespace Shuf
open OMA.S_shuffle_square_two_cuts
variable {α : Type} {x y w : List α}

inductive Weave : List α → List α → List α → Prop
  | nil : Weave [] [] []
  | left {a : α} {x y w} : Weave x y w → Weave (a::x) y (a::w)
  | right {a : α} {x y w} : Weave x y w → Weave x (a::y) (a::w)

theorem Weave.flip (h : Weave x y w) : Weave y x w := by
  induction h with
  | nil => exact .nil
  | left _ ih => exact .right ih
  | right _ ih => exact .left ih

theorem Weave.size (h : Weave x y w) : w.length = x.length+y.length := by
  induction h <;> simp only [List.length_cons,List.length_nil] <;> omega

def select (w : List α) (f : ℕ → Bool) : List α :=
  ((List.range w.length).filter f).filterMap fun i => w[i]?

theorem select_cons (a : α) (w : List α) (f : ℕ → Bool) :
    select (a::w) f = if f 0 then a :: select w (f ∘ Nat.succ) else select w (f ∘ Nat.succ) := by
  cases h : f 0 <;> simp [select,List.range_succ_eq_map,h,List.filter_map,
    List.filterMap_map,Function.comp_def]

theorem selected (w : List α) (f : ℕ → Bool) :
    Weave (select w f) (select w (fun i => !(f i))) w := by
  induction w generalizing f with
  | nil => simp [select]; exact .nil
  | cons a w ih =>
    rw [select_cons,select_cons]
    cases h : f 0
    · exact .right (ih (f ∘ Nat.succ))
    · exact .left (ih (f ∘ Nat.succ))

def headBit (b : Bool) (f : ℕ → Bool) : ℕ → Bool
  | 0 => b
  | i+1 => f i

theorem Weave.bits (h : Weave x y w) :
    ∃ f : ℕ → Bool, select w f = x ∧ select w (fun i => !(f i)) = y := by
  induction h with
  | nil => exact ⟨fun _ => false,rfl,rfl⟩
  | left _ ih =>
    obtain ⟨f,rfl,rfl⟩ := ih
    refine ⟨headBit true f,?_,?_⟩ <;> rw [select_cons] <;> rfl
  | right _ ih =>
    obtain ⟨f,rfl,rfl⟩ := ih
    refine ⟨headBit false f,?_,?_⟩ <;> rw [select_cons] <;> rfl

theorem pick_select (w : List α) (S : Finset ℕ) (f : ℕ → Bool)
    (hf : ∀ i < w.length, (i ∈ S ↔ f i = true)) : pick w S = select w f := by
  unfold pick select
  congr 1
  apply List.filter_congr
  intro i hi
  simp [hf i (List.mem_range.mp hi)]

theorem square_iff_weave [DecidableEq α] (w : List α) :
    IsShuffleSquare w ↔ ∃ x : List α, Weave x x w := by
  constructor
  · rintro ⟨S,hS⟩
    let f : ℕ → Bool := fun i => decide (i ∈ S)
    have h := selected w f
    rw [pick_select w S f (fun i _ => by simp [f]),
      pick_select w _ (fun i => !(f i)) (fun i hi => by simp [f,hi])] at hS
    rw [hS] at h
    exact ⟨_,h⟩
  · rintro ⟨x,h⟩
    obtain ⟨f,h₁,h₂⟩ := h.bits
    let S := (Finset.range w.length).filter (fun i => f i)
    refine ⟨S,?_⟩
    rw [pick_select w S f (fun i hi => by simp [S,hi]),
      pick_select w _ (fun i => !(f i)) (fun i hi => by simp [S,hi]),h₁,h₂]

/- Use the FIFO characterization of shuffle squares, as in Buss & Soltys
(doi:10.1016/j.jcss.2013.11.002). Here the queue may empty mid-word. -/
variable {a : α} {q r s : List α}

inductive Move : List α → α → List α → Prop
  | push (q : List α) (a : α) : Move q a (q ++ [a])
  | pop (q : List α) (a : α) : Move (a::q) a q

inductive Run : List α → List α → List α → Prop
  | nil (q : List α) : Run q [] q
  | step {q r s : List α} {a : α} {w : List α} : Move q a r → Run r w s → Run q (a::w) s

theorem Move.back (h : Move q a r) : Move r.reverse a q.reverse := by
  cases h with
  | push => simpa using Move.pop q.reverse a
  | pop => simpa using Move.push r.reverse a

theorem Run.join (h : Run q x r) (g : Run r y s) : Run q (x++y) s := by
  induction h with
  | nil => exact g
  | step e _ ih => exact .step e (ih g)

theorem Run.cut (h : Run q (x++y) s) : ∃ r, Run q x r ∧ Run r y s := by
  induction x generalizing q with
  | nil => exact ⟨q,.nil _,h⟩
  | cons a x ih =>
    cases h with
    | step e f =>
      obtain ⟨r,h1,h2⟩ := ih f
      exact ⟨r,.step e h1,h2⟩

theorem Run.back (h : Run q x r) : Run r.reverse x.reverse q.reverse := by
  induction h with
  | nil => exact .nil _
  | step e _ ih =>
    rw [List.reverse_cons]
    exact ih.join (.step e.back (.nil _))

/-- The letters left to pop are the initial queue followed by all future pushes. -/
theorem Run.spell (h : Run q w []) : ∃ x : List α, Weave x (q++x) w := by
  induction w generalizing q with
  | nil => cases h; exact ⟨[],.nil⟩
  | cons a w ih =>
    cases h with
    | step e f =>
      obtain ⟨x,hx⟩ := ih f
      cases e with
      | push q a =>
        rw [List.append_assoc] at hx
        exact ⟨a::x,.left hx⟩
      | pop q a => exact ⟨x,.right hx⟩

theorem finish (h : Weave x (q++x) w) : Run q w [] := by
  induction w generalizing q x with
  | nil =>
    have : 0 = x.length+(q.length+x.length) := by simpa using h.size
    have := List.length_eq_zero_iff.mp (show q.length = 0 by omega)
    rw [this]
    exact .nil _
  | cons a w ih =>
    generalize hy : q++x = y at h
    cases h with
    | @left a x y w h =>
      subst y
      apply Run.step (.push q a)
      exact ih (x:=x) (by simpa using h)
    | @right a x y w h =>
      cases q with
      | nil =>
        simp only [List.nil_append] at hy
        subst x
        apply Run.step (.push [] a)
        exact ih (x:=y) (by simpa using h.flip)
      | cons b q =>
        simp only [List.cons_append,List.cons.injEq] at hy
        obtain ⟨rfl,rfl⟩ := hy
        exact .step (.pop _ _) (ih h)

theorem square_iff_run [DecidableEq α] (w : List α) :
    IsShuffleSquare w ↔ Run [] w [] := by
  rw [square_iff_weave]
  constructor
  · rintro ⟨x,h⟩
    exact finish (x:=x) h
  · intro h
    exact h.spell

/-- At every cut, forward and reverse processing must reach mutually
reversed queues. A meeting at just one cut is also sufficient. -/
theorem square_iff_meet [DecidableEq α] (x y : List α) :
    IsShuffleSquare (x++y) ↔ ∃ q, Run [] x q ∧ Run [] y.reverse q.reverse := by
  rw [square_iff_run]
  constructor
  · intro h
    obtain ⟨q,a,b⟩ := h.cut
    exact ⟨q,a,b.back⟩
  · rintro ⟨q,h,g⟩
    exact h.join (by simpa using g.back)

theorem Run.map {β : Type} (f : α → β) (h : Run q w r) :
    Run (q.map f) (w.map f) (r.map f) := by
  induction h with
  | nil => exact .nil _
  | step e _ ih =>
    rw [List.map_cons]
    apply Run.step _ ih
    cases e with
    | push => simpa using Move.push _ (f _)
    | pop => exact .pop _ _

theorem Run.count [DecidableEq α] (c : α) (h : Run q w r) :
    (q.count c + w.count c) % 2 = r.count c % 2 := by
  induction h with
  | nil => simp
  | @step p q r a w e _ ih =>
    cases e <;> simp only [List.count_cons,List.count_append,List.count_nil] at * <;> omega

#print axioms square_iff_run
end Shuf
