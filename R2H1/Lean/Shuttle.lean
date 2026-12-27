import R2H1

/-! # Joining shuffles along repeated subwords

A route from x to y takes x as an unmatched prefix on the first strand
and leaves y as its unmatched suffix. Intermediate words can be arbitrary.
-/

namespace HalfZero.Links
open OMA.S_shuffle_square_two_cuts

def Route (x y w : Word) : Prop := ∃ u, Mix (u ++ y) (x ++ u) w

variable {x y t a b c w u v : Word} {s : List Word}

lemma single (h : Mix x y w) : Route x y w := ⟨[],by simpa using h.flip⟩

lemma Route.thenDo (h : Route x y u) (k : Route y t v) : Route x t (u ++ v) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := k
  refine ⟨p ++ y ++ q,?_⟩
  simpa only [List.append_assoc] using hp.app hq

lemma Route.close (h : Route x y w) : IsShuffleSquare (x ++ w ++ y) := by
  obtain ⟨q,hq⟩ := h
  have hh : Mix (x ++ q ++ y) (x ++ q ++ y) (x ++ w ++ y) := by
    simpa only [List.nil_append,List.append_nil,List.append_assoc] using
      ((one_side x).app hq).app (one_side y).flip
  exact hh.square

/-- Turn the first block a,y,b into x = a++b at the start and y at the end. -/
theorem first (h : Route (a ++ b) y w) :
    Blocks IsShuffleSquare (a ++ y ++ b ++ w) := by
  refine ⟨a,y,b++w,by simp only [List.append_assoc],Equiv.swap 1 2,?_⟩
  simp only [List.ofFn_succ,List.ofFn_zero]
  change IsShuffleSquare [a,b++w,y].flatten
  simpa using h.close

theorem last (h : Route x (a ++ b) w) :
    Blocks IsShuffleSquare (w ++ a ++ x ++ b) := by
  apply prefix_cut (a:=w++a) (b:=x) (c:=b) rfl
  simpa only [List.append_assoc] using h.close

lemma Route.turn (h : Route x y w) : Rot IsShuffleSquare (y ++ x ++ w) :=
  ⟨y,x ++ w,List.append_assoc _ _ _,h.close⟩

/-- Each block can be read in either direction as a step between x and y. -/
theorem odd {s : List Word} (h : ∀ a ∈ s, Mix x y a) (ho : Odd s.length) :
    Route x y s.flatten := by
  match s with
  | [] => obtain ⟨k,hk⟩ := ho; simp only [List.length_nil] at hk; omega
  | [a] => simpa using single (h a (by simp))
  | a::b::s =>
    have hh := (single (h a (by simp))).thenDo (single (h b (by simp)).flip)
    have ht : Odd s.length := by
      obtain ⟨k,hk⟩ := ho
      simp only [List.length_cons] at hk
      exact ⟨k-1,by omega⟩
    have hu := odd (s:=s) (fun i hi => h i (by simp [hi])) ht
    simpa using hh.thenDo hu

/-- Any even number of shuffles of x and y works when one block is their
concatenation in order. The chosen seam lies inside that block. -/
theorem rotate (h : ∀ a ∈ s, Mix x y a) (he : Even s.length) (hp : y ++ x ∈ s) :
    Rot IsShuffleSquare s.flatten := by
  obtain ⟨p,q,rfl⟩ := List.append_of_mem hp
  have ho : Odd (q ++ p).length := by
    obtain ⟨k,hk⟩ := he
    simp only [List.length_append,List.length_cons] at hk ⊢
    exact ⟨k-1,by omega⟩
  have hf := (odd (s:=q++p) (x:=x) (y:=y) (fun a ha => h a (by simp at ha ⊢; tauto)) ho).turn
  rw [List.flatten_append,List.flatten_cons]
  apply rot_swap
  simpa only [List.flatten_append,List.append_assoc] using hf

end HalfZero.Links

namespace HalfZero.Links
open OMA.S_shuffle_square_two_cuts

variable {x y a b : Word} {s : List Word}

/-- A contiguous copy of one strand in the first block suffices. -/
theorem first_mix (h : ∀ u ∈ s, Mix (a ++ b) y u) (ho : Odd s.length) :
    Blocks IsShuffleSquare ((a ++ y ++ b) ++ s.flatten) :=
  first (odd h ho)

theorem last_mix (h : ∀ u ∈ s, Mix x (a ++ b) u) (ho : Odd s.length) :
    Blocks IsShuffleSquare (s.flatten ++ a ++ x ++ b) :=
  last (odd h ho)

theorem first_counts {i j k : ℕ}
    (h : ∀ u ∈ s, u.count 0 = i+k ∧ u.count 1 = j) (ho : Odd s.length) :
    Blocks IsShuffleSquare (z i ++ run 1 j ++ z k ++ s.flatten) := by
  apply first_mix _ ho
  intro u hu
  obtain ⟨hl,hr⟩ := h u hu
  have hc := by_color 1 0 (by decide) u
  rw [hl,hr,run_add] at hc
  exact hc

lemma no_one {w : Word} (h : w.count 1 = 0) : w = z (w.count 0) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    fin_cases a
    · have hq : w.count 1 = 0 := by simpa using h
      simpa [z,run,List.replicate_succ] using congrArg (List.cons (0:Bit)) (ih hq)
    · simp at h

/-- All blocks contain a single one and the same number of zeros. -/
theorem singleton {m : ℕ} (h : ∀ u ∈ s, u.count 0 = m ∧ u.count 1 = 1)
    (he : Even s.length) : Blocks IsShuffleSquare s.flatten := by
  cases s with
  | nil => exact use_rotation (a:=[]) (b:=[]) rfl (show Mix [] [] [] from .nil).square
  | cons u s =>
    have ho : Odd s.length := by
      obtain ⟨k,hk⟩ := he
      simp only [List.length_cons] at hk
      exact ⟨k-1,by omega⟩
    obtain ⟨h0,h1⟩ := h u (by simp)
    have hm : 1 ∈ u := List.count_pos_iff.mp (by omega)
    obtain ⟨p,q,rfl⟩ := List.append_of_mem hm
    simp only [List.count_append,List.count_cons_self] at h1
    have hp := no_one (w:=p) (by omega)
    have hq := no_one (w:=q) (by omega)
    have hv : p.count 0 + q.count 0 = m := by simpa using h0
    have hw := first_counts (i:=p.count 0) (k:=q.count 0) (j:=1) (s:=s)
      (fun a ha => by rw [hv]; exact h a (by simp [ha])) ho
    rw [← hp,← hq] at hw
    simpa [run] using hw

/-- Every mixed pair may choose its own order. -/
theorem pairs (h : ∀ u ∈ s, u = [0,1] ∨ u = [1,0]) (he : Even s.length) :
    Rot IsShuffleSquare s.flatten := by
  by_cases h₁ : [1,0] ∈ s
  · apply rotate (x:=[0]) (y:=[1]) _ he h₁
    intro a ha
    rcases h a ha with rfl | rfl
    · exact .left (.right .nil)
    · exact .right (.left .nil)
  · have hm : ∀ u ∈ s, u = [0,1] := fun u hu =>
      (h u hu).resolve_right (fun k => h₁ (k ▸ hu))
    cases s with
    | nil => exact ⟨[],[],rfl,(show Mix [] [] [] from .nil).square⟩
    | cons a s =>
      refine rotate (x:=[1]) (y:=[0]) ?_ he ?_
      · intro u hu
        rw [hm u hu]
        exact .right (.left .nil)
      · exact List.mem_cons.mpr (Or.inl (hm a (by simp)).symm)

end HalfZero.Links
