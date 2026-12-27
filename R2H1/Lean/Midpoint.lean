import R2H1

/-! # Joining packets without doubling

The specified endpoints are twice the ideal numbers of unmatched zeros.
The actual counts may deviate by one. This is enough freedom to impose
the required parity each time a zero gap is crossed.
-/

namespace HalfZero.Midpoint
open OMA.S_shuffle_square_two_cuts

def Play (w : Word) (s q : ℕ) : Prop :=
  ∃ x, Mix (x ++ z q) (z s ++ x) w

def Near (x S : ℕ) := 2*x ≤ S+2 ∧ S ≤ 2*x+2

def Bridge (q d s : ℕ) := ∃ a b : ℕ, a+b = d ∧ q+a = b+s

variable {u v w : Word} {d q r s t a b : ℕ}

lemma zero_mix (a b : ℕ) : Mix (z a) (z b) (z (a+b)) := by
  rw [z_add]
  simpa using (one_side (z a)).app (one_side (z b)).flip

lemma Play.app (h : Play u s q) (k : Bridge q d t) (f : Play v t r) :
    Play (u ++ z d ++ v) s r := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨y,hy⟩ := f
  obtain ⟨a,b,rfl,he⟩ := k
  refine ⟨x ++ z (b+t) ++ y,?_⟩
  have hh := (hx.app (zero_mix a b)).app hy
  rw [List.append_assoc x (z q),← z_add,he] at hh
  rw [z_add b t]
  simp only [z_add b t,List.append_assoc] at hh ⊢
  exact hh

lemma Play.shape (h : Play w s q) : ∃ k, w.length = k+k+s+q := by
  obtain ⟨x,hx⟩ := h
  have he := hx.size
  simp only [List.length_append,z,run,List.length_replicate] at he
  exact ⟨x.length,by omega⟩

lemma Play.close (h : Play w s q) (l r : ℕ) :
    IsShuffleSquare (z (l+l+s) ++ w ++ z (q+(r+r))) := by
  obtain ⟨x,hx⟩ := h
  have u := ((zero_mix l l).app (one_side (z s))).app hx
  have v := ((u.app (one_side (z q)).flip).app (zero_mix r r))
  have hh :
      Mix (z l ++ z s ++ x ++ z q ++ z r) (z l ++ z s ++ x ++ z q ++ z r)
        (z (l+l+s) ++ w ++ z (q+(r+r))) := by
    rw [z_add (l+l) s,z_add q (r+r)]
    simpa only [List.append_assoc,List.append_nil,List.nil_append] using v
  exact hh.square

lemma packet {x : Word} (h : Mix x (z a) u) (k : Mix x (z b) v)
    (hs : a ≤ s) (ht : s ≤ a+d) :
    Play (u ++ z d ++ v) s (a+d+b-s) := by
  let i := s-a
  let j := d-i
  have he : d = i+j := by unfold i j; omega
  have h₁ : s = a+i := by unfold i; omega
  have h₂ : a+d+b-s = j+b := by omega
  refine ⟨x,?_⟩
  have hh := (h.app (zero_mix j i)).app k.flip
  rw [Nat.add_comm j i,← he] at hh
  rw [h₂,h₁,z_add j b,z_add a i]
  simpa only [List.append_assoc] using hh

end HalfZero.Midpoint

namespace HalfZero.Midpoint
open OMA.S_shuffle_square_two_cuts

def Chain (w : Word) (S Q : ℕ) :=
  ∀ s, Near s S → ∃ q, Play w s q ∧ Near q Q

variable {u v w : Word} {d q r s t a b S Q T U : ℕ}

lemma choose (hq : Near q Q) (h₁ : Q ≤ T+2*d) (h₂ : T ≤ Q+2*d) :
    ∃ t, Bridge q d t ∧ Near t T := by
  let a := min d ((T+2*d+2-2*q)/4)
  let b := d-a
  unfold Near at hq
  refine ⟨q+a-b,⟨a,b,?_,?_⟩,?_⟩ <;> unfold b a <;> try omega
  unfold Near
  omega

lemma join (h : Chain u S Q) (f : Chain v T U)
    (h₁ : Q ≤ T+2*d) (h₂ : T ≤ Q+2*d) :
    Chain (u ++ z d ++ v) S U := by
  intro s hs
  obtain ⟨q,hq,hq'⟩ := h s hs
  obtain ⟨t,ht,ht'⟩ := choose hq' h₁ h₂
  obtain ⟨r,hr,hr'⟩ := f t ht'
  exact ⟨r,hq.app ht hr,hr'⟩

lemma interior {x : Word} (h : Mix x (z a) u) (k : Mix x (z b) v)
    (hs : 2*a < S) (ht : S < 2*(a+d)) (hu : S+Q = 2*(a+d+b)) :
    Chain (u ++ z d ++ v) S Q := by
  intro s hp
  unfold Near at hp
  exact ⟨_,packet (d:=d) (s:=s) h k (by omega) (by omega),by unfold Near; omega⟩

lemma middle {x : Word} (h : Mix x (z a) u) (k : Mix x (z b) v) (hd : 0 < d) :
    Chain (u ++ z d ++ v) (2*a+d) (2*b+d) :=
  interior h k (by omega) (by omega) (by omega)

lemma finish (h : Chain w S Q) (hl : S ≤ 2*a) (hr : Q ≤ 2*b)
    (he : Even (a+w.length+b)) :
    IsShuffleSquare (z a ++ w ++ z b) := by
  obtain ⟨s,⟨i,j,hij,heq⟩,hs⟩ :=
    choose (q:=0) (Q:=0) (T:=S) (d:=a) (by unfold Near; omega) (by omega) (by omega)
  obtain ⟨q,ht,hq⟩ := h s hs
  obtain ⟨k,hk⟩ := ht.shape
  obtain ⟨m,hm⟩ := he
  unfold Near at hq
  let l := (b-q)/2
  have ha : a = j+j+s := by omega
  have hb : b = q+(l+l) := by unfold l; omega
  rw [ha,hb]
  exact ht.close j l

lemma cyclic (h : Chain w S Q) (h₁ : S+Q ≤ 2*d) (he : Even (d+w.length)) :
    Rot IsShuffleSquare (z d ++ w) := by
  let s := S/2
  obtain ⟨q,ht,hq⟩ := h s (by unfold Near s; omega)
  obtain ⟨k,hk⟩ := ht.shape
  obtain ⟨m,hm⟩ := he
  unfold Near at hq
  let r := (d-q-s)/2
  have hd : d = q+(r+r)+s := by have hs : s = S/2 := rfl; unfold r; omega
  refine ⟨z (q+(r+r)),z s ++ w,?_,?_⟩
  · rw [hd,z_add (q+(r+r)) s,List.append_assoc]
  · simpa only [zero_add] using ht.close 0 r

end HalfZero.Midpoint

namespace HalfZero.Midpoint
open OMA.S_shuffle_square_two_cuts

/-- Pair successive ones. Between two pairs the difference of the
within-pair gaps must not exceed twice the separating gap. -/
inductive Smooth : ℕ → List ℕ → ℕ → Prop
  | last {a : ℕ} (h : 0 < a) : Smooth a [] a
  | more {a b d t : ℕ} {g : List ℕ} (ha : 0 < a)
      (hl : a ≤ b+2*d) (hr : b ≤ a+2*d) (h : Smooth b g t) :
      Smooth a (d::b::g) t

variable {a b d t : ℕ} {g : List ℕ}

lemma single (ha : 0 < a) : Chain ([1] ++ z a ++ [1]) a a := by
  have h : Mix [1] (z 0) [1] := one_side _
  simpa only [Nat.mul_zero,zero_add] using middle h h ha

lemma Smooth.chain (h : Smooth a g t) : Chain (half (a::g)) a t := by
  induction h with
  | last ha =>
    simpa [half,afterMarks] using single ha
  | @more a b d t g ha hl hr _ ih =>
    have hh := join (single ha) ih hl hr
    simpa [half,afterMarks] using hh

lemma initial (d : ℕ) (g : List ℕ) : marks (d::g) = z d ++ half g := by
  change (z d ++ [1]) ++ marks g = _
  rw [List.append_assoc,marks_after]
  rfl

theorem local_rotation (h : Smooth a g t) (hd : a+t ≤ 2*d)
    (he : Even (marks (d::a::g)).length) :
    Rot IsShuffleSquare (marks (d::a::g)) := by
  rw [initial] at he ⊢
  rw [List.length_append,show (z d).length = d from List.length_replicate] at he
  exact cyclic h.chain hd he

lemma make_smooth {l : ℕ} (hl : 0 < l) (m : ℕ) (hg : g.length = m+m)
    (hu : ∀ i ∈ a::g, l ≤ i ∧ i ≤ 3*l) : ∃ t ∈ a::g, Smooth a g t := by
  induction m generalizing a g with
  | zero =>
    simp at hg
    subst g
    exact ⟨a,by simp,.last (lt_of_lt_of_le hl (hu a (by simp)).1)⟩
  | succ m ih =>
    rcases g with _|⟨d,g⟩
    · simp at hg
    rcases g with _|⟨b,g⟩
    · simp at hg
      omega
    have ha := hu a (by simp)
    have hd := hu d (by simp)
    have hb := hu b (by simp)
    obtain ⟨t,ht,hs⟩ := ih (a:=b) (g:=g) (by simp only [List.length_cons] at hg; omega)
      (fun i hi => hu i (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hi)))
    exact ⟨t,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht),
      .more (by omega) (by omega) (by omega) hs⟩

end HalfZero.Midpoint

namespace HalfZero.Midpoint
open OMA.S_shuffle_square_two_cuts

lemma maximum (g : List ℕ) (hne : g ≠ []) : ∃ d ∈ g, ∀ i ∈ g, i ≤ d := by
  have hn : g.toFinset.Nonempty := by
    obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil g hne
    exact ⟨i,List.mem_toFinset.mpr hi⟩
  exact ⟨g.toFinset.max' hn,List.mem_toFinset.mp (Finset.max'_mem _ _),
    fun _ hi => Finset.le_max' _ _ (List.mem_toFinset.mpr hi)⟩

lemma marks_sum (g : List ℕ) : (marks g).count 1 = g.length := by
  induction g with
  | nil => rfl
  | cons a g ih =>
    change ((z a ++ [1]) ++ marks g).count 1 = _
    rw [List.count_append,List.count_append,ih]
    simp [z,run,List.count_replicate,Nat.add_comm]

lemma join_marks (s t : List ℕ) : marks (s++t) = marks s ++ marks t :=
  List.flatMap_append

/-- All circular gaps lie between a positive integer and three times it. -/
theorem comparable (g : List ℕ) (l : ℕ) (hl : 0 < l)
    (hu : ∀ i ∈ g, l ≤ i ∧ i ≤ 3*l)
    (he : Even g.length) (ht : Even (marks g).length) :
    Rot IsShuffleSquare (marks g) := by
  by_cases hn : g = []
  · subst g
    exact ⟨[],[],rfl,(show Mix [] [] [] from .nil).square⟩
  obtain ⟨d,hd,hmax⟩ := maximum g hn
  obtain ⟨p,q,rfl⟩ := List.append_of_mem hd
  rw [join_marks] at ht ⊢
  apply rot_swap
  rw [← join_marks,List.cons_append]
  have hw : Even (marks (d::(q++p))).length := by
    rw [← List.cons_append,join_marks,List.length_append,Nat.add_comm]
    simpa only [List.length_append] using ht
  have hh : ∀ i ∈ q++p, i ≤ d ∧ l ≤ i ∧ i ≤ 3*l := by
    intro i hi
    have hi' : i ∈ p++d::q := by simp at hi ⊢; tauto
    exact ⟨hmax i hi',hu i hi'⟩
  obtain ⟨m,hm⟩ := he
  simp only [List.length_append,List.length_cons] at hm
  have hv : (q++p).length = (m-1)+(m-1)+1 := by rw [List.length_append]; omega
  generalize q++p = r at hw hh hv ⊢
  rcases r with _|⟨a,r⟩
  · simp at hv
  rw [List.length_cons] at hv
  obtain ⟨t,ht',hs⟩ := make_smooth (a:=a) (g:=r) hl (m-1) (by omega)
    (fun i hi => (hh i hi).2)
  exact local_rotation hs (by have ht1 := (hh t ht').1; have hta := (hh a (by simp)).1; omega) hw

/-- The gap theorem also applies when the input starts inside a run. -/
theorem comparable_word (w : Word) (g : List ℕ) (l : ℕ)
    (hw : Rot (fun u => u = marks g) w)
    (hl : 0 < l) (hu : ∀ i ∈ g, l ≤ i ∧ i ≤ 3*l) (he : ∀ c, Even (w.count c)) :
    Rot IsShuffleSquare w := by
  obtain ⟨a,b,rfl,hg⟩ := hw
  change b ++ a = marks g at hg
  have ho : Even g.length := by
    rw [← marks_sum,← hg,List.count_append,Nat.add_comm,← List.count_append]
    exact he _
  have ht : Even (marks g).length := by
    rw [← hg,List.length_append,Nat.add_comm,← List.length_append,← Window.bits]
    exact Even.add (he _) (he _)
  have hh := comparable g l hl hu ho ht
  rw [← hg] at hh
  exact rot_swap hh

end HalfZero.Midpoint
