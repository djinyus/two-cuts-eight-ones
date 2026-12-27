import Fourfold
import Insertion

/-! # Gaps larger than the sum of their neighbors -/

namespace HalfZero.Peaks
open Strips

variable {a b c g : List ℕ} {m n i j p q : ℕ}

def val (g : List ℕ) (i : ℕ) := (g[i]?).getD 0

def prev (g : List ℕ) (i : ℕ) := val (0::g) i

lemma past (h : g.length ≤ i) : val g i = 0 := by
  simp [val,List.getElem?_eq_none h]

lemma prev_zero (g : List ℕ) : prev g 0 = 0 := rfl
lemma prev_succ (g : List ℕ) (i : ℕ) : prev g (i+1) = val g i := rfl

/-- Missing neighbors at the ends have value zero. -/
def Peak (g : List ℕ) (i : ℕ) : Prop := prev g i + val g (i+1) < val g i

lemma Peak.lt (h : Peak g i) : i < g.length := by
  by_contra! hh
  unfold Peak at h
  rw [past hh] at h
  omega

def Quiet (p : ℕ) (g : List ℕ) : Prop :=
  ∀ i, i < g.length → i%2 = p → val g i ≤ prev g i + val g (i+1)

lemma left_value (h : i < a.length) : val (a ++ b) i = val a i := by
  rw [val,val,List.getElem?_append_left h]

lemma right_value (a b : List ℕ) (i : ℕ) : val (a ++ b) (a.length+i) = val b i := by
  rw [val,val,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]

lemma Quiet.append (ha : Quiet p a) (hb : Quiet q b)
    (hp : ∀ i : ℕ, (a.length+i)%2 = p → i%2 = q) : Quiet p (a ++ b) := by
  intro i hi he
  rw [List.length_append] at hi
  by_cases hl : i < a.length
  · have hh := ha i hl he
    have hu : prev (a ++ b) i = prev a i := left_value (a:=0::a) (by simp; omega)
    rw [left_value hl,hu]
    by_cases h : i+1 < a.length
    · rwa [left_value h]
    · rw [past (by omega : a.length ≤ i+1)] at hh
      omega
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hl)
    have hh := hb k (by omega) (hp k he)
    rw [right_value,Nat.add_assoc,right_value]
    cases k with
    | zero => rw [prev_zero] at hh; omega
    | succ k =>
      rw [← Nat.add_assoc,prev_succ,right_value]
      rw [prev_succ] at hh
      exact hh

lemma walk {w : Word} (h : Interval w 0 i)
    (hg : g.length = m+m) (hq : Quiet 1 (i::g)) : Feasible (w ++ afterMarks g) := by
  induction m generalizing w i g with
  | zero =>
    have he : g = [] := List.length_eq_zero_iff.mp hg
    subst g
    simpa [afterMarks] using finish h rfl
  | succ m ih =>
    rcases g with _|⟨b,_|⟨d,g⟩⟩
    · simp at hg
    · simp at hg; omega
    simp only [List.length_cons] at hg
    have he : b ≤ i+d := hq 1 (by simp) rfl
    have hu := Four.one h (Nat.zero_le b) d
    have hw : Interval (w ++ Four.part b d) 0 d :=
      Four.shorten hu (by omega) (by omega) (by omega)
    have hq' : Quiet 1 (d::g) := by
      intro j hj h₁
      have hh := hq (j+2) (by simp at hj ⊢; omega) (by omega)
      cases j with
      | zero => contradiction
      | succ j => exact hh
    simpa only [afterMarks,List.flatMap_cons,Four.part,List.append_assoc] using
      ih hw (by omega : g.length = m+m) hq'

theorem fixed_word (hg : g.length%2 = 1) (hq : Quiet 1 g) : Feasible (line g) := by
  rcases g with _|⟨a,g⟩
  · contradiction
  rw [List.length_cons] at hg
  exact walk (interval_start a) (m:=g.length/2) (by omega) hq

end HalfZero.Peaks

namespace HalfZero.Peaks
open Strips

variable {a b c g : List ℕ} {m n i j p q r s t : ℕ}

def strip (g : List ℕ) (s t : ℕ) := (g.drop s).take (t-s)

lemma span (ht : t ≤ g.length) (s : ℕ) : (strip g s t).length = t-s := by
  simp only [strip,List.length_take,List.length_drop]
  omega

lemma pieces (h : s ≤ t) (_ht : t ≤ g.length) :
    g = strip g 0 s ++ strip g s t ++ strip g t g.length := by
  have hw : strip g t g.length = g.drop t := by
    unfold strip
    rw [← List.length_drop,List.take_length]
  rw [hw,strip,strip,Nat.sub_zero,List.drop_zero,List.append_assoc]
  have he : g.drop t = (g.drop s).drop (t-s) := by
    rw [List.drop_drop,Nat.add_sub_of_le h]
  rw [he,List.take_append_drop,List.take_append_drop]

lemma inside (hi : i < t-s) : val (strip g s t) i = val g (s+i) := by
  simp only [strip,val,List.getElem?_take,if_pos hi,List.getElem?_drop]

lemma isolated (ht : t ≤ g.length)
    (h : ∀ i : ℕ, s ≤ i → i < t → (i-s)%2 = p →
      val g i ≤ (if i = s then 0 else prev g i) + (if i+1 = t then 0 else val g (i+1))) :
    Quiet p (strip g s t) := by
  intro i hi he
  rw [span ht] at hi
  have hh := h (s+i) (by omega) (by omega) (by omega)
  rw [inside hi]
  have hu : prev (strip g s t) i = if s+i = s then 0 else prev g (s+i) := by
    cases i with
    | zero => simp [prev_zero]
    | succ i =>
      rw [if_neg (by omega),prev_succ,← Nat.add_assoc,prev_succ,inside (by omega)]
  have hv : val (strip g s t) (i+1) = if s+i+1 = t then 0 else val g (s+i+1) := by
    by_cases h' : s+i+1 = t
    · rw [if_pos h',past (by rw [span ht]; omega)]
    · rw [if_neg h',inside (by omega),Nat.add_assoc]
  rwa [hu,hv]

lemma prefix_good (hg : g.length%2 = 1)
    (hp : p%2 = 1) (hq : q%2 = 1) (hle : p ≤ q) (ht : q ≤ g.length)
    (ha : Quiet 1 (strip g 0 p)) (hb : Quiet 1 (strip g p q))
    (hc : Quiet 0 (strip g q g.length)) : Good g := by
  have hs := pieces hle ht
  have x := span (hle.trans ht) 0
  have y := span ht p
  have z := span (le_refl g.length) q
  have hx := hb.append ha (by intros; omega)
  have hy := hx.append hc (by intro i hi; rw [List.length_append] at hi; omega)
  have hf := fixed_word (g:=strip g p q ++ strip g 0 p ++ strip g q g.length)
    (by simp only [List.length_append]; omega) hy
  rw [hs]
  by_cases hn : strip g q g.length = []
  · rw [hn,List.append_nil] at hf ⊢
    exact turn hf
  · exact swap_left hn hf

lemma outer_good (hg : g.length%2 = 1)
    (hp : p%2 = 0) (hq : q%2 = 1) (hle : p ≤ q) (ht : q < g.length) (h0 : 0 < p)
    (ha : Quiet 0 (strip g 0 p)) (hb : Quiet 1 (strip g p q))
    (hc : Quiet 1 (strip g q g.length)) : Good g := by
  have hs := pieces hle ht.le
  have x := span (hle.trans ht.le) 0
  have y := span ht.le p
  have z := span (le_refl g.length) q
  have hx := hc.append hb (by intros; omega)
  have hy := hx.append ha (by intro i hi; rw [List.length_append] at hi; omega)
  rw [hs]
  refine swap_outer ?_ ?_ (fixed_word ?_ hy)
  · intro hn
    rw [hn,List.length_nil] at x
    omega
  · intro hn
    rw [hn,List.length_nil] at z
    omega
  · simp only [List.length_append]
    omega

end HalfZero.Peaks

namespace HalfZero.Peaks
open Strips

variable {g : List ℕ} {m n i j p q r s t : ℕ}

def At (g : List ℕ) (p i : ℕ) : Prop := Peak g i ∧ i%2 = p

/-- A subsequence of three peaks with alternating parities. -/
def Alternates (g : List ℕ) (p : ℕ) : Prop :=
  ∃ i j k, i < j ∧ j < k ∧ At g p i ∧ At g (1-p) j ∧ At g p k

lemma endpoints (h : ∃ i, At g p i) :
    ∃ a b, At g p a ∧ At g p b ∧ ∀ i, At g p i → a ≤ i ∧ i ≤ b := by
  classical
  have hh := Nat.find_spec h
  have hb : Nat.find h ≤ g.length := hh.1.lt.le
  refine ⟨Nat.find h,Nat.findGreatest (At g p) g.length,hh,
    Nat.findGreatest_spec hb hh,?_⟩
  intro i hi
  exact ⟨Nat.find_min' h hi,Nat.le_findGreatest hi.1.lt.le hi⟩

lemma simple (hg : g.length%2 = 1) (h : ¬∃ i, At g 1 i) : Good g := by
  apply prefix_cut (a:=[]) (b:=[]) (c:=line g) rfl
  apply fixed_word hg
  intro i _ hi
  exact le_of_not_gt (fun e => h ⟨i,e,hi⟩)

/-- Scan beyond the last odd peak to a position where the next
strip needs no support on the left. -/
lemma boundary (hg : g.length%2 = 1) (hh : At g 1 q) :
    ∃ t, t%2 = 1 ∧ q < t ∧ t ≤ g.length ∧ val g t ≤ val g (t+1) ∧
      ∀ i : ℕ, q < i → i < t → i%2 = 0 → val g i ≤ prev g i := by
  classical
  obtain ⟨hp,hq⟩ := hh
  have hl := hp.lt
  have ex : ∃ t : ℕ, t%2 = 1 ∧ q < t ∧ val g t ≤ val g (t+1) :=
    ⟨g.length,hg,hl,by rw [past (le_refl g.length)]; omega⟩
  obtain ⟨he,h₀,h₁⟩ := Nat.find_spec ex
  refine ⟨Nat.find ex,he,h₀,Nat.find_min' ex
    ⟨hg,hl,by rw [past (le_refl g.length)]; omega⟩,h₁,?_⟩
  intro i hi hi' h₂
  cases i with
  | zero => omega
  | succ i =>
    rw [prev_succ]
    by_cases h : q = i
    · subst i
      unfold Peak at hp
      omega
    · have h₃ := Nat.find_min ex (show i < Nat.find ex by omega)
      exact le_of_not_ge (fun e => h₃ ⟨by omega,by omega,e⟩)

theorem no_odd_triple (hg : g.length%2 = 1) (h : ¬Alternates g 1) : Good g := by
  by_cases hh : ∃ i, At g 1 i
  · obtain ⟨p,q,hp,hq,hend⟩ := endpoints hh
    obtain ⟨t,ht,hqt,hte,ht₀,ht₁⟩ := boundary hg hq
    have h₁ := hp.2
    have h₂ := hq.2
    have hl := (hend q hq).1
    have hlt : p ≤ t := by omega
    refine prefix_good hg h₁ ht hlt hte ?_ ?_ ?_
    · apply isolated (hlt.trans hte)
      intro i _ hi he
      rw [if_neg (by omega),if_neg (by omega)]
      exact le_of_not_gt fun hu => (not_le_of_gt hi) (hend i ⟨hu,by omega⟩).1
    · apply isolated hte
      intro i hi hi' he
      rw [if_neg (by omega)]
      by_cases x : q < i
      · have := ht₁ i x hi' (by omega)
        omega
      · rw [if_neg (by omega)]
        exact le_of_not_gt fun hu => h ⟨p,i,q,by omega,by omega,hp,⟨hu,by omega⟩,hq⟩
    · apply isolated (le_refl _)
      intro i hi hi' he
      rw [if_neg (show i+1 ≠ g.length by omega)]
      by_cases x : i = t
      · subst i
        simpa using ht₀
      · rw [if_neg x]
        exact le_of_not_gt fun hu => (not_le_of_gt (show q < i by omega)) (hend i ⟨hu,by omega⟩).2
  · exact simple hg hh

end HalfZero.Peaks

namespace HalfZero.Peaks
open Strips

variable {g : List ℕ} {m n i j p q r s t : ℕ}

theorem no_even_triple (hg : g.length%2 = 1) (h : ¬Alternates g 0) : Good g := by
  by_cases hh : Alternates g 1
  · obtain ⟨i,j,k,hij,hjk,hi,hj,hk⟩ := hh
    change At g 0 j at hj
    obtain ⟨p,q,hp,hq,hend⟩ := endpoints (show ∃ r, At g 0 r from ⟨j,hj⟩)
    have h₀ := hi.2
    have h₁ := hp.2
    have h₂ := hq.2
    have h₃ := hk.2
    have h₄ := hk.1.lt
    have hl := (hend q hq).1
    have hlo : i < p := by
      by_contra! hle
      exact h ⟨p,i,j,by omega,hij,hp,hi,hj⟩
    have hhi : q < k := by
      by_contra! hle
      exact h ⟨j,k,q,hjk,by omega,hj,hk,hq⟩
    refine outer_good (p:=p) (q:=q+1) hg h₁ (by omega) (by omega) (by omega) (by omega)
      ?_ ?_ ?_
    · apply isolated (by omega)
      intro a _ ha he
      rw [if_neg (show a+1 ≠ p by omega)]
      have hgood : val g a ≤ prev g a + val g (a+1) :=
        le_of_not_gt fun hu => (not_le_of_gt ha) (hend a ⟨hu,by omega⟩).1
      by_cases h₅ : a = 0
      · subst a
        simpa [prev_zero] using hgood
      · rwa [if_neg h₅]
    · apply isolated (by omega)
      intro a ha ha' he
      rw [if_neg (show a ≠ p by omega),if_neg (show a+1 ≠ q+1 by omega)]
      exact le_of_not_gt fun hu => h ⟨p,a,q,by omega,by omega,hp,⟨hu,by omega⟩,hq⟩
    · apply isolated (le_refl _)
      intro a ha ha' he
      rw [if_neg (show a ≠ q+1 by omega)]
      have hgood : val g a ≤ prev g a + val g (a+1) :=
        le_of_not_gt fun hu => (not_le_of_gt (show q < a by omega)) (hend a ⟨hu,by omega⟩).2
      by_cases h₅ : a+1 = g.length
      · rw [if_pos h₅]
        rwa [past h₅.ge] at hgood
      · rwa [if_neg h₅]
  · exact no_odd_triple hg hh

/-- Four alternately placed peaks in increasing order. -/
def FourPeaks (g : List ℕ) : Prop :=
  ∃ i j k l, i < j ∧ j < k ∧ k < l ∧
    Peak g i ∧ Peak g j ∧ Peak g k ∧ Peak g l ∧
    i%2 ≠ j%2 ∧ j%2 ≠ k%2 ∧ k%2 ≠ l%2

theorem alternating (hg : g.length%2 = 1) (h : ¬FourPeaks g) : Good g := by
  by_cases h₁ : Alternates g 1
  · by_cases h₂ : Alternates g 0
    · obtain ⟨i,j,k,hij,hjk,⟨hi,e₁⟩,⟨hj,e₂⟩,⟨hk,e₃⟩⟩ := h₁
      obtain ⟨p,q,r,hpq,hqr,⟨hp,e₄⟩,⟨hq,e₅⟩,⟨hr,e₆⟩⟩ := h₂
      exfalso
      apply h
      by_cases e : i < p
      · exact ⟨i,p,q,r,e,hpq,hqr,hi,hp,hq,hr,by omega,by omega,by omega⟩
      · exact ⟨p,i,j,k,by omega,hij,hjk,hp,hi,hj,hk,by omega,by omega,by omega⟩
    · exact no_even_triple hg h₂
  · exact no_odd_triple hg h₁

end HalfZero.Peaks

namespace HalfZero.Peaks
open Strips Flex Pad OMA.S_shuffle_square_two_cuts OMA.R_shuffle_square_two_cuts_R2

variable {a b c u v w : Word} {g : List ℕ}

lemma filled_fixed (h : Feasible v) (he : Even (v.length+1)) :
    IsShuffleSquare (filled v) := by
  have hh : Feasible (v ++ [0]) := join_feasible h (all_zero 1)
  have ht := Offset.lead_square _ hh (by simpa using he)
  rw [lead_cat] at ht
  exact ht

lemma filled_front (h : Prefix v) (he : Even (v.length+1)) :
    ∃ a b c, filled v = a ++ b ++ c ∧ IsShuffleSquare (b ++ a ++ c) := by
  obtain ⟨a,b,c,rfl,ht⟩ := h
  have h₀ : Even ((b ++ a ++ c).length+1) := by
    simpa [add_comm,add_assoc,add_left_comm] using he
  refine ⟨lead a,lead b,filled c,?_,?_⟩
  · simp only [filled,lead_cat,List.append_assoc]
  · simpa only [filled,lead_cat,List.append_assoc] using filled_fixed ht h₀

lemma filled_back (h : Backwards v) (he : Even (v.length+1)) :
    ∃ a b c, filled v = a ++ b ++ c ∧ (IsShuffleSquare (c ++ b ++ a) ∨ IsShuffleSquare (b ++ a ++ c)) := by
  obtain ⟨a,b,c,rfl,ht⟩ := h
  by_cases h0 : b = []
  · subst b
    simp only [List.append_nil] at ht ⊢
    have h₀ : Even ((c ++ a).length+1) := by
      simpa [add_comm,add_assoc,add_left_comm] using he
    exact ⟨lead a,lead c,[0],by simp [filled,lead_cat],
      Or.inr (by simpa only [filled,lead_cat] using filled_fixed ht h₀)⟩
  have h₀ : Even ((c ++ b ++ a).length+1) := by
    simpa [add_comm,add_assoc,add_left_comm] using he
  obtain ⟨t,he⟩ : ∃ t, lead b = [0] ++ t := by
    cases b with
    | nil => contradiction
    | cons x a =>
      rcases (show x = 0 ∨ x = 1 from by fin_cases x <;> decide) with rfl|rfl
      · exact ⟨lead a,rfl⟩
      · exact ⟨[1] ++ lead a,rfl⟩
  refine ⟨filled a,t,filled c,?_,Or.inl ?_⟩
  · simp only [filled,lead_cat,he,List.append_assoc]
  · simpa only [filled,lead_cat,he,List.append_assoc] using filled_fixed ht h₀

/-- An odd-length word that passes the price test after two cuts
has an ordinary two-cut solution after adding a zero in every gap. -/
theorem filled_square (h : Blocks Feasible v) (he : Even (v.length+1)) :
    Blocks IsShuffleSquare (filled v) := by
  rw [classify] at h
  rcases h with g|g|g
  · obtain ⟨a,b,c,hv,ht⟩ := filled_front g he
    exact prefix_cut hv ht
  · obtain ⟨a,b,c,hv,ht⟩ := filled_front g (by simpa using he)
    rw [← List.reverse_reverse (filled v),← lead_rev,hv]
    obtain ⟨x,hx⟩ := square_mix ht
    refine ⟨c.reverse,b.reverse,a.reverse,by simp [List.append_assoc],Equiv.swap 1 2,?_⟩
    simp only [List.ofFn_succ,List.ofFn_zero]
    change IsShuffleSquare [c.reverse,a.reverse,b.reverse].flatten
    simpa [List.append_assoc] using hx.rev.square
  · obtain ⟨a,b,c,hv,ht|ht⟩ := filled_back g he
    · refine ⟨a,b,c,hv,Equiv.swap 0 2,?_⟩
      simp only [List.ofFn_succ,List.ofFn_zero]
      change IsShuffleSquare [c,b,a].flatten
      simpa using ht
    · exact prefix_cut hv ht

theorem ordinary (hg : g.length%2 = 1) (h : ¬FourPeaks g)
    (he : Even ((line (g.map Nat.succ)).count 0)) :
    Blocks IsShuffleSquare (line (g.map Nat.succ)) := by
  have hn : g ≠ [] := by rintro rfl; contradiction
  rw [← fill_line _ hn] at he ⊢
  apply filled_square (alternating hg h)
  rw [filled,List.count_append,(count_lead _).1] at he
  rw [Noise.size]
  exact he

lemma length_gaps (hn : g ≠ []) : g.length = (line g).count 1 + 1 := by
  rw [← Midpoint.marks_sum,marks_line _ hn,List.count_append]
  rfl

theorem h1_peaks : H1 ↔
    ∀ g : List ℕ, FourPeaks g → 2 ≤ g.count 0 → 18 ≤ (line g).count 1 →
      13 ≤ Arcs.runCount (line g) →
      (line g).count 0 ≤ Runs.bound ((line g).count 1) →
      (∀ d, Even ((line g).count d)) → Blocks Feasible (line g) := by
  constructor
  · intro h g _ _ _ _ _ he
    exact h _ he
  · intro h
    rw [h1_remaining]
    intro g hz hn hr hb he
    by_cases hp : FourPeaks g
    · exact h g hp hz hn hr hb he
    · exact alternating (by
        have hg : g ≠ [] := by rintro rfl; simp at hz
        have hh := Nat.even_iff.mp (he 1)
        rw [length_gaps hg]
        omega) hp

end HalfZero.Peaks
