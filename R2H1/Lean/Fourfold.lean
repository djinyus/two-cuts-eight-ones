import R2H1
import Midpoint

/-! # A fourfold range of circular gaps -/

namespace HalfZero.Four

/-- Two marks with an internal gap and a following gap. -/
def part (a d : ℕ) : Word := [1] ++ z a ++ [1] ++ z d

variable {l a b c d e f h i j r s t u x y k : ℕ} {w v : Word}

lemma one (hw : Interval w i j) (hi : i ≤ b) (f : ℕ) :
    Interval (w ++ part b f) (b-j-f) (b+f-i) := by
  have hp := make_packet [1] [1] 0 b 0 rfl rfl rfl
  have ht := step hw hp f (Nat.zero_le _) (by omega)
  simpa [part,List.append_assoc] using ht

lemma shorten (h : Interval w i j) (hi : i ≤ x) (hj : y ≤ j) (he : x ≤ y) :
    Interval w x y :=
  ⟨he,fun _ ha hb => h.2 _ (hi.trans ha) (hb.trans hj)⟩

/-- Save one preceding pair for the case where a later pair has a small
output interval. -/
def Previous (l : ℕ) (w : Word) (h : ℕ) : Prop :=
  ∃ (v : Word) (a d i : ℕ), w = v ++ part a d ∧ l ≤ a ∧ l ≤ d ∧
    i ≤ l ∧ Interval v i (i+2*l) ∧ a+d ≤ h+i

def Rise (l : ℕ) (w : Word) (s : ℕ) : Prop :=
  ∃ (v : Word) (c e h : ℕ), w = v ++ part c e ∧ c ≤ 4*l ∧ l ≤ e ∧
    2*l ≤ h ∧ c = s+h+e ∧ Previous l v h

/-- A feasible interval of width at least twice the minimum gap. -/
def Ready (l : ℕ) (w : Word) : Prop :=
  ∃ i j, i ≤ l ∧ i+2*l ≤ j ∧ Interval w i j ∧ Previous l w j ∧
    (0 < i → Rise l w i)

lemma triple (hu : Interval w i j) (h₁ : a+d ≤ j + (min a e + min d b))
    (h₂ : i ≤ a+d+c) (f : ℕ) :
    Interval (w ++ part a d ++ part c e ++ part b f)
      (lower (a+d) c (e+b) (min a e + min d b) i j - f)
      (upper (a+d) c (e+b) i j + f) := by
  have ht := deletions [a,d] [e,b] rfl
  have hg : Deletions (half [a,d]) (half [e,b]) (a+d) (e+b) (min a e + min d b) := by
    simpa [shared] using ht
  have h := rich_step hu hg c f h₁ h₂
  simpa [part,half,afterMarks,List.append_assoc] using h

/-- If the short single-pair update cannot reach twice the minimum gap,
a six-mark group supplies the missing part of the interval. -/
lemma repair (hv : Rise l v s) (hb : l ≤ b) (hf : l ≤ f)
    (ht : b+f-s < 2*l) :
    ∃ x y, Interval (v ++ part b f) x y ∧ x ≤ b+f-s ∧ 2*l ≤ y := by
  obtain ⟨u,c,e,h,rfl,hc,he,hh,hs,w,a,d,i,rfl,ha,hd,hi,hu,hu'⟩ := hv
  have hk : 2*l ≤ min a e + min d b := by omega
  have hw := triple hu (a:=a) (d:=d) (b:=b) (e:=e) (c:=c) (by omega) (by omega) f
  refine ⟨_,_,hw,?_,?_⟩
  · unfold lower
    omega
  · unfold upper
    omega

lemma extend (h : Ready l w) (hb : l ≤ b) (hu : b ≤ 4*l) (hf : l ≤ f) :
    Ready l (w ++ part b f) := by
  obtain ⟨i,j,hi,hj,hw,hv,ht⟩ := h
  have hs := one hw (hi.trans hb) f
  have hp : ∀ t, b+f-i ≤ t → Previous l (w ++ part b f) t :=
    fun t hh => ⟨w,b,f,i,rfl,hb,hf,hi,shorten hw le_rfl hj (by omega),by omega⟩
  by_cases h₁ : b+f-i < 2*l
  · obtain ⟨x,y,hxy,hx,hy⟩ := repair (ht (by omega)) hb hf h₁
    refine ⟨0,2*l,Nat.zero_le _,by omega,⟨by omega,?_⟩,hp _ h₁.le,by omega⟩
    intro q hq hq'
    by_cases h₂ : q ≤ b+f-i
    · exact hs.2 q (by omega) h₂
    · exact hxy.2 q (by omega) (by omega)
  · refine ⟨b-j-f,b+f-i,by omega,by omega,hs,hp _ le_rfl,?_⟩
    intro he
    exact ⟨w,b,f,j,rfl,hu,hf,by omega,by omega,hv⟩

end HalfZero.Four

namespace HalfZero.Four

variable {l a b c d e f h i j r s t u x y k m : ℕ} {w v : Word} {g : List ℕ}

lemma seed (ha : l ≤ a) (hd : l ≤ d) (hs : 2*l ≤ s) (he : a ≤ s+d) :
    Ready l (z s ++ part a d) := by
  have hw := interval_start s
  have hg := one hw (Nat.zero_le a) d
  refine ⟨0,a+d,by omega,by omega,shorten hg (by omega) (by omega) (by omega),
    ?_,by omega⟩
  exact ⟨z s,a,d,0,rfl,ha,hd,Nat.zero_le _,shorten hw le_rfl (by omega) (by omega),by omega⟩

lemma last (hw : Ready l w) (ht : l ≤ t) (he : t ≤ 2*l+f) :
    Feasible (w ++ half [t] ++ z f) := by
  obtain ⟨i,j,hi,hj,hs,_⟩ := hw
  have hh := finish (one hs (hi.trans ht) f) (by omega)
  simpa [part,half,afterMarks,List.append_assoc] using hh

lemma portion (w : Word) (a d : ℕ) (g : List ℕ) :
    w ++ half (a::d::g) = (w ++ part a d) ++ half g := by
  simp [part,half,afterMarks,List.append_assoc]

lemma rest (hw : Ready l w) (hg : g.length = m+m)
    (hu : ∀ i ∈ g, l ≤ i ∧ i ≤ 4*l) (ht : l ≤ t) (he : t ≤ 2*l+f) :
    Feasible (w ++ half (g++[t]) ++ z f) := by
  induction m generalizing w g with
  | zero =>
    have : g = [] := List.length_eq_zero_iff.mp hg
    subst g
    exact last hw ht he
  | succ m ih =>
    rcases g with _|⟨a,g⟩
    · simp at hg
    rcases g with _|⟨d,g⟩
    · simp at hg; omega
    have ha := hu a (by simp)
    have hd := hu d (by simp)
    rw [List.cons_append,List.cons_append,portion]
    exact ih (extend hw ha.1 ha.2 hd.1) (by simp at hg; omega)
      (fun i hi => hu i (by simp [hi]))

/-- An open-ended version. Only the internal gaps need a common lower bound.
The first two and last gaps govern the cost at the ends. -/
theorem linear (hg : g.length = m+m)
    (hu : ∀ i ∈ g, l ≤ i ∧ i ≤ 4*l)
    (ha : l ≤ a) (hd : l ≤ d) (ht : l ≤ t)
    (hs : 2*l ≤ s) (h₁ : a ≤ s+d) (h₂ : t ≤ 2*l+f) :
    Feasible (z s ++ half (a::d::(g++[t])) ++ z f) := by
  rw [portion]
  exact rest (seed ha hd hs h₁) hg hu ht h₂

lemma tight (hw : Interval w 0 l) (hg : g.length = m+m)
    (hu : ∀ i ∈ g, l ≤ i ∧ i ≤ 2*l) (ht : t ≤ l+f) :
    Feasible (w ++ half (g++[t]) ++ z f) := by
  induction m generalizing w g with
  | zero =>
    have : g = [] := List.length_eq_zero_iff.mp hg
    subst g
    have hh := finish (one hw (Nat.zero_le t) f) (by omega)
    simpa [part,half,afterMarks,List.append_assoc] using hh
  | succ m ih =>
    rcases g with _|⟨a,g⟩
    · simp at hg
    rcases g with _|⟨d,g⟩
    · simp at hg; omega
    have ha := hu a (by simp)
    have hd := hu d (by simp)
    rw [List.cons_append,List.cons_append,portion]
    exact ih (shorten (one hw (Nat.zero_le a) d) (by omega) (by omega) (by omega))
      (by simp at hg; omega) (fun i hi => hu i (by simp [hi]))

lemma turn (s f : ℕ) (g : List ℕ) (h : Feasible (z s ++ half g ++ z f)) :
    Rot Feasible (marks ((s+f)::g)) := by
  have eq : marks ((s+f)::g) = z f ++ (z s ++ half g) := by
    change (z (s+f) ++ [1]) ++ marks g = _
    rw [Nat.add_comm,z_add]
    simp only [List.append_assoc,marks_after,half]
  exact ⟨_,_,eq,h⟩

end HalfZero.Four

namespace HalfZero.Four

open Midpoint

variable {l a b c d e f h i j r s t u x y k m : ℕ} {w v : Word} {g : List ℕ}

lemma backward (g : List ℕ) : (half g).reverse = half g.reverse := by
  induction g with
  | nil => rfl
  | cons i g ih =>
    have h : half (i::g) = ([1] ++ z i) ++ half g := by
      simp [half,afterMarks,List.append_assoc]
    rw [h,List.reverse_append,ih,List.reverse_append,rev_z,List.reverse_cons]
    simp [half,afterMarks,List.append_assoc]

lemma change_seam (hg : g.length = m+m)
    (hu : ∀ i ∈ g, l ≤ i ∧ i ≤ 4*l)
    (hM : l ≤ d) (hd : d ≤ 4*l) (ha : 2*l+e < a) (hu' : a ≤ 4*l)
    (he : l ≤ e) (ht : l ≤ t) :
    Rot Feasible (marks (d::a::e::(g++[t]))) := by
  have hh : Feasible (z a ++ half (d::t::(g.reverse++[e])) ++ z 0) :=
    linear (m:=m) (by simpa using hg) (fun i hi => hu i (by simpa using hi))
      hM ht he (by omega) (by omega) (by omega)
  have heq : z 0 ++ half (e::(g++[t]++[d])) ++ z a =
      (z a ++ half (d::t::(g.reverse++[e])) ++ z 0).reverse := by
    rw [List.reverse_append,List.reverse_append,backward,rev_z,rev_z]
    simp [z,run,List.append_assoc]
  have hb : Feasible (z 0 ++ half (e::(g++[t]++[d])) ++ z a) := by
    rw [heq]
    exact rev_feasible _ hh
  have h := turn 0 a _ hb
  rw [zero_add] at h
  change Rot Feasible (marks ([d] ++ a::e::(g++[t])))
  rw [join_marks]
  apply rot_swap
  rw [← join_marks]
  simpa only [List.cons_append] using h

lemma largest (hg : g.length = m+m)
    (hu : ∀ i ∈ g, l ≤ i ∧ i ≤ 4*l)
    (hM : l ≤ d) (hd : d ≤ 4*l) (ha : l ≤ a) (hu' : a ≤ d)
    (he : l ≤ e) (he' : e ≤ d) (ht : l ≤ t) (ht' : t ≤ d)
    (hh : ∀ i ∈ g, i ≤ d) :
    Rot Feasible (marks (d::a::e::(g++[t]))) := by
  by_cases hs : d < 2*l
  · have h : Interval (z l) 0 l := interval_start l
    have hu'' : ∀ i ∈ a::e::g, l ≤ i ∧ i ≤ 2*l := by
      intro i hi
      simp only [List.mem_cons] at hi
      rcases hi with rfl|rfl|hi
      · omega
      · omega
      · exact ⟨(hu _ hi).1,(hh _ hi).trans hs.le⟩
    have hv := tight h (m:=m+1) (t:=t) (f:=d-l)
      (g:=a::e::g) (by simp; omega) hu'' (by omega)
    have hrr := turn _ _ _ hv
    rwa [show l + (d-l) = d from by omega,List.cons_append,List.cons_append] at hrr
  by_cases hx : a ≤ 2*l+e
  · have hv := linear hg hu ha he ht (le_refl (2*l)) hx (f:=d-2*l) (by omega)
    have hrr := turn _ _ _ hv
    rwa [show 2*l + (d-2*l) = d from by omega] at hrr
  exact change_seam hg hu hM hd (by omega) (by omega) he ht

lemma pass (hg : g.length = m+m+1)
    (hu : ∀ i ∈ g, l ≤ i ∧ i ≤ d) (hd : l ≤ d) (h : d ≤ 4*l) :
    Rot Feasible (marks (d::g)) := by
  induction g using List.reverseRecOn with
  | nil => simp at hg
  | append_singleton g t _ =>
    have ht := hu t (by simp)
    rcases g with _|⟨a,g⟩
    · have h₀ : Interval (z d ++ part t 0) (t-d-0) (t+0-0) :=
        one (interval_start d) (Nat.zero_le t) 0
      have hh := finish h₀ (by omega)
      have hh' : Feasible (z d ++ half [t] ++ z 0) := by
        simpa [part,half,afterMarks,List.append_assoc] using hh
      simpa using turn d 0 _ hh'
    rcases g with _|⟨e,g⟩
    · simp at hg
      omega
    have ha := hu a (by simp)
    have he := hu e (by simp)
    have hm (i) (hi : i ∈ g) := hu i (by simp [hi])
    rw [List.cons_append,List.cons_append]
    exact largest (m:=m-1) (by simp at hg; omega)
      (fun i hi => ⟨(hm i hi).1,(hm i hi).2.trans h⟩)
      hd h ha.1 ha.2 he.1 he.2 ht.1 ht.2 (fun i hi => (hm i hi).2)

theorem circular (g : List ℕ) (l : ℕ) (hu : ∀ i ∈ g, l ≤ i ∧ i ≤ 4*l)
    (he : Even g.length) : Rot Feasible (marks g) := by
  by_cases hn : g = []
  · subst g
    exact ⟨[],[],rfl,all_zero 0⟩
  obtain ⟨d,hd,hmax⟩ := maximum g hn
  have h := hu d hd
  obtain ⟨p,q,rfl⟩ := List.append_of_mem hd
  rw [join_marks]
  apply rot_swap
  rw [← join_marks,List.cons_append]
  obtain ⟨k,hk⟩ := he
  apply pass (m:=k-1) _ _ h.1 h.2
  · simp only [List.length_append,List.length_cons] at hk ⊢
    omega
  · intro i hi
    have h' : i ∈ p++d::q := by simp at hi ⊢; tauto
    exact ⟨(hu i h').1,hmax i h'⟩

theorem circular_word (w : Word) (g : List ℕ) (l : ℕ)
    (hw : Rot (fun u => u = marks g) w)
    (hu : ∀ i ∈ g, l ≤ i ∧ i ≤ 4*l) (he : Even (w.count 1)) :
    Rot Feasible w := by
  obtain ⟨a,b,rfl,hg⟩ := hw
  change b ++ a = marks g at hg
  have ho : Even g.length := by
    rw [← marks_sum,← hg,List.count_append,Nat.add_comm,← List.count_append]
    exact he
  have hh := circular g l hu ho
  rw [← hg] at hh
  exact rot_swap hh

end HalfZero.Four
