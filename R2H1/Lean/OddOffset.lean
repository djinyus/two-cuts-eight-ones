import Projection
import UniformGaps
import Fourfold

/-! # Projecting a rotated word at an odd offset

An enlarged word with a cut through the copies of one zero has
a common residue at every mark. If the residue is odd and the
enlargement factor even, the same rounding rule can be used on both
strands, even at the cut.
-/

namespace HalfZero.Offset
open Flex Projection OMA.S_shuffle_square_two_cuts

variable {a b d n r c i j k q : ℕ} {u v w : Word}

def dropRank (d c x : ℕ) := (x+c)/d

lemma mono (d c : ℕ) : Monotone (dropRank d c) :=
  fun _ _ h => Nat.div_le_div_right (Nat.add_le_add_right h _)

/-- The shifted counts add up to one less than a multiple of d. -/
lemma sum_drop (hc : r+2*c+1 = d) (h : a+b = d*n+r) :
    dropRank d c a + dropRank d c b = n := by
  have hd : 0 < d := by omega
  have u := Nat.mod_add_div (a+c) d
  have v := Nat.mod_add_div (b+c) d
  have y := Nat.mod_lt (a+c) hd
  have z := Nat.mod_lt (b+c) hd
  unfold dropRank
  apply le_antisymm
  · by_contra! hlt
    have e := Nat.mul_le_mul_left d hlt
    rw [Nat.mul_succ,Nat.mul_add d ((a+c)/d) _] at e
    omega
  · by_contra! hlt
    have e := Nat.mul_le_mul_left d hlt
    rw [Nat.mul_succ,Nat.mul_add d ((a+c)/d) _] at e
    omega

lemma to_grid (hc : r+2*c+1 = d) (q : ℕ) : dropRank d c (d*q) = q := by
  have h := sum_drop (a:=d*q) (b:=r) (n:=q) hc rfl
  have he : dropRank d c r = 0 := Nat.div_eq_of_lt (by omega)
  omega

lemma share (i j : ℕ) : Mix (z i) (z j) (z (i+j)) := by
  rw [z_add]
  simpa using (one_side (z i)).app (one_side (z j)).flip

lemma at_end (hc : r+2*c+1 = d) (h : a+b = d*n+r)
    (hu : a + u.count 0 = d*q) (hv : b + v.count 0 = d*q)
    (he : n+k = q+q) (t : Mix u v (z i)) :
    Mix (Projection.project (dropRank d c) a u) (Projection.project (dropRank d c) b v) (z k) := by
  have ht : Mix u v (run 0 i ++ []) := by simpa [z] using t
  obtain ⟨x,y,u',v',_,rfl,rfl,huv⟩ := split_run ht
  cases huv
  rw [List.count_append,List.count_nil,Nat.add_zero,show (run 0 x).count 0 = x from Window.z0 _] at hu
  rw [List.count_append,List.count_nil,Nat.add_zero,show (run 0 y).count 0 = y from Window.z0 _] at hv
  change Mix (Projection.project _ a (z x ++ [])) (Projection.project _ b (z y ++ [])) _
  rw [project_run (mono _ _),project_run (mono _ _),hu,hv,to_grid hc]
  simp only [Projection.project,List.append_nil]
  have ha := mono d c (show a ≤ d*q by omega)
  have hb := mono d c (show b ≤ d*q by omega)
  rw [to_grid hc] at ha hb
  have := sum_drop hc h
  have hk : k = (q - dropRank d c a) + (q - dropRank d c b) := by omega
  rw [hk]
  exact share _ _

lemma inside (hc : r+2*c+1 = d) (h : a+b = d*n+r)
    (hu : a + u.count 0 = d*q) (hv : b + v.count 0 = d*q)
    (he : n + w.count 0 + k = q+q) (t : Mix u v (stretch d w ++ z i)) :
    Mix (Projection.project (dropRank d c) a u) (Projection.project (dropRank d c) b v) (w ++ z k) := by
  induction w generalizing a b u v n with
  | nil =>
    simp only [List.count_nil,Nat.add_zero] at he
    exact at_end hc h hu hv he (i:=i) t
  | cons x w ih =>
    fin_cases x
    · change Mix u v ((z d ++ stretch d w) ++ z i) at t
      rw [List.append_assoc] at t
      obtain ⟨l,m,u',v',hd,rfl,rfl,ht⟩ := split_run (a:=0) (n:=d) t
      have hh : (a+l)+(b+m) = d*(n+1)+r := by rw [Nat.mul_succ]; omega
      change Mix (Projection.project _ a (z l ++ u')) (Projection.project _ b (z m ++ v')) (0::(w ++ z k))
      rw [project_run (mono _ _),project_run (mono _ _)]
      refine take_one ?_ (ih (a:=a+l) (b:=b+m) hh ?_ ?_ ?_ ht)
      · have := sum_drop hc h
        have := sum_drop hc hh
        have := mono d c (show a ≤ a+l by omega)
        have := mono d c (show b ≤ b+m by omega)
        omega
      · change a + (z l ++ u').count 0 = _ at hu
        rw [List.count_append,Window.z0] at hu
        omega
      · change b + (z m ++ v').count 0 = _ at hv
        rw [List.count_append,Window.z0] at hv
        omega
      · change n+(0::w).count 0+k = q+q at he
        rw [List.count_cons_self] at he
        omega
    · change Mix u v (1 :: (stretch d w ++ z i)) at t
      change n+(1::w).count 0+k = q+q at he
      rw [List.count_cons_of_ne one_ne_zero] at he
      cases t with
      | left ht =>
        simp only [List.count_cons_of_ne one_ne_zero] at hu
        simp only [Projection.project,one_ne_zero,if_false,List.cons_append]
        exact .left (ih h hu hv he ht)
      | right ht =>
        simp only [List.count_cons_of_ne one_ne_zero] at hv
        simp only [Projection.project,one_ne_zero,if_false,List.cons_append]
        exact .right (ih h hu hv he ht)

end HalfZero.Offset

namespace HalfZero.Offset
open Flex Projection OMA.S_shuffle_square_two_cuts

variable {a b d n r c i j k q : ℕ} {u v w : Word}

lemma mix_zero_count (h : Mix u v w) : w.count 0 = u.count 0 + v.count 0 := by
  induction h with
  | nil => rfl
  | left _ ih => simp only [List.count_cons,ih]; omega
  | right _ ih => simp only [List.count_cons,ih]; omega

lemma scale_count (d : ℕ) (w : Word) : (stretch d w).count 0 = d*w.count 0 := by
  induction w with
  | nil => simp [stretch]
  | cons a w ih =>
    fin_cases a
    · change (z d ++ stretch d w).count 0 = d * (0::w).count 0
      rw [List.count_append,Window.z0,ih,List.count_cons_self,Nat.mul_succ,Nat.add_comm]
    · change (1::stretch d w).count 0 = d * (1::w).count 0
      simpa using ih

/-- A square with an odd initial remainder projects even when a zero
was split between the initial and final gaps. -/
theorem descend (hc : r+2*c+1 = d) (ha : a = d*i+r) (hb : b+r = d*j)
    (he : Even (i+w.count 0+j))
    (h : IsShuffleSquare (z a ++ (stretch d w ++ z b))) :
    IsShuffleSquare (z i ++ (w ++ z j)) := by
  obtain ⟨q,hq⟩ := he
  obtain ⟨x,ht⟩ := square_mix h
  have hx : x.count 0 = d*q := by
    have hu := mix_zero_count ht
    rw [List.count_append,List.count_append,Window.z0,Window.z0,scale_count] at hu
    have hh := congrArg (fun y => d*y) hq
    simp only [Nat.mul_add] at hh
    omega
  obtain ⟨l,m,u,v,h₀,h₁,h₂,huv⟩ := split_run (a:=0) (n:=a) ht
  have hl : l+u.count 0 = d*q := by
    rw [h₁,List.count_append,show (run 0 l).count 0 = l from Window.z0 _] at hx
    exact hx
  have hm : m+v.count 0 = d*q := by
    rw [h₂,List.count_append,show (run 0 m).count 0 = m from Window.z0 _] at hx
    exact hx
  have hs : l+m = d*i+r := by omega
  have hh := inside hc hs hl hm hq huv
  let f := dropRank d c
  have ht' : Mix (Projection.project f 0 x) (Projection.project f 0 x) (z i ++ (w ++ z j)) := by
    have hl' : Projection.project f 0 x = z (f l) ++ Projection.project f l u := by
      rw [h₁]
      change Projection.project (dropRank d c) 0 (z l ++ u) = _
      rw [project_run (mono d c),Nat.zero_add,show dropRank d c 0 = 0 by simpa using to_grid hc 0,
        Nat.sub_zero]
    have hm' : Projection.project f 0 x = z (f m) ++ Projection.project f m v := by
      rw [h₂]
      change Projection.project (dropRank d c) 0 (z m ++ v) = _
      rw [project_run (mono d c),Nat.zero_add,show dropRank d c 0 = 0 by simpa using to_grid hc 0,
        Nat.sub_zero]
    have hsub := (share (f l) (f m)).app hh
    have hi : f l + f m = i := sum_drop hc hs
    rw [hi,← hl',← hm'] at hsub
    exact hsub
  exact ht'.square

end HalfZero.Offset

namespace HalfZero.Offset
open Flex Projection OMA.S_shuffle_square_two_cuts

def shave (d a : ℕ) := d*a-1

def surround (x : Bit) : Word := if x = 0 then [0] else [0,1,0]

def restore (w : Word) : Word := (expand w).flatMap surround

lemma restore_cat (w v : Word) : restore (w ++ v) = restore w ++ restore v := by
  simp [restore,expand_append]

lemma put (x : ℕ) : (z x).flatMap surround = z x := by
  induction x with
  | zero => rfl
  | succ x ih =>
    rw [z_add,List.flatMap_append,ih]
    rfl

lemma restore_gap (x : ℕ) : restore (z x) = z (2*x) := by
  rw [restore,double_z,put]

lemma restore_bit : restore [1] = z 1 ++ [1] ++ z 1 := rfl

lemma first_half (a : ℕ) (g : List ℕ) : half (a::g) = [1] ++ z a ++ half g := by
  simp [half,afterMarks,List.append_assoc]

lemma restored {d : ℕ} (hd : 0 < d) {g : List ℕ} (hg : ∀ i ∈ g, 0 < i) :
    restore (half (g.map (shave d))) = z 1 ++ stretch (2*d) (half g) ++ z 1 := by
  induction g with
  | nil => rfl
  | cons a g ih =>
    have ha := Nat.mul_pos hd (hg a (by simp))
    have hj : z 1 ++ z (2 * shave d a) ++ z 1 = z (2*d*a) := by
      rw [← z_add,← z_add,Nat.mul_assoc]
      unfold shave
      congr 1
      omega
    rw [List.map_cons,first_half,first_half,restore_cat,restore_cat,restore_bit,
      restore_gap,ih (fun i hi => hg i (by simp [hi])),stretch_append,stretch_append,
      stretch_first,stretch_gap,← hj]
    simp only [List.append_assoc]

lemma restore_square {a b d : ℕ} {g : List ℕ} (hd : 0 < d) (hg : ∀ i ∈ g, 0 < i)
    (h : Feasible (z a ++ half (g.map (shave d)) ++ z b)) :
    IsShuffleSquare (z (2*a+1) ++ (stretch (2*d) (half g) ++ z (2*b+1))) := by
  have hh : IsShuffleSquare (restore (z a ++ half (g.map (shave d)) ++ z b)) :=
    square_map surround ((feasible_iff _).mp h)
  rw [restore_cat,restore_cat,restore_gap,restore_gap,restored hd hg] at hh
  rw [z_add (2*a) 1,show 2*b+1 = 1+2*b by omega,z_add 1 (2*b)]
  simpa only [List.append_assoc] using hh

/-- Drop the last copy of each zero gap in a dilation, before testing a
fixed starting gap. Restoring it by surrounding the marks leaves odd
lengths at both ends of the word. -/
theorem project_seam {a b d D : ℕ} {g : List ℕ} (hd : 0 < d) (hD : 0 < D)
    (hg : ∀ i ∈ g, 0 < i) (hs : a+b = shave d D)
    (he : Even (D+(half g).count 0))
    (h : Feasible (z a ++ half (g.map (shave d)) ++ z b)) :
    ∃ i j, i+j = D ∧ IsShuffleSquare (z i ++ (half g ++ z j)) := by
  let i := a/d
  let r := a%d
  have ha : a = d*i+r := by unfold i r; exact (Nat.div_add_mod _ _).symm
  have hr : r < d := Nat.mod_lt _ hd
  have hm := Nat.mul_pos hd hD
  unfold shave at hs
  have hi : i ≤ D := by
    by_contra! hlt
    have := Nat.mul_le_mul_left d hlt
    rw [Nat.mul_succ] at this
    omega
  let j := D-i
  have hij : i+j = D := Nat.add_sub_of_le hi
  have hv : d*i+d*j = d*D := by rw [← Nat.mul_add,hij]
  refine ⟨i,j,hij,?_⟩
  refine descend (r:=2*r+1) (c:=d-r-1) ?_ ?_ ?_ ?_ (restore_square hd hg h)
  · omega
  · rw [Nat.mul_assoc]; omega
  · rw [Nat.mul_assoc]; omega
  · rw [show i+(half g).count 0+j = D+(half g).count 0 by omega]
    exact he

end HalfZero.Offset

namespace HalfZero.Offset
open Flex Midpoint OMA.S_shuffle_square_two_cuts

variable {a b d n r c i j D : ℕ} {u v w : Word} {g : List ℕ}

lemma cut_at (f : ℕ → ℕ) (h : marks (g.map f) = u ++ v) (hv : v ≠ []) :
    ∃ (s t : List ℕ) (D i j : ℕ), g = s ++ D::t ∧
      f D = i+j ∧ u = marks (s.map f) ++ z i ∧ v = z j ++ [1] ++ marks (t.map f) := by
  induction g generalizing u v with
  | nil =>
    have hu : u ++ v = [] := h.symm
    exact (hv (List.append_eq_nil_iff.mp hu).2).elim
  | cons a g ih =>
    change (z (f a) ++ [1]) ++ marks (g.map f) = u ++ v at h
    rw [List.append_assoc] at h
    rcases List.append_eq_append_iff.mp h with ⟨x,hx,he⟩|⟨x,hx,he⟩
    · cases x with
      | nil =>
        refine ⟨[],g,a,f a,0,rfl,rfl,?_,?_⟩
        · change u = [] ++ z (f a)
          simpa using hx
        · simpa only [show z 0 = [] from rfl,List.nil_append] using he.symm
      | cons q y =>
        simp only [List.cons_append,List.nil_append,List.cons.injEq] at he
        obtain ⟨rfl,he⟩ := he
        obtain ⟨s,t,D,i,j,hg,hs,hu,hw⟩ := ih he hv
        refine ⟨a::s,t,D,i,j,by simp [hg],hs,?_,hw⟩
        rw [hx,hu]
        change z (f a) ++ 1 :: (marks (s.map f) ++ z i) =
          ((z (f a) ++ [1]) ++ marks (s.map f)) ++ z i
        simp [List.append_assoc]
    · obtain ⟨i,j,rfl,rfl,hs⟩ := zero_split hx
      exact ⟨[],g,a,i,j,rfl,hs,rfl,by rw [he,List.append_assoc]⟩

lemma start_cut {F : Word → Prop} (h : Rot F (marks (D::g))) :
    ∃ u v, marks (D::g) = u ++ v ∧ v ≠ [] ∧ F (v ++ u) := by
  obtain ⟨u,v,hu,hv⟩ := h
  by_cases hn : v = []
  · subst v
    rw [List.append_nil] at hu
    refine ⟨[],marks (D::g),rfl,?_,?_⟩
    · change (z D ++ [1]) ++ marks g ≠ []
      simp
    · rw [List.append_nil,hu]
      exact hv
  · exact ⟨u,v,hu,hn,hv⟩

lemma install {g : List ℕ} {P : Word → Prop} (hs : i+j = D)
    (h : P (z i ++ (half g ++ z j))) : Rot P (marks (D::g)) := by
  refine ⟨z j,z i ++ half g,?_,?_⟩
  · change (z D ++ [1]) ++ marks g = _
    rw [show D = j+i by omega,z_add,show half g = [1] ++ marks g from (marks_after _).symm]
    simp only [List.append_assoc]
  · rwa [List.append_assoc]

theorem rotate_back (d : ℕ) (hd : 0 < d) (hg : ∀ i ∈ g, 0 < i)
    (hz : Even ((marks g).count 0)) (hr : Rot Feasible (marks (g.map (shave d)))) :
    Rot IsShuffleSquare (marks g) := by
  rcases g with _|⟨a,g⟩
  · exact ⟨[],[],rfl,(show Mix [] [] [] from .nil).square⟩
  obtain ⟨u,v,hu,hv,hf⟩ := start_cut (D:=shave d a) (g:=g.map (shave d)) hr
  obtain ⟨s,t,D,i,j,h₀,he,h₁,h₂⟩ := cut_at (g:=a::g) (shave d) hu hv
  rw [h₀] at hg hz ⊢
  have ht : ∀ i ∈ t ++ s, 0 < i := by
    intro i hi
    apply hg
    simp at hi ⊢
    tauto
  have hD : 0 < D := hg D (by simp)
  have hc : Even (D+(half (t ++ s)).count 0) := by
    change Even (D+(afterMarks (t ++ s) ++ [1]).count 0)
    rw [← marks_after,join_marks,List.count_append]
    rw [join_marks] at hz
    change Even ((marks s ++ (z D ++ [1] ++ marks t)).count 0) at hz
    simp only [List.count_append,Window.z0,show ([1]:Word).count 0 = 0 by decide,
      Nat.add_zero,Nat.zero_add] at hz ⊢
    rwa [Nat.add_comm ((marks s).count 0),Nat.add_assoc] at hz
  have hh : Feasible (z j ++ half ((t++s).map (shave d)) ++ z i) := by
    rw [h₁,h₂] at hf
    unfold half
    rw [← marks_after,List.map_append,join_marks]
    simpa only [List.append_assoc] using hf
  obtain ⟨x,y,hxy,hy⟩ := project_seam hd hD ht (by omega : j+i = shave d D) hc hh
  rw [join_marks]
  apply rot_swap
  rw [← join_marks,List.cons_append]
  exact install hxy hy

end HalfZero.Offset

namespace HalfZero.Offset
open Midpoint OMA.S_shuffle_square_two_cuts

/-- All circular gaps are positive and their ratio is strictly below four. -/
theorem strict_four (g : List ℕ) (l : ℕ) (hl : 0 < l)
    (hu : ∀ i ∈ g, l ≤ i ∧ i < 4*l)
    (ho : Even g.length) (hz : Even ((marks g).count 0)) :
    Rot IsShuffleSquare (marks g) := by
  refine rotate_back 3 (by decide) (fun i hi => hl.trans_le (hu i hi).1) hz ?_
  apply Four.circular _ (3*l-1) _ (by simpa using ho)
  intro x hx
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  have := hu i hi
  unfold shave
  omega

theorem strict_four_word (w : Word) (g : List ℕ) (l : ℕ) (hl : 0 < l)
    (hw : Rot (fun u => u = marks g) w)
    (hu : ∀ i ∈ g, l ≤ i ∧ i < 4*l) (he : ∀ i, Even (w.count i)) :
    Rot IsShuffleSquare w := by
  obtain ⟨a,b,rfl,hg⟩ := hw
  change b ++ a = marks g at hg
  have hc (i : Bit) : Even ((marks g).count i) := by
    rw [← hg,List.count_append,Nat.add_comm,← List.count_append]
    exact he i
  have hh := strict_four g l hl hu (by rw [← marks_sum]; exact hc 1) (hc 0)
  rw [← hg] at hh
  exact rot_swap hh

end HalfZero.Offset

namespace HalfZero.Offset
open Flex Pad Projection OMA.S_shuffle_square_two_cuts

def trail (w : Word) : Word :=
  w.flatMap (fun x => if x = 0 then [0] else [1,0])

lemma trail_cat (u v : Word) : trail (u ++ v) = trail u ++ trail v := List.flatMap_append

lemma trail_count (w : Word) : (trail w).count 0 = w.length := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    fin_cases a <;> simp [trail] at ih ⊢ <;> omega

lemma trail_rev (w : Word) : (trail w.reverse).reverse = lead w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [List.reverse_cons,trail_cat,List.reverse_append,ih]
    fin_cases a <;> rfl

lemma last_zero (w : Word) (hne : w ≠ []) : ∃ t, trail w = t ++ z 1 := by
  induction w using List.reverseRecOn with
  | nil => contradiction
  | append_singleton w a _ =>
    rw [trail_cat]
    fin_cases a
    · exact ⟨trail w,rfl⟩
    · exact ⟨trail w ++ [1],(List.append_assoc (trail w) [1] (z 1)).symm⟩

lemma surround_trail (w : Word) :
    z 1 ++ stretch 2 (trail w) = restore w ++ z 1 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change z 1 ++ stretch 2 (trail ([a] ++ w)) = restore ([a] ++ w) ++ z 1
    rw [trail_cat,stretch_append,restore_cat]
    have he : z 1 ++ stretch 2 (trail [a]) = restore [a] ++ z 1 := by
      fin_cases a <;> rfl
    rw [← List.append_assoc,he,List.append_assoc,ih,List.append_assoc]

/-- Insert one zero just after each one. The resulting
word is an ordinary square whenever the input passed the price test
and its length was even. -/
theorem trail_square (w : Word) (h : Feasible w) (he : Even w.length) :
    IsShuffleSquare (trail w) := by
  by_cases hn : w = []
  · subst w
    exact (show Mix [] [] [] from .nil).square
  obtain ⟨t,ht⟩ := last_zero w hn
  have hh : IsShuffleSquare (restore w) := square_map surround ((feasible_iff _).mp h)
  have hc : restore w = z 1 ++ (stretch 2 t ++ z 1) := by
    have hu := (surround_trail w).symm
    rw [ht,stretch_append,stretch_gap,Nat.mul_one,show z 2 = z 1 ++ z 1 from rfl] at hu
    suffices hq : restore w ++ z 1 = (z 1 ++ (stretch 2 t ++ z 1)) ++ z 1 from
      List.append_cancel_right hq
    simpa only [List.append_assoc] using hu
  rw [hc] at hh
  have ht' : Even (0+t.count 0+1) := by
    rw [← trail_count,ht,List.count_append,Window.z0] at he
    simpa using he
  rw [ht]
  exact descend (r:=1) (c:=0) (by decide) rfl rfl ht' hh

theorem lead_square (w : Word) (h : Feasible w) (he : Even w.length) :
    IsShuffleSquare (lead w) := by
  obtain ⟨x,hx⟩ := square_mix (trail_square _ (rev_feasible _ h) (by simpa using he))
  rw [← trail_rev]
  exact hx.rev.square

variable {w : Word}

lemma same_length (a b c : Word) (σ : Equiv.Perm (Fin 3)) :
    (List.ofFn fun i => ![a,b,c] (σ i)).flatten.length = (a ++ b ++ c).length := by
  rw [List.length_flatten,List.map_ofFn,List.sum_ofFn]
  change ∑ i, (![a,b,c] (σ i)).length = _
  rw [Equiv.sum_comp σ (fun i => (![a,b,c] i).length)]
  simp [Fin.sum_univ_succ]

/-- The extra operation changes the letters within the three pieces.
The two cuts at the original symbol boundaries can be retained. -/
theorem same_cuts (h : Blocks Feasible w) (he : Even w.length) :
    Blocks (fun u => IsShuffleSquare (trail u) ∧ IsShuffleSquare (lead u)) w := by
  obtain ⟨a,b,c,rfl,σ,hf⟩ := h
  have hh := same_length a b c σ
  have hz : Even (List.ofFn fun i => ![a,b,c] (σ i)).flatten.length := hh.symm ▸ he
  exact ⟨a,b,c,rfl,σ,trail_square _ hf hz,lead_square _ hf hz⟩

theorem both_squares (h : Blocks Feasible w) (he : Even w.length) :
    Blocks IsShuffleSquare (trail w) ∧ Blocks IsShuffleSquare (lead w) :=
  ⟨through_blocks trail trail_cat (same_cuts h he) (fun _ hu => hu.1),
    through_blocks lead lead_cat (same_cuts h he) (fun _ hu => hu.2)⟩

theorem small_squares (h : Even (w.count 1)) (hn : w.count 1 ≤ 16) (he : Even w.length) :
    Blocks IsShuffleSquare (trail w) ∧ Blocks IsShuffleSquare (lead w) :=
  both_squares (h1_sixteen w h hn) he

end HalfZero.Offset
