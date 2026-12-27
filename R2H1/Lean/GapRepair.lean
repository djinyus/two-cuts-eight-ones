import Descent

/-! # Arithmetic conditions for repairing a split zero

Number the zero gaps in the base word x ++ y ++ c by the number of
preceding ones. If the repair fails, two disjoint sets of gaps have
the same total length, with the two special sites on opposite sides.
An extra necessary condition holds when y ends in zero.
-/

namespace HalfZero.Descent
open Flex OMA.R_shuffle_square_two_cuts_R2_H1_R1 Finset

noncomputable def fee : Word → Price → ℤ :=
  OMA.R_shuffle_square_two_cuts_R2.weights_exist.choose

lemma empty_fee : ∀ p, fee [] p = 0 :=
  OMA.R_shuffle_square_two_cuts_R2.weights_exist.choose_spec.1

lemma add_fee : ∀ v a p, fee (v ++ [a]) p =
    fee v p + if a = 0 then p (v.count 1) else 0 :=
  OMA.R_shuffle_square_two_cuts_R2.weights_exist.choose_spec.2

/-- Count zeros preceded by exactly i ones. -/
noncomputable def gap (w : Word) (i : ℕ) : ℤ :=
  fee w (fun k => if i = k then 1 else 0)

def span (w : Word) := range (w.count 1 + 1)

def Split (x y c : Word) :=
  Feasible (expand x ++ [0] ++ expand y ++ [0] ++ expand c)

def Success (x y c : Word) := Blocks Feasible (y ++ x ++ [0] ++ c)

def Cover (x y c : Word) (R B : ℕ → ℕ) :=
  Monotone R ∧ Monotone B ∧ (∀ i, R i + B i = i) ∧
  R ((x++y++c).count 1) = B ((x++y++c).count 1) ∧
  ∀ p, cheap p → 0 ≤ 2*fee (x++y++c) (U R B p) +
    U R B p (x.count 1) + U R B p ((x++y).count 1)

variable {x y c : Word} {R B : ℕ → ℕ}

lemma cover_of_split (h : Split x y c) : ∃ R B, Cover x y c R B := by
  unfold Split at h
  simp only [← Flex.double] at h
  obtain ⟨R,B,hr,hb,ht,eq,hp⟩ := paid fee empty_fee add_fee h
  have marks (s : Word) := (twice fee empty_fee add_fee s (fun _ => 0)).1
  simp [List.count_append,marks] at eq
  refine ⟨R,B,hr,hb,ht,by simpa [List.count_append] using eq,?_⟩
  intro p h₁
  have e := weight_sites fee empty_fee add_fee (stretch 2 x) (stretch 2 y)
    (stretch 2 c) 1 1 (U R B p)
  rw [← stretch_append,← stretch_append,marks,marks,(twice fee empty_fee add_fee _ _).2] at e
  simpa only [e,Nat.cast_one,one_mul] using
    (show 0 ≤ fee (stretch 2 x ++ List.replicate 1 0 ++ stretch 2 y ++
      List.replicate 1 0 ++ stretch 2 c) (U R B p) from hp p h₁)

lemma unit_u (R B : ℕ → ℕ) {p : Price} (hp : cheap p) (i : ℕ) :
    -1 ≤ U R B p i ∧ U R B p i ≤ 1 := by
  have := hp (R i)
  have := hp (B i)
  unfold U
  omega

lemma left_loss (h : Cover x y c R B) (bad : ¬ Success x y c) :
    ∃ p, cheap p ∧ fee (x++y++c) (U R B p) = 0 ∧
      U R B p (x.count 1) = -1 ∧ U R B p ((x++y).count 1) = 1 := by
  obtain ⟨hr,hb,ht,he,hp⟩ := h
  by_contra! h
  apply bad
  refine prefix_cut (a:=y) (b:=x++[0]) (c:=c) (by simp [List.append_assoc]) ?_
  refine fixed fee empty_fee add_fee R B hr hb ht _ ?_ ?_
  · simpa [List.count_append] using he
  intro p h₁
  have e := weight_insert fee empty_fee add_fee x (y++c) 1 (U R B p)
  simp only [List.replicate_one,List.append_assoc,Nat.cast_one,one_mul] at e ⊢
  rw [e,← List.append_assoc x y c]
  have H := h p h₁
  have := hp p h₁
  have := unit_u R B h₁ (x.count 1)
  have := unit_u R B h₁ ((x++y).count 1)
  by_contra! hh
  exact H (by omega) (by omega) (by omega)

lemma linear (w : Word) (f : Price) :
    fee w f = ∑ k ∈ span w, gap w k * f k :=
  weight_profile fee empty_fee add_fee w _ le_rfl f

lemma sides (w : Word) {f : Price} (hf : cheap f) :
    fee w f = (∑ k ∈ (span w).filter (fun k => f k = 1), gap w k) -
      ∑ k ∈ (span w).filter (fun k => f k = -1), gap w k := by
  rw [linear,sum_filter,sum_filter,← sum_sub_distrib]
  apply sum_congr rfl
  intro k _
  have := hf k
  rcases (show f k = -1 ∨ f k = 0 ∨ f k = 1 by omega) with e|e|e <;> simp [e]

def Tie (w : Word) (i j : ℕ) : Prop :=
  ∃ A B : Finset ℕ, A ⊆ span w ∧ B ⊆ span w ∧ Disjoint A B ∧
    i ∈ A ∧ j ∈ B ∧ ∑ k ∈ A, gap w k = ∑ k ∈ B, gap w k

lemma sites (x y c : Word) :
    x.count 1 ∈ span (x++y++c) ∧ (x++y).count 1 ∈ span (x++y++c) := by
  simp only [span,mem_range,List.count_append]
  omega

theorem tie_of_failure (h : Split x y c) (bad : ¬ Success x y c) :
    Tie (x++y++c) (x.count 1) ((x++y).count 1) := by
  obtain ⟨R,B,g⟩ := cover_of_split h
  obtain ⟨p,hp,e,a,b⟩ := left_loss g bad
  rw [sides _ (unit_u R B hp)] at e
  refine ⟨_,_,filter_subset (fun k => U R B p k = -1) (span (x++y++c)),
    filter_subset (fun k => U R B p k = 1) _,?_,mem_filter.mpr ⟨(sites x y c).1,a⟩,
    mem_filter.mpr ⟨(sites x y c).2,b⟩,(sub_eq_zero.mp e).symm⟩
  apply disjoint_left.mpr
  intro k hk hk'
  have := (mem_filter.mp hk).2
  have := (mem_filter.mp hk').2
  omega

theorem separated (h : Split x y c)
    (sep : ¬ Tie (x++y++c) (x.count 1) ((x++y).count 1)) : Success x y c :=
  Classical.byContradiction fun bad => sep (tie_of_failure h bad)

lemma congruent {w : Word} {i j : ℕ} (h : Tie w i j) (d : ℤ)
    (hd : ∀ k ∈ span w, k ≠ i → k ≠ j → d ∣ gap w k) :
    d ∣ gap w i - gap w j := by
  obtain ⟨A,B,ha,hb,hdis,hi,hj,e⟩ := h
  have sa : d ∣ ∑ k ∈ A.erase i, gap w k := by
    refine dvd_sum fun k hk => ?_
    obtain ⟨hn,hk⟩ := mem_erase.mp hk
    exact hd k (ha hk) hn (fun h => disjoint_left.mp hdis hk (h.symm ▸ hj))
  have sb : d ∣ ∑ k ∈ B.erase j, gap w k := by
    refine dvd_sum fun k hk => ?_
    obtain ⟨hn,hk⟩ := mem_erase.mp hk
    exact hd k (hb hk) (fun h => disjoint_left.mp hdis (h.symm ▸ hi) hk) hn
  rw [← add_sum_erase _ _ hi,← add_sum_erase _ _ hj] at e
  have eq : gap w i - gap w j = (∑ k ∈ B.erase j, gap w k) - ∑ k ∈ A.erase i, gap w k := by omega
  rw [eq]
  exact dvd_sub sb sa

theorem modular (h : Split x y c) (d : ℤ)
    (hd : ∀ k ∈ span (x++y++c), k ≠ x.count 1 → k ≠ (x++y).count 1 →
      d ∣ gap (x++y++c) k)
    (hne : ¬ d ∣ gap (x++y++c) (x.count 1) - gap (x++y++c) ((x++y).count 1)) :
    Success x y c :=
  separated h (fun t => hne (congruent t d hd))

/-- Moving a trailing zero of y to the front gives a third integral placement. -/
lemma third_loss (h : Cover x (y++[0]) c R B) (bad : ¬ Success x (y++[0]) c) :
    let v := x ++ (y++[0]) ++ c
    ∃ p, cheap p ∧ fee v (U R B p) = -1 ∧ U R B p 0 = 0 ∧
      U R B p (x.count 1) = 1 ∧ U R B p ((x++(y++[0])).count 1) = 1 := by
  intro v
  obtain ⟨hr,hb,ht,he,hp⟩ := h
  by_contra! h
  apply bad
  refine prefix_cut (a:=y) (b:=[0]++x) (c:=[0]++c) (by simp [List.append_assoc]) ?_
  have e : [0] ++ x ++ y ++ ([0] ++ c) = [0] ++ v := by simp [v,List.append_assoc]
  rw [e]
  refine fixed fee empty_fee add_fee R B hr hb ht _ ?_ ?_
  · simpa [v,List.count_append] using he
  intro p h₁
  have E := weight_insert fee empty_fee add_fee [] v 1 (U R B p)
  simp only [List.replicate_one,List.nil_append,List.count_nil,Nat.cast_one,one_mul] at E
  rw [E]
  have H := h p h₁
  have := hp p h₁
  have := unit_u R B h₁ (x.count 1)
  have := unit_u R B h₁ ((x++(y++[0])).count 1)
  have h₀ : 0 ≤ U R B p 0 := by
    have e₀ : R 0 = B 0 := by have := ht 0; omega
    unfold U
    rw [e₀]
    omega
  by_contra! hh
  unfold v at *
  exact H (by omega) (by omega) (by omega) (by omega)

/-- A second arithmetic obstruction, independent of how many ones occur.
Only the initial gap may break the common divisibility condition. -/
theorem trailing (h : Split x (y++[0]) c) (d : ℤ) (hd : 1 < d)
    (multiple : ∀ k ∈ span (x++(y++[0])++c), k ≠ 0 →
      d ∣ gap (x++(y++[0])++c) k) : Success x (y++[0]) c := by
  by_contra bad
  obtain ⟨R,B,g⟩ := cover_of_split h
  obtain ⟨p,_,loss,h₀,_,_⟩ := third_loss g bad
  have dv : d ∣ fee (x++(y++[0])++c) (U R B p) := by
    rw [linear]
    refine dvd_sum fun k hk => ?_
    by_cases hz : k = 0
    · simp [hz,h₀]
    · exact dvd_mul_of_dvd_left (multiple k hk hz) _
  rw [loss] at dv
  have one : d ∣ (1:ℤ) := by simpa using dv
  have := Int.le_of_dvd (by decide : (0:ℤ) < 1) one
  omega

lemma gap_total (w : Word) : (∑ k ∈ span w, gap w k) = (w.count 0 : ℤ) := by
  have e : fee w (fun _ => 1) = (w.count 0 : ℤ) := by
    induction w using List.reverseRecOn with
    | nil => exact empty_fee _
    | append_singleton w a ih =>
      rw [add_fee,ih]
      fin_cases a <;> simp
  rw [linear] at e
  simpa using e

/-- An odd gap away from the two sites is necessary for failure. -/
theorem parity (h : Split x y c) (ho : Odd ((x++y++c).count 0))
    (even : ∀ k ∈ span (x++y++c), k ≠ x.count 1 → k ≠ (x++y).count 1 →
      2 ∣ gap (x++y++c) k) : Success x y c := by
  by_contra bad
  let w := x++y++c
  let i := x.count 1
  let j := (x++y).count 1
  have t : Tie w i j := tie_of_failure h bad
  have diff := congruent t 2 even
  obtain ⟨A,B,ha,hb,hdis,hi,hj,_⟩ := t
  have ne : j ≠ i := fun e => disjoint_left.mp hdis (e.symm ▸ hi) hj
  have rest : (2:ℤ) ∣ ∑ k ∈ ((span w).erase i).erase j, gap w k := by
    refine dvd_sum fun k hk => ?_
    obtain ⟨nj,hk⟩ := mem_erase.mp hk
    obtain ⟨ni,hk⟩ := mem_erase.mp hk
    exact even k hk ni nj
  have e := gap_total w
  rw [← add_sum_erase _ _ (ha hi),← add_sum_erase _ _ (mem_erase.mpr ⟨ne,hb hj⟩)] at e
  change Odd (w.count 0) at ho
  obtain ⟨k,hk⟩ := ho
  omega

/-- The extra cut position gives a second congruence. It needs no
divisibility at the initial gap or at either of the two sites. -/
theorem trailing_modular (h : Split x (y++[0]) c) (d : ℤ)
    (multiple : ∀ k ∈ span (x++(y++[0])++c), k ≠ 0 → k ≠ x.count 1 →
      k ≠ (x++(y++[0])).count 1 → d ∣ gap (x++(y++[0])++c) k)
    (hne : ¬ d ∣ gap (x++(y++[0])++c) (x.count 1) +
      gap (x++(y++[0])++c) ((x++(y++[0])).count 1) + 1) :
    Success x (y++[0]) c := by
  by_contra bad
  let w := x++(y++[0])++c
  let i := x.count 1
  let j := (x++(y++[0])).count 1
  have t : Tie w i j := tie_of_failure h bad
  obtain ⟨A,B,ha,hb,hdis,hi,hj,_⟩ := t
  have ne : j ≠ i := fun e => disjoint_left.mp hdis (e.symm ▸ hi) hj
  obtain ⟨R,B',g⟩ := cover_of_split h
  obtain ⟨p,_,loss,h₀,ei,ej⟩ := third_loss g bad
  let f := U R B' p
  have rest : d ∣ ∑ k ∈ ((span w).erase i).erase j, gap w k * f k := by
    refine dvd_sum fun k hk => ?_
    obtain ⟨nj,hk⟩ := mem_erase.mp hk
    obtain ⟨ni,hk⟩ := mem_erase.mp hk
    by_cases hz : k = 0
    · simp [hz,f,h₀]
    · exact dvd_mul_of_dvd_left (multiple k hk hz ni nj) _
  change fee w f = -1 at loss
  change f i = 1 at ei
  change f j = 1 at ej
  rw [linear,← add_sum_erase _ _ (ha hi),← add_sum_erase _ _ (mem_erase.mpr ⟨ne,hb hj⟩),
    ei,ej,mul_one,mul_one] at loss
  apply hne
  change d ∣ gap w i + gap w j + 1
  have e : gap w i + gap w j + 1 =
      -(∑ k ∈ ((span w).erase i).erase j, gap w k * f k) := by omega
  rw [e]
  exact dvd_neg.mpr rest

/-- Only profiles with a tie and an odd gap elsewhere remain. -/
theorem single_remaining : Single ↔
    ∀ x y c : Word, Odd ((x++y++c).count 0) → Split x y c →
      Tie (x++y++c) (x.count 1) ((x++y).count 1) →
      (∃ k ∈ span (x++y++c), k ≠ x.count 1 ∧ k ≠ (x++y).count 1 ∧
        ¬ 2 ∣ gap (x++y++c) k) → Success x y c := by
  constructor
  · intro h x y c ho hs _ _
    exact h x y c ho hs
  · intro h x y c ho hs
    by_contra bad
    apply bad
    apply h x y c ho hs (tie_of_failure hs bad)
    by_contra! hnone
    exact bad (parity hs ho hnone)

end HalfZero.Descent
