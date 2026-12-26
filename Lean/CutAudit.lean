import OMAReductions.R_shuffle_square_two_cuts_R2

/-! Independent reverse implication for the two-cut reduction. Does
not invoke the conjecture. The proposed answer is a hypothesis. -/

namespace Shuf.Audit
open Finset
open OMA.S_shuffle_square_two_cuts
open OMA.R_shuffle_square_two_cuts_R2

lemma price_sum (Z Q : Finset ℕ) (R B : ℕ → ℕ) (hq : Q ⊆ Z)
    (hw : ∀ p : ℕ → ℤ, ∑ i ∈ Q, p (R i) = ∑ i ∈ Z \ Q, p (B i)) :
    ∀ p : ℕ → ℤ, 0 ≤ ∑ i ∈ Z, max (p (R i)) (-p (B i)) := by
  intro p
  let c := fun i => max (p (R i)) (-p (B i))
  have h₁ : ∑ i ∈ Q, p (R i) ≤ ∑ i ∈ Q, c i :=
    sum_le_sum (fun i _ => le_max_left _ _)
  have h₂ : (∑ i ∈ Z \ Q, -p (B i)) ≤ ∑ i ∈ Z \ Q, c i :=
    sum_le_sum (fun i _ => le_max_right _ _)
  rw [sum_neg_distrib] at h₂
  rw [hw] at h₁
  change 0 ≤ ∑ i ∈ Z, c i
  rw [← sum_sdiff hq]
  linarith

lemma color_pairs (Z Q : Finset ℕ) (R B : ℕ → ℕ) (hq : Q ⊆ Z)
    (hw : ∀ p : ℕ → ℤ, ∑ i ∈ Q, p (R i) = ∑ i ∈ Z \ Q, p (B i)) :
    ∀ U, ¬ (SimpleGraph.fromRel (fun i j : ↥Z => R i = B j)).IsTutteViolator U := by
  classical
  let G := SimpleGraph.fromRel (fun i j : ↥Z => R i = B j)
  let r : ↥Q → ℕ := fun i => R i
  let b : ↥(Z \ Q) → ℕ := fun i => B i
  have eh (p : ℕ → ℤ) : ∑ i, p (r i) = ∑ i, p (b i) := by
    exact (sum_attach Q (fun i => p (R i))).trans
      ((hw p).trans (sum_attach (Z \ Q) (fun i => p (B i))).symm)
  have hc (j : ℕ) : Fintype.card {i // r i = j} = Fintype.card {i // b i = j} := by
    have e := eh (fun x => if x = j then 1 else 0)
    simp only [sum_boole,Int.natCast_inj] at e
    simpa only [Fintype.card_subtype] using e
  let f := fun j => Fintype.equivOfCardEq (hc j)
  let g : ↥Q ≃ ↥(Z \ Q) := (Equiv.sigmaFiberEquiv r).symm.trans
    ((Equiv.sigmaCongrRight f).trans (Equiv.sigmaFiberEquiv b))
  have hg (i : ↥Q) : R i = B (g i) := (f (r i) ⟨i,rfl⟩).property.symm
  let X : Set ↥Z := {i | i.val ∈ Q}
  let Y : Set ↥Z := {i | i.val ∉ Q}
  let ex : X ≃ ↥Q := {
    toFun := fun i => ⟨i.val.val,i.property⟩
    invFun := fun i => ⟨⟨i.val,hq i.property⟩,i.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  let ey : ↥(Z \ Q) ≃ Y := {
    toFun := fun i => ⟨⟨i.val,(mem_sdiff.mp i.property).1⟩,(mem_sdiff.mp i.property).2⟩
    invFun := fun i => ⟨i.val.val,mem_sdiff.mpr ⟨i.val.property,i.property⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  let m := ex.trans (g.trans ey)
  have hdis : Disjoint X Y := Set.disjoint_left.mpr (fun _ hx hy => hy hx)
  have hadj (i : X) : G.Adj i (m i) :=
    ⟨hdis.ne_of_mem i.property (m i).property,Or.inl (hg (ex i))⟩
  apply (SimpleGraph.tutte (G:=G)).mp
  obtain ⟨M,hM,hm⟩ :=
    SimpleGraph.Subgraph.IsMatching.exists_of_disjoint_sets_of_equiv hdis m hadj
  refine ⟨M,hm,?_⟩
  intro i
  rw [hM]
  exact Classical.em (i.val ∈ Q)

lemma necessity (w : List (Fin 2)) (h : IsShuffleSquare w) :
    let O := (Finset.range w.length).filter fun i => w[i]? = some 1
    let Z := (Finset.range w.length).filter fun i => w[i]? = some 0
    ∃ A : Finset ℕ, A ⊆ O ∧ A.card = (O \ A).card ∧
      let R := fun i : ℕ => (A.filter (· < i)).card
      let B := fun i : ℕ => ((O \ A).filter (· < i)).card
      (∀ p : ℕ → ℤ, 0 ≤ ∑ i ∈ Z, max (p (R i)) (-p (B i))) ∧
      ∀ U, ¬ (SimpleGraph.fromRel (fun i j : ↥Z => R i = B j)).IsTutteViolator U := by
  intro O Z
  obtain ⟨S,hS⟩ := h
  let A := O ∩ S
  let Q := Z ∩ S
  have ha : A ⊆ O := inter_subset_left
  have hq : Q ⊆ Z := inter_subset_left
  have hj : A ∪ Q = (Finset.range w.length) ∩ S := by
    ext i
    have hi : i < w.length → w[i]? = some 0 ∨ w[i]? = some 1 := by
      intro hi
      rw [List.getElem?_eq_getElem hi]
      generalize w[i] = a
      fin_cases a <;> simp
    simp only [A,Q,O,Z,mem_inter,mem_union,mem_filter,mem_range]
    grind
  have hp : pick w (A∪Q) = pick w S := by
    rw [hj]
    unfold pick
    congr 1
    apply List.filter_congr
    intro i hi
    simp [List.mem_range.mp hi]
  have hw : pick w (A∪Q) = pick w ((Finset.range w.length) \ (A∪Q)) := by
    rw [hp,hS,hj]
    congr 1
    ext i
    simp
  rw [partition w A Q ha hq] at hw
  obtain ⟨H,hn,hs⟩ := weights_exist
  obtain ⟨hr,hr'⟩ := scan H hn hs w A Q ha hq
  obtain ⟨hb,hb'⟩ := scan H hn hs w (O \ A) (Z \ Q) sdiff_subset sdiff_subset
  rw [hw] at hr hr'
  let R := fun i : ℕ => (A.filter (· < i)).card
  let B := fun i : ℕ => ((O \ A).filter (· < i)).card
  have he (p : ℕ → ℤ) : ∑ i ∈ Q, p (R i) = ∑ i ∈ Z \ Q, p (B i) :=
    (hr' p).symm.trans (hb' p)
  exact ⟨A,ha,hr.symm.trans hb,price_sum Z Q R B hq he,color_pairs Z Q R B hq he⟩

theorem converse (h : OMA.S_shuffle_square_two_cuts.Conjecture) : H1 ∧ H2 := by
  constructor
  · intro w he
    obtain ⟨a,b,c,hw,σ,g⟩ := h w he
    obtain ⟨A,ha,hc,hp,_⟩ := necessity _ g
    exact ⟨a,b,c,hw,σ,A,ha,hc,fun p _ => hp p⟩
  · intro w he feasible d _
    obtain ⟨a,b,c,hw,σ,g⟩ := h w he
    obtain ⟨A,ha,hc,hp,ht⟩ := necessity _ g
    refine ⟨a,b,c,hw,σ,A,ha,hc,hp,?_⟩
    intro G U
    exact (Nat.le_of_not_gt (ht U)).trans (Nat.le_add_right _ _)

#print axioms converse
#print axioms OMA.R_shuffle_square_two_cuts_R2.main
end Shuf.Audit
