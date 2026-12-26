import Bridge

namespace Shuf
open OMA.S_shuffle_square_two_cuts

variable {α : Type} [DecidableEq α]

def RotOK (w : List α) : Prop :=
  ∃ x y : List α, w = x ++ y ∧ IsShuffleSquare (y ++ x)

theorem RotOK.turn {a b : List α} (g : RotOK (a++b)) : RotOK (b++a) := by
  obtain ⟨x,y,h,r⟩ := g
  rcases List.append_eq_append_iff.mp h with ⟨t,xt,bt⟩ | ⟨t,ha,yt⟩
  · subst x b
    exact ⟨t,y++a, by simp, by simpa using r⟩
  · subst a y
    exact ⟨b++x,t, by simp, by simpa using r⟩

theorem pad_fin {d : Fin 2} {k : ℕ} {w : Bin} (hk : 2 ≤ k)
    (ht : NoTriple w) (he : ∀ a, Even ((List.replicate k d ++ w).count a)) :
    IsShuffleSquare (w ++ List.replicate k d) ∨
    IsShuffleSquare (d::w ++ List.replicate (k-1) d) := by
  obtain ⟨v,rfl⟩ := relabel d w
  have hp (b : Bool) : ((List.replicate k false ++ v).count b) % 2 = 0 := by
    rw [← count_lab d b,List.map_append,List.map_replicate]
    exact Nat.even_iff.mp (he (lab d b))
  have h₀ := hp false
  have h₁ := hp true
  have hz : (List.replicate k false).count true = 0 := List.count_eq_zero.mpr (by simp)
  simp [hz] at h₀ h₁
  rw [square_iff_run,square_iff_run]
  rcases padded ht.of_map h₁ h₀ hk with g|g
  · left
    simpa [lab] using g.map (lab d)
  · right
    simpa [lab] using g.map (lab d)

/-- One long run on the circle. All other runs have length at most two. -/
theorem one_long {a b : Bin} (d : Fin 2) (k : ℕ) (ht : NoTriple (b++a))
    (he : ∀ c, Even ((a ++ List.replicate k d ++ b).count c)) :
    RotOK (a ++ List.replicate k d ++ b) := by
  rw [List.append_assoc]
  apply RotOK.turn
  rw [List.append_assoc]
  have hev (c : Fin 2) : Even ((List.replicate k d ++ (b++a)).count c) := by
    simpa [List.count_append, add_assoc,add_comm,add_left_comm] using he c
  generalize b++a = w at ht hev ⊢
  cases k with
  | zero =>
    simp only [List.replicate_zero,List.nil_append] at hev ⊢
    obtain ⟨x,y,p,_,g⟩ := doubly_binary hev ht
    exact ⟨x,y,p,g⟩
  | succ k =>
    cases k with
    | zero =>
      simp only [List.replicate_succ,List.replicate_zero,List.singleton_append] at hev ⊢
      obtain ⟨x,y,p,_,g⟩ := short_rotation hev ht
      exact ⟨x,y,p,g⟩
    | succ k =>
      rcases pad_fin (by omega) ht hev with g|g
      · exact ⟨_,_,rfl,g⟩
      · refine ⟨List.replicate (k+1) d,d::w,?_,g⟩
        rw [List.replicate_add (k+1) 1, List.append_assoc]
        rfl
#print axioms one_long
end Shuf
