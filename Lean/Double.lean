import Opposite
namespace Shuf
open OMA.S_shuffle_square_two_cuts

variable {α : Type} [DecidableEq α]

theorem Run.even {w : List α} (g : Run [] w []) (a : α) : w.count a % 2 = 0 := by
  simpa using g.count a

theorem count_other (k : ℕ) {a b : α} (h : a ≠ b) :
    (List.replicate k a).count b = 0 := by
  apply List.count_eq_zero.mpr
  simp [Ne.symm h]

theorem join_gaps {x y : α} {m n p q i j : ℕ} {u v : List α} (hne : x ≠ y)
    (hu : Run [] (List.replicate p x ++ u ++ List.replicate q y) [])
    (hv : Run [] (List.replicate i y ++ v ++ List.replicate j x) [])
    (hm : p + j ≤ m+1) (hn : i + q ≤ n+1)
    (he : ∀ a, Even ((List.replicate m x ++ u ++ List.replicate n y ++ v).count a)) :
    RotOK (List.replicate m x ++ u ++ List.replicate n y ++ v) := by
  have em := Nat.even_iff.mp (he x)
  have en := Nat.even_iff.mp (he y)
  have ux := hu.even x
  have uy := hu.even y
  have vx := hv.even x
  have vy := hv.even y
  simp [List.count_append,count_other _ hne,count_other _ hne.symm] at em en ux uy vx vy
  obtain ⟨k,hk⟩ : ∃ k, m = j + 2*k + p := ⟨(m-j-p)/2,by omega⟩
  obtain ⟨l,hl⟩ : ∃ l, n = q + 2*l + i := ⟨(n-q-i)/2,by omega⟩
  refine ⟨List.replicate (j+2*k) x,List.replicate p x ++ u ++ List.replicate n y ++ v,?_,?_⟩
  · rw [hk,List.replicate_add]
    simp only [List.append_assoc]
  · rw [square_iff_run,hl]
    simpa only [List.replicate_add,List.append_assoc] using
      (((hu.join (doubles y l)).join hv).join (doubles x k))

/-- Any two disjoint long blocks of different letters on the circle. -/
theorem two_different {x y : Fin 2} {m n : ℕ} {u v : Bin} (hne : x ≠ y)
    (hu : NoTriple u) (hv : NoTriple v) (hm : 9 ≤ m) (hn : 9 ≤ n)
    (he : ∀ a, Even ((List.replicate m x ++ u ++ List.replicate n y ++ v).count a)) :
    RotOK (List.replicate m x ++ u ++ List.replicate n y ++ v) := by
  obtain ⟨p,hp,q,hq,ug⟩ := opposite_fin hne hu
  obtain ⟨i,hi,j,hj,vg⟩ := opposite_fin hne.symm hv
  exact join_gaps hne ug vg (by omega) (by omega) he
#print axioms two_different
end Shuf
