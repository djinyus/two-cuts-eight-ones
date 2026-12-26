import Eight

namespace Shuf.Gaps
open OMA.S_shuffle_square_two_cuts

variable {a b c d e f g h i j k l q r : ℕ} {u : Bin}

theorem Inside.incoming (h : Inside l 0 u)
    (hp : (a+q+l)%2 = 0) (hl : l ≤ a+q) (hq : q ≤ a+l) :
    Run (List.replicate q 0) (z a u) [] := by
  obtain ⟨x,g⟩ := h
  simp only [List.replicate_zero,List.append_nil] at g
  let i := (a+l-q)/2
  let j := (a+q-l)/2
  have ha : i+j = a := by unfold i j; omega
  have he : j+l = q+i := by unfold i j; omega
  have r := addzeros i j g
  rw [ha,z_z,he,← z_z] at r
  exact finish (x:=z i x) r

theorem Inside.outgoing (h : Inside l r u)
    (hp : (a+l)%2 = 0) (hl : l ≤ a) :
    Run [] (z a u) (List.replicate r 0) := by
  obtain ⟨x,g⟩ := h
  let j := (a-l)/2
  have ha : j+l+j = a := by unfold j; omega
  have h' := addzeros (j+l) j g
  rw [ha,z_z] at h'
  have r' : Weave ((z (j+l) x).reverse) (List.replicate r 0 ++ (z (j+l) x).reverse)
      (z a u).reverse := by simpa [z] using h'.reverse.flip
  simpa using (finish r').back

theorem inside4 (i u : ℕ) (hb : i ≤ b) (hd : i ≤ d) (hc : u ≤ c) :
    Inside (b-i+u) (c-u+(d-i)) (four 0 b c d) := by
  have g := red (addzeros i (b-i) (red (addzeros (c-u) u (blue
    (addzeros (d-i) i (blue .nil))))))
  simp only [z_z,Nat.add_sub_of_le hb,Nat.sub_add_cancel hc,Nat.sub_add_cancel hd] at g
  exact ⟨1::z i [1],by simpa [four,z] using g⟩

/-- Either end of a word may face the other, rotated, piece. -/
def Link (w : Bin) (q : ℕ) : Prop :=
  Run [] w (List.replicate q 0) ∨ Run (List.replicate q 0) w []

theorem Link.parity {w : Bin} (g : Link w q) : (q+w.count 0)%2 = 0 := by
  rcases g with g|g
  · have := g.count 0
    simp at this
    omega
  · simpa using g.count 0

/-- The exception is an odd initial zero run followed by three
consecutive marks and then a nonempty gap. -/
theorem four_link (h : ¬ (a%2=1 ∧ b=0 ∧ c=0 ∧ 0<d)) :
    ∃ q, Link (four a b c d) q ∧ (q ≤ c+b ∨ q ≤ c+d ∨ q ≤ 1) := by
  by_cases h₁ : a < b-d
  · refine ⟨b-d+c-a,Or.inr ?_,by omega⟩
    have g := inside4 (b:=b) (c:=c) (d:=d) d c (by omega) le_rfl le_rfl
    simp only [Nat.sub_self,Nat.add_zero] at g
    exact g.incoming (a:=a) (by omega) (by omega) (by omega)
  let t := min b d
  have ht : t ≤ b ∧ t ≤ d ∧ b-t ≤ a := by unfold t; omega
  by_cases h₂ : (a+(b-t))%2=0
  · have g := inside4 (b:=b) (c:=c) (d:=d) t 0 ht.1 ht.2.1 (by omega)
    exact ⟨_,Or.inl (g.outgoing (a:=a) (by omega) (by omega)),by omega⟩
  by_cases hc : 0 < c
  · have g := inside4 (b:=b) (c:=c) (d:=d) t 1 ht.1 ht.2.1 hc
    exact ⟨_,Or.inl (g.outgoing (a:=a) (by omega) (by omega)),by omega⟩
  by_cases hd : d = 0
  · have g := inside4 (b:=b) (c:=c) (d:=d) 0 0 (by omega) (by omega) (by omega)
    rw [show c-0+(d-0)=0 by omega] at g
    unfold t at *
    exact ⟨1,Or.inr (g.incoming (a:=a) (by omega) (by omega) (by omega)),by omega⟩
  have hpos : 0 < t := by unfold t at *; omega
  have g := inside4 (b:=b) (c:=c) (d:=d) (t-1) 0 (by omega) (by omega) (by omega)
  exact ⟨_,Or.inl (g.outgoing (a:=a) (by omega) (by omega)),by omega⟩

#print axioms four_link
end Shuf.Gaps
