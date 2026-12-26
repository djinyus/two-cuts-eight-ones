import Cases

/-! No even binary word with six or fewer ones can be a shuffle anti-square. -/
namespace Shuf.Gaps
open OMA.S_shuffle_square_two_cuts
variable {w : Bin} {n : ℕ}

theorem peel (h : w.count 1 = n+1) : ∃ a v, w = z a (1::v) ∧ v.count 1 = n := by
  induction w with
  | nil => simp at h
  | cons d w ih =>
    fin_cases d
    · obtain ⟨a,v,hw,hv⟩ := ih (by simpa [List.count_cons] using h)
      exact ⟨a+1,v,by rw [hw]; simp [z,List.replicate_succ],hv⟩
    · exact ⟨0,w,rfl,by simpa [List.count_cons] using h⟩

theorem zeros (h : w.count 1 = 0) : w = List.replicate (w.count 0) 0 := by
  induction w with
  | nil => rfl
  | cons d w ih =>
    fin_cases d
    · have he := ih (by simpa [List.count_cons] using h)
      simpa [List.count_cons,List.replicate_succ] using congrArg (List.cons (0:Fin 2)) he
    · simp at h

theorem turn_tail {s t : ℕ} (h : RotOK (z (t+s) w)) :
    RotOK (z s w ++ List.replicate t 0) := by
  rw [← z_z] at h
  exact RotOK.turn (a:=List.replicate t 0) (b:=z s w) h

theorem exactly2 (h0 : w.count 1 = 2) (hp : w.count 0 % 2 = 0) : RotOK w := by
  obtain ⟨s,v1,e1,h1⟩ := peel h0
  obtain ⟨a,v2,e2,h2⟩ := peel h1
  rw [e1,e2,zeros h2] at hp ⊢
  simp [z] at hp
  have g : RotOK (two (v2.count 0+s) a) := all_two (by omega)
  unfold two at g
  simpa [z] using (turn_tail g)

theorem exactly4 (h0 : w.count 1 = 4) (hp : w.count 0 % 2 = 0) : RotOK w := by
  obtain ⟨s,v1,e1,h1⟩ := peel h0
  obtain ⟨a,v2,e2,h2⟩ := peel h1
  obtain ⟨b,v3,e3,h3⟩ := peel h2
  obtain ⟨c,v4,e4,h4⟩ := peel h3
  rw [e1,e2,e3,e4,zeros h4] at hp ⊢
  simp [z] at hp
  have g : RotOK (four (v4.count 0+s) a b c) := all_four (by omega)
  unfold four at g
  simpa [z] using (turn_tail g)

theorem exactly6 (h0 : w.count 1 = 6) (hp : w.count 0 % 2 = 0) : RotOK w := by
  obtain ⟨s,v1,e1,h1⟩ := peel h0
  obtain ⟨a,v2,e2,h2⟩ := peel h1
  obtain ⟨b,v3,e3,h3⟩ := peel h2
  obtain ⟨c,v4,e4,h4⟩ := peel h3
  obtain ⟨d,v5,e5,h5⟩ := peel h4
  obtain ⟨e,v6,e6,h6⟩ := peel h5
  rw [e1,e2,e3,e4,e5,e6,zeros h6] at hp ⊢
  simp [z] at hp
  have g : RotOK (six (v6.count 0+s) a b c d e) := all_six (by omega)
  unfold six at g
  simpa [z] using (turn_tail g)

theorem at_most_six (he : ∀ a, Even (w.count a)) (h : w.count 1 ≤ 6) : RotOK w := by
  have hp := Nat.even_iff.mp (he 0)
  have he₁ := Nat.even_iff.mp (he 1)
  have hc : w.count 1 = 0 ∨ w.count 1 = 2 ∨ w.count 1 = 4 ∨ w.count 1 = 6 := by omega
  rcases hc with h0|h2|h4|h6
  · have g := doubles (0:Fin 2) (w.count 0/2)
    rw [show 2*(w.count 0/2) = w.count 0 by omega,← zeros h0] at g
    exact ⟨[],w,rfl,by simpa [square_iff_run] using g⟩
  · exact exactly2 h2 hp
  · exact exactly4 h4 hp
  · exact exactly6 h6 hp

theorem anti_lb (he : ∀ a, Even (w.count a)) (h : ¬ RotOK w) : 8 ≤ w.count 1 := by
  have hh : ¬ w.count 1 ≤ 6 := fun h₆ => h (at_most_six he h₆)
  have := Nat.even_iff.mp (he 1)
  omega

#print axioms at_most_six
#print axioms anti_lb
end Shuf.Gaps
