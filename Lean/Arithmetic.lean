import Patterns

namespace Shuf.Gaps
variable {s a b c d e : ℕ}

theorem Dom (hp : (s+a+b+c+d+e)%2 = 0)
    (h : c+(a-d)+(d-a)+(b-e)+(e-b) ≤ s) : RotOK (six s a b c d e) := by
  apply diagonal6 ((s-(c+(a-d)+(d-a)+(b-e)+(e-b)))/2)
    (min a d) (min b e) (a-d) (b-e) (d-a) (e-b) <;> omega

/-- Fill the two middle zero counts for the pattern AABBAB.
B and r split the second gap, D and v the fourth, E and w the fifth.
The unassigned part of the outside gap must be an even number. -/
theorem fill {t u : ℕ} (hbe : 0 < b+e) (hu : u ≤ d+e)
    (h₁ : b+u ≤ e+t+d) (h₂ : e ≤ b+u+t+d) (hp : (t+b+u+d+e)%2 = 0) :
    ∃ m B D E r v w : ℕ, t = 2*m+r+E ∧ b = B+r ∧ d = D+v ∧
      e = E+w ∧ B+(u+D) = v+w := by
  by_cases lo : e+d ≤ b+u
  · exact ⟨(t-(b+u-(e+d)))/2,e+d-u,0,0,b+u-(e+d),d,e,by omega⟩
  by_cases hi : b+u+d ≤ e
  · exact ⟨(t-(e-(b+u+d)))/2,b,d,e-(b+u+d),0,0,b+u+d,by omega⟩
  by_cases he : 0 < e
  · let D := (e+d-(b+u))/2
    exact ⟨t/2,b,D,t%2,0,d-D,e-t%2,by unfold D; omega⟩
  · let D := (e+d+1-(b+u))/2
    exact ⟨t/2,b-t%2,D,0,t%2,d-D,e,by unfold D; omega⟩

theorem Fold (hp : (s+a+b+c+d+e)%2 = 0) (hbe : 0 < b+e)
    (hl : a-c ≤ s) (hu : c-a ≤ d+e)
    (h₁ : b+(c-a)+(a-c) ≤ e+s+d) (h₂ : e+(a-c) ≤ b+(c-a)+s+d) :
    RotOK (six s a b c d e) := by
  obtain ⟨m,B,D,E,r,v,w,h₀,hb,hd,he,hz⟩ :=
    fill (t:=s-(a-c)) hbe hu (by omega) (by omega) (by omega)
  exact folded6 m (min a c) B (c-a) D E (a-c) r v w (by omega)
    (by omega) hb (by omega) hd he hz

theorem all_two (h : (s+a)%2 = 0) : RotOK (two s a) := by
  by_cases k : a ≤ s
  · exact diagonal2 ((s-a)/2) (by omega)
  · exact (rot2 _ _).mpr (diagonal2 ((a-s)/2) (by omega))

theorem all_four (h : (s+a+b+c)%2 = 0) : RotOK (four s a b c) := by
  have work {s a b c : ℕ} (hp : (s+a+b+c)%2 = 0)
      (g : b + (a-c) + (c-a) ≤ s) : RotOK (four s a b c) := by
    apply diagonal4 ((s-(b+(a-c)+(c-a)))/2) (min a c) (a-c) (c-a) <;> omega
  by_contra ht
  have f (p q r t : ℕ) (g : ¬ RotOK (four p q r t)) (hp : (p+q+r+t)%2 = 0) :
      p < r+(q-t)+(t-q) := by
    by_contra! h'
    exact g (work hp h')
  have d₀ := f _ _ _ _ ht h
  rw [rot4] at ht
  have d₁ := f _ _ _ _ ht (by omega)
  rw [rot4] at ht
  have d₂ := f _ _ _ _ ht (by omega)
  rw [rot4] at ht
  have d₃ := f _ _ _ _ ht (by omega)
  omega
end Shuf.Gaps
