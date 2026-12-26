import Buffered
namespace Shuf.Gaps

variable {q s a b c d e u l : ℕ}

theorem left_choice
    (hp : (s+q+l+b+u+d+e)%2 = 0)
    (hbe : 0 < b+e) (hl : l ≤ s+q) (hu : u ≤ d+e)
    (h₁ : b+u+l ≤ e+s+q+d) (h₂ : e+l ≤ b+u+s+q+d)
    (ha : q ≤ s+l+b) (hb : q+e ≤ s+l+b+u+d) :
    ∃ D ≤ d, d ≤ b+u+2*D ∧ b+u+2*D ≤ d+e+b ∧
      b+u+2*D+l ≤ d+e+s+q ∧ d+e+l ≤ b+u+2*D+s+q ∧
      q+d+e ≤ s+l+(b+u+2*D) := by
  refine ⟨min d (min ((d+e-u)/2) ((d+e+s+q-(b+u+l))/2)),?_⟩
  omega

theorem right_choice
    (hp : (s+q+l+b+u+d+e)%2 = 0)
    (hbe : 0 < b+e) (hl : l ≤ s) (hu : u ≤ d+e)
    (h₂ : e+l ≤ b+u+s+q+d)
    (ha : q+l ≤ s+e) (hb : q+l+b+u ≤ s+e+d) :
    ∃ D ≤ d, d ≤ b+u+2*D ∧ b+u+2*D ≤ d+e+b ∧
      b+u+2*D+l ≤ d+e+s+q ∧ d+e+l ≤ b+u+2*D+s+q ∧
      q+l+(b+u+2*D) ≤ s+d+e := by
  refine ⟨min d (min ((d+e-u)/2) ((s+d+e-(q+l+b+u))/2)),?_⟩
  omega

theorem inside_choice {D : ℕ}
    (hd : D ≤ d) (h₁ : d ≤ b+(c-a)+2*D) (h₂ : b+(c-a)+2*D ≤ d+e+b) :
    Inside (a-c+(b+(c-a)+2*D-(d+e))) (d+e-(b+(c-a)+2*D)) (six 0 a b c d e) := by
  exact fold (min c a) (b-(b+(c-a)+2*D-(d+e))) (c-a) D (d+e-(b+(c-a)+2*D))
    (a-c) (b+(c-a)+2*D-(d+e)) (d-D) (e-(d+e-(b+(c-a)+2*D)))
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

def DC (q s a b c d e : ℕ) : Prop :=
  c+(a-d)+(d-a)+(b-e)+(e-b) ≤ s+q ∧ q+d+e ≤ s+c+a+b

def FC (q s a b c d e : ℕ) : Prop :=
  0 < b+e ∧ a-c ≤ s+q ∧ c-a ≤ d+e ∧
  b+(c-a)+(a-c) ≤ e+s+q+d ∧ e+(a-c) ≤ b+(c-a)+s+q+d ∧
  q ≤ s+(a-c)+b ∧ q+e ≤ s+(a-c)+b+(c-a)+d

def GC (q s a b c d e : ℕ) : Prop :=
  0 < d+a ∧ e-c ≤ s ∧ c-e ≤ b+a ∧
  a+(e-c) ≤ d+(c-e)+s+q+b ∧ q+(e-c) ≤ s+a ∧ q+(e-c)+d+(c-e) ≤ s+a+b

theorem useD (hp : (s+q+a+b+c+d+e)%2 = 0) (h : DC q s a b c d e) :
    Buffer q (six s a b c d e) := by
  unfold DC at h
  have g : Inside (a-d+(b-e+c)) (d-a+(e-b)) (six 0 a b c d e) :=
    top (min a d) (min b e) (a-d) (b-e) (d-a) (e-b) (by omega) (by omega) (by omega) (by omega)
  exact g.toBuffer (s:=s) (q:=q) (by omega) (by omega) (by omega)

theorem useF (hp : (s+q+a+b+c+d+e)%2 = 0) (h : FC q s a b c d e) :
    Buffer q (six s a b c d e) := by
  obtain ⟨hbe,hl,hu,h₁,h₂,ha,hb⟩ := h
  obtain ⟨D,hd,h₃,h₄,lo₁,lo₂,hi⟩ := left_choice (by omega) hbe hl hu h₁ h₂ ha hb
  have g := inside_choice hd h₃ h₄
  exact g.toBuffer (s:=s) (q:=q) (by omega) (by omega) (by omega)

theorem useG (hp : (s+q+a+b+c+d+e)%2 = 0) (h : GC q s a b c d e) :
    Buffer q (six s a b c d e) := by
  obtain ⟨hbe,hl,hu,h₂,ha,hb⟩ := h
  obtain ⟨D,hd,h₃,h₄,lo₁,lo₂,hi⟩ := right_choice (by omega) hbe hl hu h₂ ha hb
  have g := (inside_choice hd h₃ h₄).mirror
  exact g.toBuffer (s:=s) (q:=q) (by omega) (by omega) (by omega)

end Shuf.Gaps
