import PotBound

namespace Shuf.Potential
open OMA.S_shuffle_square_two_cuts
open Gaps
variable {k a : ℕ} {u v s t : List ℕ} {x y w : Bin}

def Protected : List ℕ → List ℕ → Prop
  | _, [] => True
  | s, g::u => Barrier g (u++s) ∧ Protected (s++[g]) u

lemma distortion_app (k : ℕ) (hl : u.length = v.length) (s t : List ℕ) :
    distortion k (u++s) (v++t) = distortion k u v + distortion k s t := by
  induction u generalizing v with
  | nil =>
    have hv := List.length_eq_zero_iff.mp hl.symm
    subst v
    simp [distortion]
  | cons g u ih =>
    cases v with
    | nil => simp at hl
    | cons h v =>
      simp only [List.cons_append,distortion,add_assoc]
      rw [ih (v:=v) (by simpa using hl)]

lemma split_block (h : z a (1::w) = x++y) :
    (∃ i j : ℕ, a = i+j ∧ x = List.replicate j 0 ∧ y = z i (1::w)) ∨
    (∃ l, x = z a (1::l) ∧ w = l++y) := by
  unfold z at h
  rcases List.append_eq_append_iff.mp h with ⟨l,hx,hl⟩|⟨l,hx,hl⟩
  · cases l with
    | nil => exact Or.inl ⟨0,a,by omega,by simpa using hx,by simpa [z] using hl.symm⟩
    | cons c l =>
      simp only [List.cons_append,List.cons.injEq] at hl
      obtain ⟨rfl,hl⟩ := hl
      exact Or.inr ⟨l,hx,hl⟩
  · have hn := congrArg List.length hx
    simp only [List.length_replicate,List.length_append] at hn
    have hc : ∀ b ∈ x++l, b = 0 := by
      rw [←hx]
      simp
    have e₁ : x = List.replicate x.length 0 :=
      List.eq_replicate_of_mem (fun b hb => hc b (List.mem_append_left _ hb))
    have e₂ : l = List.replicate l.length 0 :=
      List.eq_replicate_of_mem (fun b hb => hc b (List.mem_append_right _ hb))
    exact Or.inl ⟨l.length,x.length,by omega,e₁,by rw [hl]; exact congrArg (· ++ 1::w) e₂⟩

theorem protect (h : Protected s u) (hs : s.length = t.length)
    (hu : u.length = v.length) (hd : distortion k u v + distortion k s t < k)
    (hw : spell v = x ++ y) (hy : y ≠ []) : ¬ IsShuffleSquare (y ++ spell t ++ x) := by
  induction u generalizing v s t x with
  | nil =>
    have hv := List.length_eq_zero_iff.mp hu.symm
    subst v
    simp [spell,hy] at hw
  | cons g u ih =>
    cases v with
    | nil => simp at hu
    | cons a v =>
      simp only [Protected] at h
      simp only [List.length_cons,Nat.succ.injEq] at hu
      simp only [distortion] at hd
      rw [spell] at hw
      rcases split_block hw with ⟨i,j,rfl,rfl,rfl⟩|⟨l,rfl,hv⟩
      · have d : distortion k (g::(u++s)) ((i+j)::(v++t)) < k := by
          rw [distortion,distortion_app k hu]
          omega
        have hn := robust h.1 (by simp [hu,hs]) d
        simpa [spell,spell_app,z] using hn
      · have d : distortion k u v + distortion k (s++[g]) (t++[a]) < k := by
          rw [distortion_app k hs]
          simp only [distortion]
          omega
        have hn := ih h.2 (by simp [hs]) hu d hv
        simpa [spell_app,spell,z,List.append_assoc] using hn

theorem reject (h : Protected [] u) (hu : u.length = v.length)
    (hv : v ≠ []) (hd : distortion k u v < k) : ¬ RotOK (spell v) := by
  have hn : spell v ≠ [] := by
    cases v with
    | nil => contradiction
    | cons a v => simp [spell,z]
  have no (x y : Bin) (hw : spell v = x ++ y) (hy : y ≠ []) :
      ¬ IsShuffleSquare (y ++ x) := by
    have g := protect (t:=[]) h rfl hu (k:=k) (by simpa [distortion] using hd) hw hy
    simpa [spell] using g
  rintro ⟨x,y,hw,hg⟩
  by_cases hy : y = []
  · subst y
    simp at hw hg
    apply no [] (spell v) (by simp) hn
    simpa [hw] using hg
  exact no x y hw hy hg

#print axioms reject
end Shuf.Potential
