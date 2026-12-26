import Machine
import CapSpec

namespace Shuf.Row

variable {xs ys : List Word} {r t : Row} {w v : Word} {a : Bool} {rs : List Row}

def Certifies (xs : List Word) (r : Row) (w : Word) : Prop :=
  (∃ x : Word, w = x ++ r.suf) ∧ ∀ q ∈ r.bag, ∃ p ∈ xs, Run p w q

theorem Certifies.next (h : Certifies xs r w) (g : stepOK r a t = true) :
    Certifies xs t (w ++ [a]) := by
  simp only [stepOK,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,List.all_eq_true,
    List.any_eq_true] at g
  obtain ⟨⟨⟨s,_⟩,_⟩,b⟩ := g
  obtain ⟨⟨x,hx⟩,b₀⟩ := h
  constructor
  · rcases s with s | s
    · exact ⟨w, by rw [s]⟩
    · exact ⟨x, by simp [hx,s]⟩
  · intro q hq
    obtain ⟨z,hz,hstep⟩ := b q hq
    obtain ⟨p,hp,hz'⟩ := b₀ z hz
    refine ⟨p,hp,hz'.join ?_⟩
    rcases hstep with rfl | rfl
    · exact .step (.push _ _) (.nil _)
    · exact .step (.pop _ _) (.nil _)

theorem cert_step {i : ℕ} (h : Certifies xs r w) (g : legal rs r a i = true)
    (nt : NoTriple (w ++ a :: v)) : ∃ t ∈ rs, Certifies xs t (w ++ [a]) := by
  simp only [legal,Bool.or_eq_true,beq_iff_eq] at g
  rcases g with g | g
  · obtain ⟨x,hx⟩ := h.1
    exact (nt x v a (by simp [hx,g])).elim
  · cases e : rs[i]? with
    | none => simp [e] at g
    | some t =>
      exact ⟨t,List.mem_of_getElem? e,h.next (by simpa [e] using g)⟩

theorem bound (h : boundary xs ys rs = true) (nt : NoTriple w) :
    ∃ p ∈ xs, ∃ q ∈ ys, Run p w q := by
  simp only [boundary,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,
    decide_eq_true_eq] at h
  have go : ∀ (u v : Word), ∀ r ∈ rs, Certifies xs r u → w = u ++ v →
      ∃ p ∈ xs, ∃ q ∈ ys, Run p w q := by
    intro u v
    induction v generalizing u with
    | nil =>
      intro r hr hr' hw
      rw [List.append_nil] at hw
      subst u
      obtain ⟨q,hq,ey⟩ := (h.2 r hr).1.1
      obtain ⟨p,hp,g⟩ := hr'.2 _ hq
      exact ⟨p,hp,q,ey,g⟩
    | cons a v ih =>
      intro r hr hr' hw
      obtain ⟨⟨_,hl⟩,hq⟩ := h.2 r hr
      have g : legal rs r a (if a then r.right else r.left) = true := by
        cases a
        · exact hl
        · exact hq
      obtain ⟨t,ht,ht'⟩ := cert_step hr' g (hw ▸ nt : NoTriple (u ++ a::v))
      exact ih (u ++ [a]) t ht ht' (by simp [hw])
  cases rs with
  | nil => simp at h
  | cons r rs =>
    have h₀ : beginWith xs r = true := by simpa using h.1
    simp [beginWith] at h₀
    apply go [] w r (by simp) _ (by simp)
    exact ⟨⟨[],by simp [h₀.1]⟩,fun q hq => ⟨q,h₀.2 q hq,.nil _⟩⟩

theorem mono_bound {h k : ℕ} {a b : Bool}
    (g : boundary (mono a h) (mono b k) rs = true) (nt : NoTriple w) :
    ∃ i ≤ h, ∃ j ≤ k, Run (List.replicate i a) w (List.replicate j b) := by
  obtain ⟨p,hp,q,hq,z⟩ := bound g nt
  simp [mono] at hp hq
  obtain ⟨i,hi,rfl⟩ := hp
  obtain ⟨j,hj,rfl⟩ := hq
  exact ⟨i,by omega,j,by omega,z⟩

end Shuf.Row
