import MatchedRuns.Done

namespace HalfZero.Arcs
open OMA.S_shuffle_square_two_cuts

lemma slots_twelve (ks : List ℕ) (hk : ks.length = 11 + 1)
    (he : ∀ t, Even ((bands 0 ks).count t)) : Blocks IsShuffleSquare (bands 0 ks) := by
  rcases ks with _ | ⟨a,ks⟩
  · simp at hk
  rcases ks with _ | ⟨g,ks⟩
  · simp at hk
  rcases ks with _ | ⟨b,ks⟩
  · simp at hk
  rcases ks with _ | ⟨h,ks⟩
  · simp at hk
  rcases ks with _ | ⟨c,ks⟩
  · simp at hk
  rcases ks with _ | ⟨i,ks⟩
  · simp at hk
  rcases ks with _ | ⟨d,ks⟩
  · simp at hk
  rcases ks with _ | ⟨j,ks⟩
  · simp at hk
  rcases ks with _ | ⟨e,ks⟩
  · simp at hk
  rcases ks with _ | ⟨k,ks⟩
  · simp at hk
  rcases ks with _ | ⟨f,ks⟩
  · simp at hk
  rcases ks with _ | ⟨l,ks⟩
  · simp at hk
  simp at hk
  subst ks
  have hz : Even (a+b+c+d+e+f) := by
    simpa [bands,complement,run,List.count_replicate,Nat.add_assoc] using he 0
  have ho : Even (g+h+i+j+k+l) := by
    simpa [bands,complement,run,List.count_replicate,Nat.add_assoc] using he 1
  simpa [bands,complement,Twelve] using paired_six a b c d e f g h i j k l hz ho

/-- Two cuts produce an ordinary shuffle square for every even word
with at most twelve constant runs. The run lengths are arbitrary. -/
theorem twelve_runs (w : Word) (he : ∀ t, Even (w.count t)) (hr : runCount w ≤ 12) :
    Blocks IsShuffleSquare w :=
  small_runs (n:=11) slots_twelve w he hr

theorem h1_twelve_runs (w : Word) (he : ∀ t, Even (w.count t)) (hr : runCount w ≤ 12) :
    Blocks Feasible w :=
  price_of_ordinary (twelve_runs w he hr)

end HalfZero.Arcs
