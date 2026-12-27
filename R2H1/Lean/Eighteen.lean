import Peaks
import OddOffset
import Projection
import EighteenAssembly
import EighteenParts.Proof00_62
import EighteenParts.Proof01_1
import EighteenParts.Proof02_42
import EighteenParts.Proof03_10
import EighteenParts.Proof04_0
import EighteenParts.Proof05_27
import EighteenParts.Proof06_22
import EighteenParts.Proof07_10
import EighteenParts.Proof08_34
import EighteenParts.Proof11_0
import EighteenParts.Proof12_3
import EighteenParts.Proof13_0
import EighteenParts.Proof14_0
import EighteenParts.Proof15_3
import EighteenParts.Proof16_2
import EighteenParts.Proof17_2
import EighteenParts.Proof18_7
import EighteenParts.Proof22_30
import EighteenParts.Proof23_7
import EighteenParts.Proof24_1
import EighteenParts.Proof25_16
import EighteenParts.Proof26_24
import EighteenParts.Proof27_7
import EighteenParts.Proof28_21
import EighteenParts.Proof33_0
import EighteenParts.Proof34_0
import EighteenParts.Proof35_2
import EighteenParts.Proof36_8
import EighteenParts.Proof37_3
import EighteenParts.Proof38_5
import EighteenParts.Proof44_0
import EighteenParts.Proof45_1
import EighteenParts.Proof46_1
import EighteenParts.Proof47_1
import EighteenParts.Proof48_2
import EighteenParts.Proof55_35
import EighteenParts.Proof56_14
import EighteenParts.Proof57_0
import EighteenParts.Proof58_5
import EighteenParts.Proof66_35
import EighteenParts.Proof67_8
import EighteenParts.Proof68_19
import EighteenParts.Proof77_0
import EighteenParts.Proof78_5
import EighteenParts.Proof88_4

namespace HalfZero.Strips.Eighteen

theorem nineteen (a b c d e f g h i j k l m n o p q r s : ℕ) : Good [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s] := by
  exact combine
    branch00 branch01 branch02 branch03 branch04 branch05 branch06 branch07 branch08
    branch11 branch12 branch13 branch14 branch15 branch16 branch17 branch18
    branch22 branch23 branch24 branch25 branch26 branch27 branch28
    branch33 branch34 branch35 branch36 branch37 branch38
    branch44 branch45 branch46 branch47 branch48
    branch55 branch56 branch57 branch58
    branch66 branch67 branch68
    branch77 branch78
    branch88
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

lemma length19 (s : List ℕ) (hs : s.length = 19) : Good s := by
  rcases s with _|⟨a,s⟩
  · simp at hs
  rcases s with _|⟨b,s⟩
  · simp at hs
  rcases s with _|⟨c,s⟩
  · simp at hs
  rcases s with _|⟨d,s⟩
  · simp at hs
  rcases s with _|⟨e,s⟩
  · simp at hs
  rcases s with _|⟨f,s⟩
  · simp at hs
  rcases s with _|⟨g,s⟩
  · simp at hs
  rcases s with _|⟨h,s⟩
  · simp at hs
  rcases s with _|⟨i,s⟩
  · simp at hs
  rcases s with _|⟨j,s⟩
  · simp at hs
  rcases s with _|⟨k,s⟩
  · simp at hs
  rcases s with _|⟨l,s⟩
  · simp at hs
  rcases s with _|⟨m,s⟩
  · simp at hs
  rcases s with _|⟨n,s⟩
  · simp at hs
  rcases s with _|⟨o,s⟩
  · simp at hs
  rcases s with _|⟨p,s⟩
  · simp at hs
  rcases s with _|⟨q,s⟩
  · simp at hs
  rcases s with _|⟨r,s⟩
  · simp at hs
  rcases s with _|⟨s,s⟩
  · simp at hs
  simp at hs
  subst s
  exact nineteen _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

end HalfZero.Strips.Eighteen

namespace HalfZero

/-- All words with even one-count at most eighteen pass the unit
price test after at most two cuts. There is no bound on zeros. -/
theorem h1_eighteen (w : Word) (he : Even (w.count 1)) (h : w.count 1 ≤ 18) :
    Blocks Feasible w := by
  by_cases hn : w.count 1 ≤ 16
  · exact h1_sixteen w he hn
  · obtain ⟨r,hr⟩ := he
    exact Strips.via_line (n:=18) (by omega) Strips.Eighteen.length19

open OMA.R_shuffle_square_two_cuts_R2

/-- The remaining instances after applying the verified bounds. -/
theorem restrict_twenty : H1 ↔
    ∀ g : List ℕ, Peaks.FourPeaks g → 2 ≤ g.count 0 → 20 ≤ (line g).count 1 →
      13 ≤ Arcs.runCount (line g) →
      (line g).count 0 ≤ Runs.bound ((line g).count 1) →
      (∀ d, Even ((line g).count d)) → Blocks Feasible (line g) := by
  constructor
  · intro h g _ _ _ _ _ he
    exact h _ he
  · intro h
    rw [Peaks.h1_peaks]
    intro g hp hz hn hr hb he
    by_cases h20 : 20 ≤ (line g).count 1
    · exact h g hp hz h20 hr hb he
    · have h1 := he 1
      obtain ⟨k,hk⟩ := h1
      exact h1_eighteen _ (he 1) (by omega)

end HalfZero
namespace HalfZero.Projection
open OMA.S_shuffle_square_two_cuts

/-- All positive repeat factors preserve the price conclusion. -/
theorem family_eighteen (w : Word) (h : Even (w.count 1)) (hn : w.count 1 ≤ 18)
    (x y : ℕ) (hx : 0 < x) (hy : 0 < y) : Blocks Feasible (inflate x y w) :=
  increase (h1_eighteen w h hn) hx hy

/-- With an even zero factor the conclusion is an ordinary square. -/
theorem square_family_eighteen (w : Word) (h : Even (w.count 1)) (hn : w.count 1 ≤ 18)
    (x y : ℕ) (hx : 0 < x) (hy : 0 < y) (ex : x%2 = 0) :
    Blocks IsShuffleSquare (inflate x y w) :=
  square_cuts (h1_eighteen w h hn) hx ex hy

end HalfZero.Projection

namespace HalfZero.Offset
open Pad OMA.S_shuffle_square_two_cuts

/-- The extra zero beside each one absorbs the parity defect. -/
theorem squares_eighteen (w : Word) (h : Even (w.count 1)) (hn : w.count 1 ≤ 18)
    (he : Even w.length) :
    Blocks IsShuffleSquare (trail w) ∧ Blocks IsShuffleSquare (lead w) :=
  both_squares (h1_eighteen w h hn) he

end HalfZero.Offset
