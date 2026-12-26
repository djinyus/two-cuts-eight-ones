import PotCert
import PotCircle

/-! A robust cone around the zero gaps of Jandhyala's U₀.
The center is credited to V. Jandhyala, https://hexagonmath.org/pdf/2612.02602v1.
The price criterion and the open neighborhood are new arguments here. -/
namespace Shuf.Potential
open OMA.S_shuffle_square_two_cuts
open Gaps
variable {k a b t : ℕ} {u : List ℕ} {x y : Bin}

def center := [9,5,0,9,2,1,0,0]

theorem center_protected : Protected [] center :=
  ⟨barrier0,barrier1,barrier2,barrier3,barrier4,barrier5,barrier6,barrier7,trivial⟩

/-- Adversarial additions and deletions of fewer than k zeros anywhere
in the k-fold dilation of the gaps leave *no* square rotation. -/
theorem neighborhood (hl : u.length = 8) (hd : distortion k center u < k) :
    ¬ RotOK (spell u) :=
  reject center_protected (by rw [hl]; rfl) (by intro h; simp [h] at hl) hd

lemma counts (u : List ℕ) :
    (spell u).count 1 = u.length ∧ (spell u).count 0 = u.sum ∧
    (spell u).length = u.sum + u.length := by
  induction u with
  | nil => simp [spell]
  | cons g u ih => simp [spell,z,ih,add_assoc,add_comm,add_left_comm]

theorem sharp_cone (hl : u.length = 8) (he : Even u.sum) (hd : distortion k center u < k) :
    Anti (spell u) ∧ Cut2 (spell u) := by
  have hp : ∀ a, Even ((spell u).count a) := by
    intro a
    fin_cases a
    · simpa [(counts u).2.1] using he
    · change Even ((spell u).count 1)
      rw [(counts u).1,hl]
      decide
  exact ⟨⟨hp,neighborhood hl hd⟩,at_most_eight hp (by rw [(counts u).1,hl])⟩

def block (a : ℕ) (u : Bin) : Bin := z a (1::u)

theorem block_inj : block a x = block b y ↔ a=b ∧ x=y := by
  constructor
  · intro h
    induction a generalizing b with
    | zero =>
      cases b with
      | zero => exact ⟨rfl,List.cons.inj h |>.2⟩
      | succ b => simp [block,z,List.replicate_succ] at h
    | succ a ih =>
      cases b with
      | zero => simp [block,z,List.replicate_succ] at h
      | succ b =>
        have g : block a x = block b y := by simpa [block,z,List.replicate_succ] using h
        obtain ⟨rfl,rfl⟩ := ih g
        exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    rfl

theorem block_app (a : ℕ) (x y : Bin) : block a x ++ y = block a (x++y) := by
  simp [block,z]

lemma rotate_back (hd : distortion k center ((a+t)::u) < k) (hl : u.length=7) :
    ¬ RotOK (spell (a::u) ++ List.replicate t 0) := by
  intro h
  apply neighborhood (u:=(a+t)::u) (by simp [hl]) hd
  simpa only [spell,z,Nat.add_comm a t,List.replicate_add,List.append_assoc] using h.turn

#print axioms sharp_cone
end Shuf.Potential
