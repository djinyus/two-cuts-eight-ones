import Sparse

/-! A positive fraction of the family with eight ones requires two cuts.
Restrict to N zeros (N even and large). A word is uniquely specified by
nine zero lengths with sum N, so there are at most (N+1)^8 such words.
We exhibit r^8 of them whenever N ≥ 312 r + 650. They even have all
successive ones at circular distance at least r+1. -/
namespace Shuf.Potential
open OMA.S_shuffle_square_two_cuts
open Gaps
variable {N r k : ℕ}

def Wide (w : Bin) (r : ℕ) :=
  ∃ (a t : ℕ) (u : List ℕ), w = spell (a::u) ++ List.replicate t 0 ∧
    r ≤ a+t ∧ ∀ g ∈ u, r ≤ g

def build (N : ℕ) (v : Fin 8 → Fin r) : Bin :=
  let k := N/26
  let a := 9*k+N%26+v 1+v 3+v 4+v 5 - (3*r+v 2+v 6+v 7+v 0)
  spell [a,5*k-v 1,r+v 2,9*k-v 3,2*k-v 4,k-v 5,r+v 6,r+v 7] ++
    List.replicate (v 0) 0

lemma build_injective (hN : 312*r+650 ≤ N) : Function.Injective (build (r:=r) N) := by
  intro u v e
  have eq (a : ℕ) (l : List ℕ) : spell (a::l) = block a (spell l) := rfl
  have hk : r ≤ N/26 := by omega
  simp only [build,eq,block_app,block_inj] at e
  obtain ⟨_,h1,h2,h3,h4,h5,h6,h7,h0⟩ := e
  have hz := congrArg List.length h0
  simp only [List.length_replicate,List.length_append] at hz
  funext i
  apply Fin.ext
  fin_cases i
  · change (u 0).val = (v 0).val
    omega
  · change (u 1).val = (v 1).val
    omega
  · change (u 2).val = (v 2).val
    omega
  · change (u 3).val = (v 3).val
    omega
  · change (u 4).val = (v 4).val
    omega
  · change (u 5).val = (v 5).val
    omega
  · change (u 6).val = (v 6).val
    omega
  · change (u 7).val = (v 7).val
    omega

lemma near_minus (k a v : ℕ) (h : v ≤ a*k) : Near k a (a*k-v) = v := by
  unfold Near
  rw [Nat.mul_comm k a]
  omega

set_option maxHeartbeats 1400000 in
lemma many_arithmetic (hN : 312*r+650 ≤ N) (v : Fin 8 → Fin r) :
    let k := N/26
    let a := 9*k+N%26+v 1+v 3+v 4+v 5 - (3*r+v 2+v 6+v 7+v 0)
    let u : List ℕ := [5*k-v 1,r+v 2,9*k-v 3,2*k-v 4,k-v 5,r+v 6,r+v 7]
    a + u.sum + v 0 = N ∧ r ≤ a+v 0 ∧
    (∀ g ∈ u, r ≤ g) ∧ distortion k center ((a+v 0)::u) < k := by
  dsimp only
  have hk : 12*r+25 ≤ N/26 := by omega
  have he : N = 26*(N/26)+N%26 := by omega
  have h0 := (v 0).isLt
  have h1 := (v 1).isLt
  have h2 := (v 2).isLt
  have h3 := (v 3).isLt
  have h4 := (v 4).isLt
  have h5 := (v 5).isLt
  have h6 := (v 6).isLt
  have h7 := (v 7).isLt
  refine ⟨?_,by omega,?_,?_⟩
  · simp only [List.sum_cons,List.sum_nil]
    omega
  · intro g hg
    simp at hg
    omega
  · simp only [center,distortion]
    rw [near_minus _ 5 _ (by omega),near_minus _ 9 _ (by omega),near_minus _ 2 _ (by omega)]
    simp only [Near,Nat.mul_zero,mul_one]
    omega

theorem built (hN : 312*r+650 ≤ N) (he : Even N) (v : Fin 8 → Fin r) :
    let w := build N v
    w.length = N+8 ∧ w.count 1 = 8 ∧ Wide w r ∧ Anti w ∧ Cut2 w := by
  obtain ⟨e,ha,hu,hd⟩ := many_arithmetic hN v
  let k := N/26
  let a := 9*k+N%26+v 1+v 3+v 4+v 5 - (3*r+v 2+v 6+v 7+v 0)
  let u : List ℕ := [5*k-v 1,r+v 2,9*k-v 3,2*k-v 4,k-v 5,r+v 6,r+v 7]
  have hw : build N v = spell (a::u) ++ List.replicate (v 0) 0 := rfl
  have hl : (a::u).length = 8 := rfl
  have es : (a::u).sum + v 0 = N := e
  obtain ⟨hm,hz,hlen⟩ := counts (a::u)
  have hc : (build N v).count 1 = 8 := by simp [hw,hm,hl]
  have hp : ∀ b, Even ((build N v).count b) := by
    intro b
    fin_cases b
    · change Even ((build N v).count 0)
      rw [hw,List.count_append,hz,List.count_replicate_self,es]
      exact he
    · change Even ((build N v).count 1)
      rw [hc]
      decide
  refine ⟨?_,hc,⟨a,v 0,u,hw,ha,hu⟩,⟨hp,?_⟩,at_most_eight hp hc.le⟩
  · rw [hw,List.length_append,hlen,List.length_replicate]
    omega
  · rw [hw]
    exact rotate_back (k:=k) hd rfl

theorem abundant (hN : 312*r+650 ≤ N) (he : Even N) :
    ∃ s : Finset Bin, s.card = r^8 ∧
    ∀ w ∈ s, w.length = N+8 ∧ w.count 1 = 8 ∧ Wide w r ∧ Anti w ∧ Cut2 w := by
  refine ⟨Finset.univ.image (build (r:=r) N),?_,?_⟩
  · rw [Finset.card_image_of_injective _ (build_injective hN)]
    simp
  · intro w hw
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hw
    exact built hN he v

#print axioms abundant
end Shuf.Potential
