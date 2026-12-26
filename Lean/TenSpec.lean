import FourBuffer
import TenReg

namespace Shuf.Gaps
open OMA.S_shuffle_square_two_cuts
variable {q a b c d e f g h i j k : ℕ}

def five (a d e : ℕ) : Bin := z a (1::1::1::z d (1::z e [1]))

lemma next_one (x : Bin) (r u : ℕ) :
    Run (1::(x ++ List.replicate r 0)) (z u [1]) (x ++ List.replicate (r+u) 0) := by
  let t := x ++ List.replicate (r+u) 0
  have g : Run (1::(x ++ List.replicate r 0)) (List.replicate u 0) (1::t) := by
    unfold t
    rw [List.replicate_add,←List.append_assoc]
    exact push_many (1::(x ++ List.replicate r 0)) (List.replicate u 0)
  exact g.join (show Run (1::t) [1] t from .step (.pop _ _) (.nil _))

lemma five_out (ha : a%2=1) (hd : 0<d) :
    Run [] (five a d e) (1::List.replicate (d-1+e) 0) := by
  let Z := fun n => List.replicate n (0:Fin 2)
  have p := doubles (0:Fin 2) (a/2)
  have t : Run ([] : Bin) [0,1,1,1,0] [1,1,1] := by
    exact .step (.push _ _) (.step (.push _ _) (.step (.push _ _)
      (.step (.push _ _) (.step (.pop _ _) (.nil _)))))
  have u : Run ([1,1,1]:Bin) (z (d-1) [1]) (1::1::Z (d-1)) := by
    simpa [Z] using next_one [1,1] 0 (d-1)
  have v := next_one [1] (d-1) e
  have ea : Z a = Z (2*(a/2)) ++ [0] := by
    change Z a = Z (2*(a/2)) ++ Z 1
    unfold Z
    rw [← List.replicate_add,show 2*(a/2)+1=a by omega]
  have ed : Z d = 0 :: Z (d-1) :=
    by simpa only [Z,Nat.sub_add_cancel hd] using List.replicate_succ (n:=d-1) (a:=(0:Fin 2))
  change Run [] (Z a ++ 1::1::1::(Z d ++ 1::z e [1])) _
  rw [ea,ed]
  simpa only [Z,z,List.append_assoc,List.cons_append,List.nil_append]
    using p.join (t.join (u.join v))

lemma six_out (ha : a%2=1) (hd : 0<d) :
    Run [] (six a 0 0 d e f) (List.replicate (d-1+e+f) 0) := by
  simpa [six,five,z] using (five_out (e:=e) ha hd).join (next_one [] (d-1+e) f)

lemma split_six (hp : (a+d+e+f+g+h+i+j+k)%2=0) (ha : a%2=1) (hd : 0<d)
    (hle : d-1+e+f+2*min4 (k+g) h i j ≤ g+h+i+j+k) :
    Cut2 (ten a 0 0 d e f g h i j k) := by
  have g' := right_buffer (six_out (e:=e) (f:=f) ha hd)
    (four_tail (s:=g) (a:=h) (b:=i) (c:=j) (d:=k) (by omega) hle)
  simpa [ten,four,six,z] using g'

lemma split_five (hp : (a+d+e+f+g+h+k)%2=0) (ha : a%2=1) (hd : 0<d)
    (hle : d+e ≤ h+g) (hgt : g+h+k < d-1+e+f) :
    Cut2 (ten a 0 0 d e f g h 0 0 k) := by
  refine ⟨five a d e,four f g h 0,1::List.replicate k 0,
    by simp [five,ten,four,six,z],Or.inr (Or.inl ?_)⟩
  have m : Inside (g+h) 0 (four 0 g h 0) := by
    simpa using inside4 (b:=g) (c:=h) (d:=0) 0 h (by omega) (by omega) le_rfl
  have t := m.incoming (a:=k+f) (q:=d-1+e) (by omega) (by omega) (by omega)
  rw [square_iff_run,List.append_assoc]
  apply Run.join (five_out ha hd)
  rw [List.cons_append]
  apply Run.step (.pop _ _)
  simpa only [four,z,List.replicate_add,List.replicate_zero,List.nil_append,
    List.append_assoc] using t

#print axioms split_five
end Shuf.Gaps
