import TypesEighteen

namespace HalfZero.Strips.Eighteen

lemma concentrated {n : ℕ} {u x y a b : Word}
    (hu : u = x ++ y) (hc : y ++ x = z n ++ (a ++ b)) (ha : a.count 1 = b.count 1)
    (hn : a.count 0 + b.count 0 ≤ n) : Blocks Feasible u := by
  have t := Window.packet_turn ((interval_start (a.count 0)).2 _ (Nat.zero_le _) le_rfl) ha
  have h := Window.close (n:=n-a.count 0) t (by omega)
  have he : Rot Feasible (y ++ x) := by
    refine ⟨z (n-a.count 0),z (a.count 0) ++ (a ++ b),?_,h⟩
    rw [hc,← List.append_assoc (z _) (z _),← z_add,Nat.sub_add_cancel (by omega)]
  obtain ⟨r,s,eq,p⟩ := rot_swap he
  exact use_rotation (hu.trans eq) p

set_option maxHeartbeats 2400000 in
lemma dom0 (a b c d e f g h i j k l m n o p q r s : ℕ) (hd : b+c+d+e+f+g+h+i+j+k+l+m+n+o+p+q+r ≤ a+s) :
    Good [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s] := by
  refine concentrated (x:=z a ++ [1] ++ z b ++ [1] ++ z c ++ [1] ++ z d ++ [1] ++ z e ++ [1] ++ z f ++ [1] ++ z g ++ [1] ++ z h ++ [1] ++ z i ++ [1] ++ z j ++ [1] ++ z k ++ [1] ++ z l ++ [1] ++ z m ++ [1] ++ z n ++ [1] ++ z o ++ [1] ++ z p ++ [1] ++ z q ++ [1] ++ z r ++ [1]) (y:=z s) (n:=s+a)
    (a:=[1] ++ z b ++ [1] ++ z c ++ [1] ++ z d ++ [1] ++ z e ++ [1] ++ z f ++ [1] ++ z g ++ [1] ++ z h ++ [1] ++ z i ++ [1] ++ z j) (b:=[1] ++ z k ++ [1] ++ z l ++ [1] ++ z m ++ [1] ++ z n ++ [1] ++ z o ++ [1] ++ z p ++ [1] ++ z q ++ [1] ++ z r ++ [1]) ?_ ?_ ?_ ?_
  · simp only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc]
  · simp only [z_add,List.append_assoc]
  · simp [z,run,List.count_replicate]
  · simp [z,run]
    omega

set_option maxHeartbeats 2400000 in
lemma dom1 (a b c d e f g h i j k l m n o p q r s : ℕ) (hd : a+c+d+e+f+g+h+i+j+k+l+m+n+o+p+q+r+s ≤ b) :
    Good [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s] := by
  refine concentrated (x:=z a ++ [1]) (y:=z b ++ [1] ++ z c ++ [1] ++ z d ++ [1] ++ z e ++ [1] ++ z f ++ [1] ++ z g ++ [1] ++ z h ++ [1] ++ z i ++ [1] ++ z j ++ [1] ++ z k ++ [1] ++ z l ++ [1] ++ z m ++ [1] ++ z n ++ [1] ++ z o ++ [1] ++ z p ++ [1] ++ z q ++ [1] ++ z r ++ [1] ++ z s) (n:=b)
    (a:=[1] ++ z c ++ [1] ++ z d ++ [1] ++ z e ++ [1] ++ z f ++ [1] ++ z g ++ [1] ++ z h ++ [1] ++ z i ++ [1] ++ z j ++ [1] ++ z k) (b:=[1] ++ z l ++ [1] ++ z m ++ [1] ++ z n ++ [1] ++ z o ++ [1] ++ z p ++ [1] ++ z q ++ [1] ++ z r ++ [1] ++ z s ++ z a ++ [1]) ?_ ?_ ?_ ?_
  · simp only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc]
  · simp only [List.append_assoc]
  · simp [z,run,List.count_replicate]
  · simp [z,run]
    omega

set_option maxHeartbeats 2400000 in
lemma dom2 (a b c d e f g h i j k l m n o p q r s : ℕ) (hd : a+b+d+e+f+g+h+i+j+k+l+m+n+o+p+q+r+s ≤ c) :
    Good [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s] := by
  refine concentrated (x:=z a ++ [1] ++ z b ++ [1]) (y:=z c ++ [1] ++ z d ++ [1] ++ z e ++ [1] ++ z f ++ [1] ++ z g ++ [1] ++ z h ++ [1] ++ z i ++ [1] ++ z j ++ [1] ++ z k ++ [1] ++ z l ++ [1] ++ z m ++ [1] ++ z n ++ [1] ++ z o ++ [1] ++ z p ++ [1] ++ z q ++ [1] ++ z r ++ [1] ++ z s) (n:=c)
    (a:=[1] ++ z d ++ [1] ++ z e ++ [1] ++ z f ++ [1] ++ z g ++ [1] ++ z h ++ [1] ++ z i ++ [1] ++ z j ++ [1] ++ z k ++ [1] ++ z l) (b:=[1] ++ z m ++ [1] ++ z n ++ [1] ++ z o ++ [1] ++ z p ++ [1] ++ z q ++ [1] ++ z r ++ [1] ++ z s ++ z a ++ [1] ++ z b ++ [1]) ?_ ?_ ?_ ?_
  · simp only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc]
  · simp only [List.append_assoc]
  · simp [z,run,List.count_replicate]
  · simp [z,run]
    omega

set_option maxHeartbeats 2400000 in
lemma dom3 (a b c d e f g h i j k l m n o p q r s : ℕ) (hd : a+b+c+e+f+g+h+i+j+k+l+m+n+o+p+q+r+s ≤ d) :
    Good [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s] := by
  refine concentrated (x:=z a ++ [1] ++ z b ++ [1] ++ z c ++ [1]) (y:=z d ++ [1] ++ z e ++ [1] ++ z f ++ [1] ++ z g ++ [1] ++ z h ++ [1] ++ z i ++ [1] ++ z j ++ [1] ++ z k ++ [1] ++ z l ++ [1] ++ z m ++ [1] ++ z n ++ [1] ++ z o ++ [1] ++ z p ++ [1] ++ z q ++ [1] ++ z r ++ [1] ++ z s) (n:=d)
    (a:=[1] ++ z e ++ [1] ++ z f ++ [1] ++ z g ++ [1] ++ z h ++ [1] ++ z i ++ [1] ++ z j ++ [1] ++ z k ++ [1] ++ z l ++ [1] ++ z m) (b:=[1] ++ z n ++ [1] ++ z o ++ [1] ++ z p ++ [1] ++ z q ++ [1] ++ z r ++ [1] ++ z s ++ z a ++ [1] ++ z b ++ [1] ++ z c ++ [1]) ?_ ?_ ?_ ?_
  · simp only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc]
  · simp only [List.append_assoc]
  · simp [z,run,List.count_replicate]
  · simp [z,run]
    omega

set_option maxHeartbeats 2400000 in
lemma dom4 (a b c d e f g h i j k l m n o p q r s : ℕ) (hd : a+b+c+d+f+g+h+i+j+k+l+m+n+o+p+q+r+s ≤ e) :
    Good [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s] := by
  refine concentrated (x:=z a ++ [1] ++ z b ++ [1] ++ z c ++ [1] ++ z d ++ [1]) (y:=z e ++ [1] ++ z f ++ [1] ++ z g ++ [1] ++ z h ++ [1] ++ z i ++ [1] ++ z j ++ [1] ++ z k ++ [1] ++ z l ++ [1] ++ z m ++ [1] ++ z n ++ [1] ++ z o ++ [1] ++ z p ++ [1] ++ z q ++ [1] ++ z r ++ [1] ++ z s) (n:=e)
    (a:=[1] ++ z f ++ [1] ++ z g ++ [1] ++ z h ++ [1] ++ z i ++ [1] ++ z j ++ [1] ++ z k ++ [1] ++ z l ++ [1] ++ z m ++ [1] ++ z n) (b:=[1] ++ z o ++ [1] ++ z p ++ [1] ++ z q ++ [1] ++ z r ++ [1] ++ z s ++ z a ++ [1] ++ z b ++ [1] ++ z c ++ [1] ++ z d ++ [1]) ?_ ?_ ?_ ?_
  · simp only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc]
  · simp only [List.append_assoc]
  · simp [z,run,List.count_replicate]
  · simp [z,run]
    omega

set_option maxHeartbeats 2400000 in
lemma dom5 (a b c d e f g h i j k l m n o p q r s : ℕ) (hd : a+b+c+d+e+g+h+i+j+k+l+m+n+o+p+q+r+s ≤ f) :
    Good [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s] := by
  refine concentrated (x:=z a ++ [1] ++ z b ++ [1] ++ z c ++ [1] ++ z d ++ [1] ++ z e ++ [1]) (y:=z f ++ [1] ++ z g ++ [1] ++ z h ++ [1] ++ z i ++ [1] ++ z j ++ [1] ++ z k ++ [1] ++ z l ++ [1] ++ z m ++ [1] ++ z n ++ [1] ++ z o ++ [1] ++ z p ++ [1] ++ z q ++ [1] ++ z r ++ [1] ++ z s) (n:=f)
    (a:=[1] ++ z g ++ [1] ++ z h ++ [1] ++ z i ++ [1] ++ z j ++ [1] ++ z k ++ [1] ++ z l ++ [1] ++ z m ++ [1] ++ z n ++ [1] ++ z o) (b:=[1] ++ z p ++ [1] ++ z q ++ [1] ++ z r ++ [1] ++ z s ++ z a ++ [1] ++ z b ++ [1] ++ z c ++ [1] ++ z d ++ [1] ++ z e ++ [1]) ?_ ?_ ?_ ?_
  · simp only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc]
  · simp only [List.append_assoc]
  · simp [z,run,List.count_replicate]
  · simp [z,run]
    omega

set_option maxHeartbeats 2400000 in
lemma dom6 (a b c d e f g h i j k l m n o p q r s : ℕ) (hd : a+b+c+d+e+f+h+i+j+k+l+m+n+o+p+q+r+s ≤ g) :
    Good [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s] := by
  refine concentrated (x:=z a ++ [1] ++ z b ++ [1] ++ z c ++ [1] ++ z d ++ [1] ++ z e ++ [1] ++ z f ++ [1]) (y:=z g ++ [1] ++ z h ++ [1] ++ z i ++ [1] ++ z j ++ [1] ++ z k ++ [1] ++ z l ++ [1] ++ z m ++ [1] ++ z n ++ [1] ++ z o ++ [1] ++ z p ++ [1] ++ z q ++ [1] ++ z r ++ [1] ++ z s) (n:=g)
    (a:=[1] ++ z h ++ [1] ++ z i ++ [1] ++ z j ++ [1] ++ z k ++ [1] ++ z l ++ [1] ++ z m ++ [1] ++ z n ++ [1] ++ z o ++ [1] ++ z p) (b:=[1] ++ z q ++ [1] ++ z r ++ [1] ++ z s ++ z a ++ [1] ++ z b ++ [1] ++ z c ++ [1] ++ z d ++ [1] ++ z e ++ [1] ++ z f ++ [1]) ?_ ?_ ?_ ?_
  · simp only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc]
  · simp only [List.append_assoc]
  · simp [z,run,List.count_replicate]
  · simp [z,run]
    omega

set_option maxHeartbeats 2400000 in
lemma dom7 (a b c d e f g h i j k l m n o p q r s : ℕ) (hd : a+b+c+d+e+f+g+i+j+k+l+m+n+o+p+q+r+s ≤ h) :
    Good [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s] := by
  refine concentrated (x:=z a ++ [1] ++ z b ++ [1] ++ z c ++ [1] ++ z d ++ [1] ++ z e ++ [1] ++ z f ++ [1] ++ z g ++ [1]) (y:=z h ++ [1] ++ z i ++ [1] ++ z j ++ [1] ++ z k ++ [1] ++ z l ++ [1] ++ z m ++ [1] ++ z n ++ [1] ++ z o ++ [1] ++ z p ++ [1] ++ z q ++ [1] ++ z r ++ [1] ++ z s) (n:=h)
    (a:=[1] ++ z i ++ [1] ++ z j ++ [1] ++ z k ++ [1] ++ z l ++ [1] ++ z m ++ [1] ++ z n ++ [1] ++ z o ++ [1] ++ z p ++ [1] ++ z q) (b:=[1] ++ z r ++ [1] ++ z s ++ z a ++ [1] ++ z b ++ [1] ++ z c ++ [1] ++ z d ++ [1] ++ z e ++ [1] ++ z f ++ [1] ++ z g ++ [1]) ?_ ?_ ?_ ?_
  · simp only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc]
  · simp only [List.append_assoc]
  · simp [z,run,List.count_replicate]
  · simp [z,run]
    omega

set_option maxHeartbeats 2400000 in
lemma dom8 (a b c d e f g h i j k l m n o p q r s : ℕ) (hd : a+b+c+d+e+f+g+h+j+k+l+m+n+o+p+q+r+s ≤ i) :
    Good [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s] := by
  refine concentrated (x:=z a ++ [1] ++ z b ++ [1] ++ z c ++ [1] ++ z d ++ [1] ++ z e ++ [1] ++ z f ++ [1] ++ z g ++ [1] ++ z h ++ [1]) (y:=z i ++ [1] ++ z j ++ [1] ++ z k ++ [1] ++ z l ++ [1] ++ z m ++ [1] ++ z n ++ [1] ++ z o ++ [1] ++ z p ++ [1] ++ z q ++ [1] ++ z r ++ [1] ++ z s) (n:=i)
    (a:=[1] ++ z j ++ [1] ++ z k ++ [1] ++ z l ++ [1] ++ z m ++ [1] ++ z n ++ [1] ++ z o ++ [1] ++ z p ++ [1] ++ z q ++ [1] ++ z r) (b:=[1] ++ z s ++ z a ++ [1] ++ z b ++ [1] ++ z c ++ [1] ++ z d ++ [1] ++ z e ++ [1] ++ z f ++ [1] ++ z g ++ [1] ++ z h ++ [1]) ?_ ?_ ?_ ?_
  · simp only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc]
  · simp only [List.append_assoc]
  · simp [z,run,List.count_replicate]
  · simp [z,run]
    omega

set_option maxHeartbeats 2400000 in
lemma dom9 (a b c d e f g h i j k l m n o p q r s : ℕ) (hd : a+b+c+d+e+f+g+h+i+k+l+m+n+o+p+q+r+s ≤ j) :
    Good [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s] := by
  refine concentrated (x:=z a ++ [1] ++ z b ++ [1] ++ z c ++ [1] ++ z d ++ [1] ++ z e ++ [1] ++ z f ++ [1] ++ z g ++ [1] ++ z h ++ [1] ++ z i ++ [1]) (y:=z j ++ [1] ++ z k ++ [1] ++ z l ++ [1] ++ z m ++ [1] ++ z n ++ [1] ++ z o ++ [1] ++ z p ++ [1] ++ z q ++ [1] ++ z r ++ [1] ++ z s) (n:=j)
    (a:=[1] ++ z k ++ [1] ++ z l ++ [1] ++ z m ++ [1] ++ z n ++ [1] ++ z o ++ [1] ++ z p ++ [1] ++ z q ++ [1] ++ z r ++ [1] ++ z s ++ z a) (b:=[1] ++ z b ++ [1] ++ z c ++ [1] ++ z d ++ [1] ++ z e ++ [1] ++ z f ++ [1] ++ z g ++ [1] ++ z h ++ [1] ++ z i ++ [1]) ?_ ?_ ?_ ?_
  · simp only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc]
  · simp only [List.append_assoc]
  · simp [z,run,List.count_replicate]
  · simp [z,run]
    omega

set_option maxHeartbeats 2400000 in
lemma dom10 (a b c d e f g h i j k l m n o p q r s : ℕ) (hd : a+b+c+d+e+f+g+h+i+j+l+m+n+o+p+q+r+s ≤ k) :
    Good [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s] := by
  refine concentrated (x:=z a ++ [1] ++ z b ++ [1] ++ z c ++ [1] ++ z d ++ [1] ++ z e ++ [1] ++ z f ++ [1] ++ z g ++ [1] ++ z h ++ [1] ++ z i ++ [1] ++ z j ++ [1]) (y:=z k ++ [1] ++ z l ++ [1] ++ z m ++ [1] ++ z n ++ [1] ++ z o ++ [1] ++ z p ++ [1] ++ z q ++ [1] ++ z r ++ [1] ++ z s) (n:=k)
    (a:=[1] ++ z l ++ [1] ++ z m ++ [1] ++ z n ++ [1] ++ z o ++ [1] ++ z p ++ [1] ++ z q ++ [1] ++ z r ++ [1] ++ z s ++ z a ++ [1] ++ z b) (b:=[1] ++ z c ++ [1] ++ z d ++ [1] ++ z e ++ [1] ++ z f ++ [1] ++ z g ++ [1] ++ z h ++ [1] ++ z i ++ [1] ++ z j ++ [1]) ?_ ?_ ?_ ?_
  · simp only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc]
  · simp only [List.append_assoc]
  · simp [z,run,List.count_replicate]
  · simp [z,run]
    omega

set_option maxHeartbeats 2400000 in
lemma dom11 (a b c d e f g h i j k l m n o p q r s : ℕ) (hd : a+b+c+d+e+f+g+h+i+j+k+m+n+o+p+q+r+s ≤ l) :
    Good [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s] := by
  refine concentrated (x:=z a ++ [1] ++ z b ++ [1] ++ z c ++ [1] ++ z d ++ [1] ++ z e ++ [1] ++ z f ++ [1] ++ z g ++ [1] ++ z h ++ [1] ++ z i ++ [1] ++ z j ++ [1] ++ z k ++ [1]) (y:=z l ++ [1] ++ z m ++ [1] ++ z n ++ [1] ++ z o ++ [1] ++ z p ++ [1] ++ z q ++ [1] ++ z r ++ [1] ++ z s) (n:=l)
    (a:=[1] ++ z m ++ [1] ++ z n ++ [1] ++ z o ++ [1] ++ z p ++ [1] ++ z q ++ [1] ++ z r ++ [1] ++ z s ++ z a ++ [1] ++ z b ++ [1] ++ z c) (b:=[1] ++ z d ++ [1] ++ z e ++ [1] ++ z f ++ [1] ++ z g ++ [1] ++ z h ++ [1] ++ z i ++ [1] ++ z j ++ [1] ++ z k ++ [1]) ?_ ?_ ?_ ?_
  · simp only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc]
  · simp only [List.append_assoc]
  · simp [z,run,List.count_replicate]
  · simp [z,run]
    omega

set_option maxHeartbeats 2400000 in
lemma dom12 (a b c d e f g h i j k l m n o p q r s : ℕ) (hd : a+b+c+d+e+f+g+h+i+j+k+l+n+o+p+q+r+s ≤ m) :
    Good [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s] := by
  refine concentrated (x:=z a ++ [1] ++ z b ++ [1] ++ z c ++ [1] ++ z d ++ [1] ++ z e ++ [1] ++ z f ++ [1] ++ z g ++ [1] ++ z h ++ [1] ++ z i ++ [1] ++ z j ++ [1] ++ z k ++ [1] ++ z l ++ [1]) (y:=z m ++ [1] ++ z n ++ [1] ++ z o ++ [1] ++ z p ++ [1] ++ z q ++ [1] ++ z r ++ [1] ++ z s) (n:=m)
    (a:=[1] ++ z n ++ [1] ++ z o ++ [1] ++ z p ++ [1] ++ z q ++ [1] ++ z r ++ [1] ++ z s ++ z a ++ [1] ++ z b ++ [1] ++ z c ++ [1] ++ z d) (b:=[1] ++ z e ++ [1] ++ z f ++ [1] ++ z g ++ [1] ++ z h ++ [1] ++ z i ++ [1] ++ z j ++ [1] ++ z k ++ [1] ++ z l ++ [1]) ?_ ?_ ?_ ?_
  · simp only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc]
  · simp only [List.append_assoc]
  · simp [z,run,List.count_replicate]
  · simp [z,run]
    omega

set_option maxHeartbeats 2400000 in
lemma dom13 (a b c d e f g h i j k l m n o p q r s : ℕ) (hd : a+b+c+d+e+f+g+h+i+j+k+l+m+o+p+q+r+s ≤ n) :
    Good [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s] := by
  refine concentrated (x:=z a ++ [1] ++ z b ++ [1] ++ z c ++ [1] ++ z d ++ [1] ++ z e ++ [1] ++ z f ++ [1] ++ z g ++ [1] ++ z h ++ [1] ++ z i ++ [1] ++ z j ++ [1] ++ z k ++ [1] ++ z l ++ [1] ++ z m ++ [1]) (y:=z n ++ [1] ++ z o ++ [1] ++ z p ++ [1] ++ z q ++ [1] ++ z r ++ [1] ++ z s) (n:=n)
    (a:=[1] ++ z o ++ [1] ++ z p ++ [1] ++ z q ++ [1] ++ z r ++ [1] ++ z s ++ z a ++ [1] ++ z b ++ [1] ++ z c ++ [1] ++ z d ++ [1] ++ z e) (b:=[1] ++ z f ++ [1] ++ z g ++ [1] ++ z h ++ [1] ++ z i ++ [1] ++ z j ++ [1] ++ z k ++ [1] ++ z l ++ [1] ++ z m ++ [1]) ?_ ?_ ?_ ?_
  · simp only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc]
  · simp only [List.append_assoc]
  · simp [z,run,List.count_replicate]
  · simp [z,run]
    omega

set_option maxHeartbeats 2400000 in
lemma dom14 (a b c d e f g h i j k l m n o p q r s : ℕ) (hd : a+b+c+d+e+f+g+h+i+j+k+l+m+n+p+q+r+s ≤ o) :
    Good [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s] := by
  refine concentrated (x:=z a ++ [1] ++ z b ++ [1] ++ z c ++ [1] ++ z d ++ [1] ++ z e ++ [1] ++ z f ++ [1] ++ z g ++ [1] ++ z h ++ [1] ++ z i ++ [1] ++ z j ++ [1] ++ z k ++ [1] ++ z l ++ [1] ++ z m ++ [1] ++ z n ++ [1]) (y:=z o ++ [1] ++ z p ++ [1] ++ z q ++ [1] ++ z r ++ [1] ++ z s) (n:=o)
    (a:=[1] ++ z p ++ [1] ++ z q ++ [1] ++ z r ++ [1] ++ z s ++ z a ++ [1] ++ z b ++ [1] ++ z c ++ [1] ++ z d ++ [1] ++ z e ++ [1] ++ z f) (b:=[1] ++ z g ++ [1] ++ z h ++ [1] ++ z i ++ [1] ++ z j ++ [1] ++ z k ++ [1] ++ z l ++ [1] ++ z m ++ [1] ++ z n ++ [1]) ?_ ?_ ?_ ?_
  · simp only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc]
  · simp only [List.append_assoc]
  · simp [z,run,List.count_replicate]
  · simp [z,run]
    omega

set_option maxHeartbeats 2400000 in
lemma dom15 (a b c d e f g h i j k l m n o p q r s : ℕ) (hd : a+b+c+d+e+f+g+h+i+j+k+l+m+n+o+q+r+s ≤ p) :
    Good [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s] := by
  refine concentrated (x:=z a ++ [1] ++ z b ++ [1] ++ z c ++ [1] ++ z d ++ [1] ++ z e ++ [1] ++ z f ++ [1] ++ z g ++ [1] ++ z h ++ [1] ++ z i ++ [1] ++ z j ++ [1] ++ z k ++ [1] ++ z l ++ [1] ++ z m ++ [1] ++ z n ++ [1] ++ z o ++ [1]) (y:=z p ++ [1] ++ z q ++ [1] ++ z r ++ [1] ++ z s) (n:=p)
    (a:=[1] ++ z q ++ [1] ++ z r ++ [1] ++ z s ++ z a ++ [1] ++ z b ++ [1] ++ z c ++ [1] ++ z d ++ [1] ++ z e ++ [1] ++ z f ++ [1] ++ z g) (b:=[1] ++ z h ++ [1] ++ z i ++ [1] ++ z j ++ [1] ++ z k ++ [1] ++ z l ++ [1] ++ z m ++ [1] ++ z n ++ [1] ++ z o ++ [1]) ?_ ?_ ?_ ?_
  · simp only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc]
  · simp only [List.append_assoc]
  · simp [z,run,List.count_replicate]
  · simp [z,run]
    omega

set_option maxHeartbeats 2400000 in
lemma dom16 (a b c d e f g h i j k l m n o p q r s : ℕ) (hd : a+b+c+d+e+f+g+h+i+j+k+l+m+n+o+p+r+s ≤ q) :
    Good [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s] := by
  refine concentrated (x:=z a ++ [1] ++ z b ++ [1] ++ z c ++ [1] ++ z d ++ [1] ++ z e ++ [1] ++ z f ++ [1] ++ z g ++ [1] ++ z h ++ [1] ++ z i ++ [1] ++ z j ++ [1] ++ z k ++ [1] ++ z l ++ [1] ++ z m ++ [1] ++ z n ++ [1] ++ z o ++ [1] ++ z p ++ [1]) (y:=z q ++ [1] ++ z r ++ [1] ++ z s) (n:=q)
    (a:=[1] ++ z r ++ [1] ++ z s ++ z a ++ [1] ++ z b ++ [1] ++ z c ++ [1] ++ z d ++ [1] ++ z e ++ [1] ++ z f ++ [1] ++ z g ++ [1] ++ z h) (b:=[1] ++ z i ++ [1] ++ z j ++ [1] ++ z k ++ [1] ++ z l ++ [1] ++ z m ++ [1] ++ z n ++ [1] ++ z o ++ [1] ++ z p ++ [1]) ?_ ?_ ?_ ?_
  · simp only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc]
  · simp only [List.append_assoc]
  · simp [z,run,List.count_replicate]
  · simp [z,run]
    omega

set_option maxHeartbeats 2400000 in
lemma dom17 (a b c d e f g h i j k l m n o p q r s : ℕ) (hd : a+b+c+d+e+f+g+h+i+j+k+l+m+n+o+p+q+s ≤ r) :
    Good [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s] := by
  refine concentrated (x:=z a ++ [1] ++ z b ++ [1] ++ z c ++ [1] ++ z d ++ [1] ++ z e ++ [1] ++ z f ++ [1] ++ z g ++ [1] ++ z h ++ [1] ++ z i ++ [1] ++ z j ++ [1] ++ z k ++ [1] ++ z l ++ [1] ++ z m ++ [1] ++ z n ++ [1] ++ z o ++ [1] ++ z p ++ [1] ++ z q ++ [1]) (y:=z r ++ [1] ++ z s) (n:=r)
    (a:=[1] ++ z s ++ z a ++ [1] ++ z b ++ [1] ++ z c ++ [1] ++ z d ++ [1] ++ z e ++ [1] ++ z f ++ [1] ++ z g ++ [1] ++ z h ++ [1] ++ z i) (b:=[1] ++ z j ++ [1] ++ z k ++ [1] ++ z l ++ [1] ++ z m ++ [1] ++ z n ++ [1] ++ z o ++ [1] ++ z p ++ [1] ++ z q ++ [1]) ?_ ?_ ?_ ?_
  · simp only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc]
  · simp only [List.append_assoc]
  · simp [z,run,List.count_replicate]
  · simp [z,run]
    omega

end HalfZero.Strips.Eighteen
