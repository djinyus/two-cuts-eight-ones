import TypesEighteen

namespace HalfZero.Strips.Eighteen

set_option maxHeartbeats 1500000 in
lemma pk8 (a b c d e f g h i j k l m n o : ℕ) :
    Packet (([1] ++ z a ++ [1] ++ z b ++ [1] ++ z c ++ [1] ++ z d ++ [1] ++ z e ++ [1] ++ z f ++ [1] ++ z g ++ [1]) ++
      z h ++ ([1] ++ z i ++ [1] ++ z j ++ [1] ++ z k ++ [1] ++ z l ++ [1] ++ z m ++ [1] ++ z n ++ [1] ++ z o ++ [1]))
        (a+b+c+d+e+f+g) h (i+j+k+l+m+n+o) := by
  apply make_packet <;> simp [z,run,List.count_replicate] <;> omega

set_option maxHeartbeats 1500000 in
lemma pk9 (a b c d e f g h i j k l m n o p q : ℕ) :
    Packet (([1] ++ z a ++ [1] ++ z b ++ [1] ++ z c ++ [1] ++ z d ++ [1] ++ z e ++ [1] ++ z f ++ [1] ++ z g ++ [1] ++ z h ++ [1]) ++
      z i ++ ([1] ++ z j ++ [1] ++ z k ++ [1] ++ z l ++ [1] ++ z m ++ [1] ++ z n ++ [1] ++ z o ++ [1] ++ z p ++ [1] ++ z q ++ [1]))
        (a+b+c+d+e+f+g+h) i (j+k+l+m+n+o+p+q) := by
  apply make_packet <;> simp [z,run,List.count_replicate] <;> omega

end HalfZero.Strips.Eighteen
