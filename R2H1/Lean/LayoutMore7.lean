import NewPackets

namespace HalfZero.Strips.Eighteen

set_option maxHeartbeats 6000000 in
lemma layout32 (a b c d e f g h i j k : ℕ)
    (h0 : e+f ≤ g+h+i)
    (h1 : j ≤ k)
    (h2 : h+i+j ≤ d+e+f+g+k)
    (h3 : h ≤ d+e+f+g)
    (h4 : b+c+d+e+f ≤ a+g+h+i)
    (h5 : b+c ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk3 b c d e f) g
    (first_high (by omega))
    (first_low (by omega))
  have s2 := step s1 (pk2 h i j) k
    (first_high (high (by omega) (by omega)))
    (first_low (low (by omega) (by omega) (by omega)))
  have hs := finish s2
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (by omega)))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout1131 (a b c d e f g h i j k l m : ℕ)
    (h0 : i+j ≤ k+l)
    (h1 : l ≤ h+i+j+k+m)
    (h2 : f+g+h+i+j ≤ d+e+k+l)
    (h3 : f+g ≤ d+e)
    (h4 : d ≤ b+c+e+f+g+h)
    (h5 : d+l ≤ b+c+e+f+g+h+i+j+k+m)
    (h6 : b ≤ a+c+d)
    (h7 : b+f+g+h+i+j ≤ a+c+d+e+k+l)
    (h8 : b+f+g ≤ a+c+d+e)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk1 b) c
    (Nat.zero_le _)
    (first_low (by omega))
  have s2 := step s1 (pk1 d) e
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (by omega)))
  have s3 := step s2 (pk3 f g h i j) k
    (first_high (high (by omega) (low (by omega) (by omega) (by omega))))
    (first_low (low (by omega) (by omega) (high (by omega) (by omega))))
  have s4 := step s3 (pk1 l) m
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have hs := finish s4
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout141 (a b c d e f g h i j k l m : ℕ)
    (h0 : h+i+j ≤ k+l)
    (h1 : l ≤ g+h+i+j+k+m)
    (h2 : d+e+f+g+h+i+j ≤ b+c+k+l)
    (h3 : d+e+f ≤ b+c)
    (h4 : b ≤ a+c+d+e+f+g)
    (h5 : b+l ≤ a+c+d+e+f+g+h+i+j+k+m)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk1 b) c
    (Nat.zero_le _)
    (first_low (by omega))
  have s2 := step s1 (pk4 d e f g h i j) k
    (first_high (high (by omega) (by omega)))
    (first_low (low (by omega) (by omega) (by omega)))
  have s3 := step s2 (pk1 l) m
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (by omega))))
  have hs := finish s3
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout231 (a b c d e f g h i j k l m : ℕ)
    (h0 : d ≤ e+f+g+h)
    (h1 : d+l ≤ e+f+g+h+i+j+k+m)
    (h2 : i+j ≤ k+l)
    (h3 : l ≤ h+i+j+k+m)
    (h4 : f+g+h+i+j ≤ c+d+e+k+l)
    (h5 : f+g ≤ c+d+e)
    (h6 : b+c+d ≤ a+e+f+g+h)
    (h7 : b+c+d+l ≤ a+e+f+g+h+i+j+k+m)
    (h8 : b ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk2 b c d) e
    (first_high (by omega))
    (first_low (by omega))
  have s2 := step s1 (pk3 f g h i j) k
    (first_high (high (by omega) (by omega)))
    (first_low (low (by omega) (by omega) (by omega)))
  have s3 := step s2 (pk1 l) m
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (by omega))))
  have hs := finish s3
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout6 (a b c d e f g h i j k l m : ℕ)
    (h0 : h+i+j+k+l ≤ m)
    (h1 : b+c+d+e+f+g+h+i+j+k+l ≤ a+m)
    (h2 : b+c+d+e+f ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk6 b c d e f g h i j k l) m
    (first_high (by omega))
    (first_low (by omega))
  have hs := finish s1
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (by omega))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout11221 (a b c d e f g h i j k l m n o : ℕ)
    (h0 : h ≤ i+j+k)
    (h1 : h+n ≤ i+j+k+l+m+o)
    (h2 : l ≤ m+n)
    (h3 : n ≤ k+l+m+o)
    (h4 : j+k+l ≤ g+h+i+m+n)
    (h5 : j ≤ g+h+i)
    (h6 : f+g+h ≤ d+e+i+j+k)
    (h7 : f+g+h+n ≤ d+e+i+j+k+l+m+o)
    (h8 : f ≤ d+e)
    (h9 : d ≤ b+c+e+f+g)
    (h10 : d+j+k+l ≤ b+c+e+f+g+h+i+m+n)
    (h11 : d+j ≤ b+c+e+f+g+h+i)
    (h12 : b ≤ a+c+d)
    (h13 : b+f+g+h ≤ a+c+d+e+i+j+k)
    (h14 : b+f+g+h+n ≤ a+c+d+e+i+j+k+l+m+o)
    (h15 : b+f ≤ a+c+d+e)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk1 b) c
    (Nat.zero_le _)
    (first_low (by omega))
  have s2 := step s1 (pk1 d) e
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (by omega)))
  have s3 := step s2 (pk2 f g h) i
    (first_high (high (by omega) (low (by omega) (by omega) (by omega))))
    (first_low (low (by omega) (by omega) (high (by omega) (by omega))))
  have s4 := step s3 (pk2 j k l) m
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have s5 := step s4 (pk1 n) o
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have hs := finish s5
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout12121 (a b c d e f g h i j k l m n o : ℕ)
    (h0 : f ≤ g+h)
    (h1 : f+j+k+l ≤ g+h+i+m+n)
    (h2 : f+j ≤ g+h+i)
    (h3 : l ≤ m+n)
    (h4 : n ≤ k+l+m+o)
    (h5 : j+k+l ≤ h+i+m+n)
    (h6 : j ≤ h+i)
    (h7 : h ≤ e+f+g+i+j+k)
    (h8 : h+n ≤ e+f+g+i+j+k+l+m+o)
    (h9 : d+e+f ≤ b+c+g+h)
    (h10 : d+e+f+j+k+l ≤ b+c+g+h+i+m+n)
    (h11 : d+e+f+j ≤ b+c+g+h+i)
    (h12 : d ≤ b+c)
    (h13 : b ≤ a+c+d+e)
    (h14 : b+h ≤ a+c+d+e+f+g+i+j+k)
    (h15 : b+h+n ≤ a+c+d+e+f+g+i+j+k+l+m+o)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk1 b) c
    (Nat.zero_le _)
    (first_low (by omega))
  have s2 := step s1 (pk2 d e f) g
    (first_high (high (by omega) (by omega)))
    (first_low (low (by omega) (by omega) (by omega)))
  have s3 := step s2 (pk1 h) i
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (by omega))))
  have s4 := step s3 (pk2 j k l) m
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have s5 := step s4 (pk1 n) o
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have hs := finish s5
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout142 (a b c d e f g h i j k l m n o : ℕ)
    (h0 : h+i+j ≤ k+l+m)
    (h1 : n ≤ o)
    (h2 : l+m+n ≤ g+h+i+j+k+o)
    (h3 : l ≤ g+h+i+j+k)
    (h4 : d+e+f+g+h+i+j ≤ b+c+k+l+m)
    (h5 : d+e+f ≤ b+c)
    (h6 : b ≤ a+c+d+e+f+g)
    (h7 : b+l+m+n ≤ a+c+d+e+f+g+h+i+j+k+o)
    (h8 : b+l ≤ a+c+d+e+f+g+h+i+j+k)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk1 b) c
    (Nat.zero_le _)
    (first_low (by omega))
  have s2 := step s1 (pk4 d e f g h i j) k
    (first_high (high (by omega) (by omega)))
    (first_low (low (by omega) (by omega) (by omega)))
  have s3 := step s2 (pk2 l m n) o
    (first_high (high (by omega) (low (by omega) (by omega) (by omega))))
    (first_low (low (by omega) (by omega) (high (by omega) (by omega))))
  have hs := finish s3
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout2122 (a b c d e f g h i j k l m n o : ℕ)
    (h0 : d ≤ e+f)
    (h1 : d+h+i+j ≤ e+f+g+k+l+m)
    (h2 : d+h ≤ e+f+g)
    (h3 : j ≤ k+l+m)
    (h4 : n ≤ o)
    (h5 : l+m+n ≤ i+j+k+o)
    (h6 : l ≤ i+j+k)
    (h7 : h+i+j ≤ f+g+k+l+m)
    (h8 : h ≤ f+g)
    (h9 : f ≤ c+d+e+g+h+i)
    (h10 : f+l+m+n ≤ c+d+e+g+h+i+j+k+o)
    (h11 : f+l ≤ c+d+e+g+h+i+j+k)
    (h12 : b+c+d ≤ a+e+f)
    (h13 : b+c+d+h+i+j ≤ a+e+f+g+k+l+m)
    (h14 : b+c+d+h ≤ a+e+f+g)
    (h15 : b ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk2 b c d) e
    (first_high (by omega))
    (first_low (by omega))
  have s2 := step s1 (pk1 f) g
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (by omega)))
  have s3 := step s2 (pk2 h i j) k
    (first_high (high (by omega) (low (by omega) (by omega) (by omega))))
    (first_low (low (by omega) (by omega) (high (by omega) (by omega))))
  have s4 := step s3 (pk2 l m n) o
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have hs := finish s4
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout232 (a b c d e f g h i j k l m n o : ℕ)
    (h0 : d ≤ e+f+g+h)
    (h1 : d+l+m+n ≤ e+f+g+h+i+j+k+o)
    (h2 : d+l ≤ e+f+g+h+i+j+k)
    (h3 : i+j ≤ k+l+m)
    (h4 : n ≤ o)
    (h5 : l+m+n ≤ h+i+j+k+o)
    (h6 : l ≤ h+i+j+k)
    (h7 : f+g+h+i+j ≤ c+d+e+k+l+m)
    (h8 : f+g ≤ c+d+e)
    (h9 : b+c+d ≤ a+e+f+g+h)
    (h10 : b+c+d+l+m+n ≤ a+e+f+g+h+i+j+k+o)
    (h11 : b+c+d+l ≤ a+e+f+g+h+i+j+k)
    (h12 : b ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk2 b c d) e
    (first_high (by omega))
    (first_low (by omega))
  have s2 := step s1 (pk3 f g h i j) k
    (first_high (high (by omega) (by omega)))
    (first_low (low (by omega) (by omega) (by omega)))
  have s3 := step s2 (pk2 l m n) o
    (first_high (high (by omega) (low (by omega) (by omega) (by omega))))
    (first_low (low (by omega) (by omega) (high (by omega) (by omega))))
  have hs := finish s3
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout322 (a b c d e f g h i j k l m n o : ℕ)
    (h0 : e+f ≤ g+h+i)
    (h1 : e+f+l+m+n ≤ g+h+i+j+k+o)
    (h2 : e+f+l ≤ g+h+i+j+k)
    (h3 : j ≤ k+l+m)
    (h4 : n ≤ o)
    (h5 : l+m+n ≤ i+j+k+o)
    (h6 : l ≤ i+j+k)
    (h7 : h+i+j ≤ d+e+f+g+k+l+m)
    (h8 : h ≤ d+e+f+g)
    (h9 : b+c+d+e+f ≤ a+g+h+i)
    (h10 : b+c+d+e+f+l+m+n ≤ a+g+h+i+j+k+o)
    (h11 : b+c+d+e+f+l ≤ a+g+h+i+j+k)
    (h12 : b+c ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk3 b c d e f) g
    (first_high (by omega))
    (first_low (by omega))
  have s2 := step s1 (pk2 h i j) k
    (first_high (high (by omega) (by omega)))
    (first_low (low (by omega) (by omega) (by omega)))
  have s3 := step s2 (pk2 l m n) o
    (first_high (high (by omega) (low (by omega) (by omega) (by omega))))
    (first_low (low (by omega) (by omega) (high (by omega) (by omega))))
  have hs := finish s3
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout1111112 (a b c d e f g h i j k l m n o p q : ℕ)
    (h0 : p ≤ q)
    (h1 : n+o+p ≤ l+m+q)
    (h2 : n ≤ l+m)
    (h3 : l ≤ j+k+m+n+o)
    (h4 : j ≤ h+i+k+l)
    (h5 : j+n+o+p ≤ h+i+k+l+m+q)
    (h6 : j+n ≤ h+i+k+l+m)
    (h7 : h ≤ f+g+i+j)
    (h8 : h+l ≤ f+g+i+j+k+m+n+o)
    (h9 : f ≤ d+e+g+h)
    (h10 : f+j ≤ d+e+g+h+i+k+l)
    (h11 : f+j+n+o+p ≤ d+e+g+h+i+k+l+m+q)
    (h12 : f+j+n ≤ d+e+g+h+i+k+l+m)
    (h13 : d ≤ b+c+e+f)
    (h14 : d+h ≤ b+c+e+f+g+i+j)
    (h15 : d+h+l ≤ b+c+e+f+g+i+j+k+m+n+o)
    (h16 : b ≤ a+c+d)
    (h17 : b+f ≤ a+c+d+e+g+h)
    (h18 : b+f+j ≤ a+c+d+e+g+h+i+k+l)
    (h19 : b+f+j+n+o+p ≤ a+c+d+e+g+h+i+k+l+m+q)
    (h20 : b+f+j+n ≤ a+c+d+e+g+h+i+k+l+m)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk1 b) c
    (Nat.zero_le _)
    (first_low (by omega))
  have s2 := step s1 (pk1 d) e
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (by omega)))
  have s3 := step s2 (pk1 f) g
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (by omega))))
  have s4 := step s3 (pk1 h) i
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have s5 := step s4 (pk1 j) k
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have s6 := step s5 (pk1 l) m
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))))
  have s7 := step s6 (pk2 n o p) q
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))))
  have hs := finish s7
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout12122 (a b c d e f g h i j k l m n o p q : ℕ)
    (h0 : f ≤ g+h)
    (h1 : f+j+k+l ≤ g+h+i+m+n+o)
    (h2 : f+j ≤ g+h+i)
    (h3 : l ≤ m+n+o)
    (h4 : p ≤ q)
    (h5 : n+o+p ≤ k+l+m+q)
    (h6 : n ≤ k+l+m)
    (h7 : j+k+l ≤ h+i+m+n+o)
    (h8 : j ≤ h+i)
    (h9 : h ≤ e+f+g+i+j+k)
    (h10 : h+n+o+p ≤ e+f+g+i+j+k+l+m+q)
    (h11 : h+n ≤ e+f+g+i+j+k+l+m)
    (h12 : d+e+f ≤ b+c+g+h)
    (h13 : d+e+f+j+k+l ≤ b+c+g+h+i+m+n+o)
    (h14 : d+e+f+j ≤ b+c+g+h+i)
    (h15 : d ≤ b+c)
    (h16 : b ≤ a+c+d+e)
    (h17 : b+h ≤ a+c+d+e+f+g+i+j+k)
    (h18 : b+h+n+o+p ≤ a+c+d+e+f+g+i+j+k+l+m+q)
    (h19 : b+h+n ≤ a+c+d+e+f+g+i+j+k+l+m)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk1 b) c
    (Nat.zero_le _)
    (first_low (by omega))
  have s2 := step s1 (pk2 d e f) g
    (first_high (high (by omega) (by omega)))
    (first_low (low (by omega) (by omega) (by omega)))
  have s3 := step s2 (pk1 h) i
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (by omega))))
  have s4 := step s3 (pk2 j k l) m
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have s5 := step s4 (pk2 n o p) q
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have hs := finish s5
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout211112 (a b c d e f g h i j k l m n o p q : ℕ)
    (h0 : d ≤ e+f)
    (h1 : d+h ≤ e+f+g+i+j)
    (h2 : d+h+l ≤ e+f+g+i+j+k+m+n+o)
    (h3 : p ≤ q)
    (h4 : n+o+p ≤ l+m+q)
    (h5 : n ≤ l+m)
    (h6 : l ≤ j+k+m+n+o)
    (h7 : j ≤ h+i+k+l)
    (h8 : j+n+o+p ≤ h+i+k+l+m+q)
    (h9 : j+n ≤ h+i+k+l+m)
    (h10 : h ≤ f+g+i+j)
    (h11 : h+l ≤ f+g+i+j+k+m+n+o)
    (h12 : f ≤ c+d+e+g+h)
    (h13 : f+j ≤ c+d+e+g+h+i+k+l)
    (h14 : f+j+n+o+p ≤ c+d+e+g+h+i+k+l+m+q)
    (h15 : f+j+n ≤ c+d+e+g+h+i+k+l+m)
    (h16 : b+c+d ≤ a+e+f)
    (h17 : b+c+d+h ≤ a+e+f+g+i+j)
    (h18 : b+c+d+h+l ≤ a+e+f+g+i+j+k+m+n+o)
    (h19 : b ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk2 b c d) e
    (first_high (by omega))
    (first_low (by omega))
  have s2 := step s1 (pk1 f) g
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (by omega)))
  have s3 := step s2 (pk1 h) i
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (by omega))))
  have s4 := step s3 (pk1 j) k
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have s5 := step s4 (pk1 l) m
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have s6 := step s5 (pk2 n o p) q
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))))
  have hs := finish s6
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout21221 (a b c d e f g h i j k l m n o p q : ℕ)
    (h0 : d ≤ e+f)
    (h1 : d+h+i+j ≤ e+f+g+k+l+m)
    (h2 : d+h+i+j+p ≤ e+f+g+k+l+m+n+o+q)
    (h3 : d+h ≤ e+f+g)
    (h4 : j ≤ k+l+m)
    (h5 : j+p ≤ k+l+m+n+o+q)
    (h6 : n ≤ o+p)
    (h7 : p ≤ m+n+o+q)
    (h8 : l+m+n ≤ i+j+k+o+p)
    (h9 : l ≤ i+j+k)
    (h10 : h+i+j ≤ f+g+k+l+m)
    (h11 : h+i+j+p ≤ f+g+k+l+m+n+o+q)
    (h12 : h ≤ f+g)
    (h13 : f ≤ c+d+e+g+h+i)
    (h14 : f+l+m+n ≤ c+d+e+g+h+i+j+k+o+p)
    (h15 : f+l ≤ c+d+e+g+h+i+j+k)
    (h16 : b+c+d ≤ a+e+f)
    (h17 : b+c+d+h+i+j ≤ a+e+f+g+k+l+m)
    (h18 : b+c+d+h+i+j+p ≤ a+e+f+g+k+l+m+n+o+q)
    (h19 : b+c+d+h ≤ a+e+f+g)
    (h20 : b ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk2 b c d) e
    (first_high (by omega))
    (first_low (by omega))
  have s2 := step s1 (pk1 f) g
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (by omega)))
  have s3 := step s2 (pk2 h i j) k
    (first_high (high (by omega) (low (by omega) (by omega) (by omega))))
    (first_low (low (by omega) (by omega) (high (by omega) (by omega))))
  have s4 := step s3 (pk2 l m n) o
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have s5 := step s4 (pk1 p) q
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have hs := finish s5
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout31112 (a b c d e f g h i j k l m n o p q : ℕ)
    (h0 : e+f ≤ g+h)
    (h1 : e+f+j ≤ g+h+i+k+l)
    (h2 : e+f+j+n+o+p ≤ g+h+i+k+l+m+q)
    (h3 : e+f+j+n ≤ g+h+i+k+l+m)
    (h4 : p ≤ q)
    (h5 : n+o+p ≤ l+m+q)
    (h6 : n ≤ l+m)
    (h7 : l ≤ j+k+m+n+o)
    (h8 : j ≤ h+i+k+l)
    (h9 : j+n+o+p ≤ h+i+k+l+m+q)
    (h10 : j+n ≤ h+i+k+l+m)
    (h11 : h ≤ d+e+f+g+i+j)
    (h12 : h+l ≤ d+e+f+g+i+j+k+m+n+o)
    (h13 : b+c+d+e+f ≤ a+g+h)
    (h14 : b+c+d+e+f+j ≤ a+g+h+i+k+l)
    (h15 : b+c+d+e+f+j+n+o+p ≤ a+g+h+i+k+l+m+q)
    (h16 : b+c+d+e+f+j+n ≤ a+g+h+i+k+l+m)
    (h17 : b+c ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk3 b c d e f) g
    (first_high (by omega))
    (first_low (by omega))
  have s2 := step s1 (pk1 h) i
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (by omega)))
  have s3 := step s2 (pk1 j) k
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (by omega))))
  have s4 := step s3 (pk1 l) m
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have s5 := step s4 (pk2 n o p) q
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have hs := finish s5
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout422 (a b c d e f g h i j k l m n o p q : ℕ)
    (h0 : f+g+h ≤ i+j+k)
    (h1 : f+g+h+n+o+p ≤ i+j+k+l+m+q)
    (h2 : f+g+h+n ≤ i+j+k+l+m)
    (h3 : l ≤ m+n+o)
    (h4 : p ≤ q)
    (h5 : n+o+p ≤ k+l+m+q)
    (h6 : n ≤ k+l+m)
    (h7 : j+k+l ≤ e+f+g+h+i+m+n+o)
    (h8 : j ≤ e+f+g+h+i)
    (h9 : b+c+d+e+f+g+h ≤ a+i+j+k)
    (h10 : b+c+d+e+f+g+h+n+o+p ≤ a+i+j+k+l+m+q)
    (h11 : b+c+d+e+f+g+h+n ≤ a+i+j+k+l+m)
    (h12 : b+c+d ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk4 b c d e f g h) i
    (first_high (by omega))
    (first_low (by omega))
  have s2 := step s1 (pk2 j k l) m
    (first_high (high (by omega) (by omega)))
    (first_low (low (by omega) (by omega) (by omega)))
  have s3 := step s2 (pk2 n o p) q
    (first_high (high (by omega) (low (by omega) (by omega) (by omega))))
    (first_low (low (by omega) (by omega) (high (by omega) (by omega))))
  have hs := finish s3
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout11111112 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : r ≤ s)
    (h1 : p+q+r ≤ n+o+s)
    (h2 : p ≤ n+o)
    (h3 : n ≤ l+m+o+p+q)
    (h4 : l ≤ j+k+m+n)
    (h5 : l+p+q+r ≤ j+k+m+n+o+s)
    (h6 : l+p ≤ j+k+m+n+o)
    (h7 : j ≤ h+i+k+l)
    (h8 : j+n ≤ h+i+k+l+m+o+p+q)
    (h9 : h ≤ f+g+i+j)
    (h10 : h+l ≤ f+g+i+j+k+m+n)
    (h11 : h+l+p+q+r ≤ f+g+i+j+k+m+n+o+s)
    (h12 : h+l+p ≤ f+g+i+j+k+m+n+o)
    (h13 : f ≤ d+e+g+h)
    (h14 : f+j ≤ d+e+g+h+i+k+l)
    (h15 : f+j+n ≤ d+e+g+h+i+k+l+m+o+p+q)
    (h16 : d ≤ b+c+e+f)
    (h17 : d+h ≤ b+c+e+f+g+i+j)
    (h18 : d+h+l ≤ b+c+e+f+g+i+j+k+m+n)
    (h19 : d+h+l+p+q+r ≤ b+c+e+f+g+i+j+k+m+n+o+s)
    (h20 : d+h+l+p ≤ b+c+e+f+g+i+j+k+m+n+o)
    (h21 : b ≤ a+c+d)
    (h22 : b+f ≤ a+c+d+e+g+h)
    (h23 : b+f+j ≤ a+c+d+e+g+h+i+k+l)
    (h24 : b+f+j+n ≤ a+c+d+e+g+h+i+k+l+m+o+p+q)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk1 b) c
    (Nat.zero_le _)
    (first_low (by omega))
  have s2 := step s1 (pk1 d) e
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (by omega)))
  have s3 := step s2 (pk1 f) g
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (by omega))))
  have s4 := step s3 (pk1 h) i
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have s5 := step s4 (pk1 j) k
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have s6 := step s5 (pk1 l) m
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))))
  have s7 := step s6 (pk1 n) o
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))))
  have s8 := step s7 (pk2 p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))))))
  have hs := finish s8
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout1111212 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : l ≤ m+n)
    (h1 : l+p+q+r ≤ m+n+o+s)
    (h2 : l+p ≤ m+n+o)
    (h3 : r ≤ s)
    (h4 : p+q+r ≤ n+o+s)
    (h5 : p ≤ n+o)
    (h6 : n ≤ k+l+m+o+p+q)
    (h7 : j+k+l ≤ h+i+m+n)
    (h8 : j+k+l+p+q+r ≤ h+i+m+n+o+s)
    (h9 : j+k+l+p ≤ h+i+m+n+o)
    (h10 : j ≤ h+i)
    (h11 : h ≤ f+g+i+j+k)
    (h12 : h+n ≤ f+g+i+j+k+l+m+o+p+q)
    (h13 : f ≤ d+e+g+h)
    (h14 : f+j+k+l ≤ d+e+g+h+i+m+n)
    (h15 : f+j+k+l+p+q+r ≤ d+e+g+h+i+m+n+o+s)
    (h16 : f+j+k+l+p ≤ d+e+g+h+i+m+n+o)
    (h17 : f+j ≤ d+e+g+h+i)
    (h18 : d ≤ b+c+e+f)
    (h19 : d+h ≤ b+c+e+f+g+i+j+k)
    (h20 : d+h+n ≤ b+c+e+f+g+i+j+k+l+m+o+p+q)
    (h21 : b ≤ a+c+d)
    (h22 : b+f ≤ a+c+d+e+g+h)
    (h23 : b+f+j+k+l ≤ a+c+d+e+g+h+i+m+n)
    (h24 : b+f+j+k+l+p+q+r ≤ a+c+d+e+g+h+i+m+n+o+s)
    (h25 : b+f+j+k+l+p ≤ a+c+d+e+g+h+i+m+n+o)
    (h26 : b+f+j ≤ a+c+d+e+g+h+i)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk1 b) c
    (Nat.zero_le _)
    (first_low (by omega))
  have s2 := step s1 (pk1 d) e
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (by omega)))
  have s3 := step s2 (pk1 f) g
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (by omega))))
  have s4 := step s3 (pk1 h) i
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have s5 := step s4 (pk2 j k l) m
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have s6 := step s5 (pk1 n) o
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))))
  have s7 := step s6 (pk2 p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))))
  have hs := finish s7
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout1112112 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : j ≤ k+l)
    (h1 : j+n ≤ k+l+m+o+p+q)
    (h2 : r ≤ s)
    (h3 : p+q+r ≤ n+o+s)
    (h4 : p ≤ n+o)
    (h5 : n ≤ l+m+o+p+q)
    (h6 : l ≤ i+j+k+m+n)
    (h7 : l+p+q+r ≤ i+j+k+m+n+o+s)
    (h8 : l+p ≤ i+j+k+m+n+o)
    (h9 : h+i+j ≤ f+g+k+l)
    (h10 : h+i+j+n ≤ f+g+k+l+m+o+p+q)
    (h11 : h ≤ f+g)
    (h12 : f ≤ d+e+g+h+i)
    (h13 : f+l ≤ d+e+g+h+i+j+k+m+n)
    (h14 : f+l+p+q+r ≤ d+e+g+h+i+j+k+m+n+o+s)
    (h15 : f+l+p ≤ d+e+g+h+i+j+k+m+n+o)
    (h16 : d ≤ b+c+e+f)
    (h17 : d+h+i+j ≤ b+c+e+f+g+k+l)
    (h18 : d+h+i+j+n ≤ b+c+e+f+g+k+l+m+o+p+q)
    (h19 : d+h ≤ b+c+e+f+g)
    (h20 : b ≤ a+c+d)
    (h21 : b+f ≤ a+c+d+e+g+h+i)
    (h22 : b+f+l ≤ a+c+d+e+g+h+i+j+k+m+n)
    (h23 : b+f+l+p+q+r ≤ a+c+d+e+g+h+i+j+k+m+n+o+s)
    (h24 : b+f+l+p ≤ a+c+d+e+g+h+i+j+k+m+n+o)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk1 b) c
    (Nat.zero_le _)
    (first_low (by omega))
  have s2 := step s1 (pk1 d) e
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (by omega)))
  have s3 := step s2 (pk1 f) g
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (by omega))))
  have s4 := step s3 (pk2 h i j) k
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have s5 := step s4 (pk1 l) m
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have s6 := step s5 (pk1 n) o
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))))
  have s7 := step s6 (pk2 p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))))
  have hs := finish s7
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout111312 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : k+l ≤ m+n)
    (h1 : k+l+p+q+r ≤ m+n+o+s)
    (h2 : k+l+p ≤ m+n+o)
    (h3 : r ≤ s)
    (h4 : p+q+r ≤ n+o+s)
    (h5 : p ≤ n+o)
    (h6 : n ≤ j+k+l+m+o+p+q)
    (h7 : h+i+j+k+l ≤ f+g+m+n)
    (h8 : h+i+j+k+l+p+q+r ≤ f+g+m+n+o+s)
    (h9 : h+i+j+k+l+p ≤ f+g+m+n+o)
    (h10 : h+i ≤ f+g)
    (h11 : f ≤ d+e+g+h+i+j)
    (h12 : f+n ≤ d+e+g+h+i+j+k+l+m+o+p+q)
    (h13 : d ≤ b+c+e+f)
    (h14 : d+h+i+j+k+l ≤ b+c+e+f+g+m+n)
    (h15 : d+h+i+j+k+l+p+q+r ≤ b+c+e+f+g+m+n+o+s)
    (h16 : d+h+i+j+k+l+p ≤ b+c+e+f+g+m+n+o)
    (h17 : d+h+i ≤ b+c+e+f+g)
    (h18 : b ≤ a+c+d)
    (h19 : b+f ≤ a+c+d+e+g+h+i+j)
    (h20 : b+f+n ≤ a+c+d+e+g+h+i+j+k+l+m+o+p+q)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk1 b) c
    (Nat.zero_le _)
    (first_low (by omega))
  have s2 := step s1 (pk1 d) e
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (by omega)))
  have s3 := step s2 (pk1 f) g
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (by omega))))
  have s4 := step s3 (pk3 h i j k l) m
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have s5 := step s4 (pk1 n) o
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have s6 := step s5 (pk2 p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))))
  have hs := finish s6
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout1121112 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : h ≤ i+j)
    (h1 : h+l ≤ i+j+k+m+n)
    (h2 : h+l+p+q+r ≤ i+j+k+m+n+o+s)
    (h3 : h+l+p ≤ i+j+k+m+n+o)
    (h4 : r ≤ s)
    (h5 : p+q+r ≤ n+o+s)
    (h6 : p ≤ n+o)
    (h7 : n ≤ l+m+o+p+q)
    (h8 : l ≤ j+k+m+n)
    (h9 : l+p+q+r ≤ j+k+m+n+o+s)
    (h10 : l+p ≤ j+k+m+n+o)
    (h11 : j ≤ g+h+i+k+l)
    (h12 : j+n ≤ g+h+i+k+l+m+o+p+q)
    (h13 : f+g+h ≤ d+e+i+j)
    (h14 : f+g+h+l ≤ d+e+i+j+k+m+n)
    (h15 : f+g+h+l+p+q+r ≤ d+e+i+j+k+m+n+o+s)
    (h16 : f+g+h+l+p ≤ d+e+i+j+k+m+n+o)
    (h17 : f ≤ d+e)
    (h18 : d ≤ b+c+e+f+g)
    (h19 : d+j ≤ b+c+e+f+g+h+i+k+l)
    (h20 : d+j+n ≤ b+c+e+f+g+h+i+k+l+m+o+p+q)
    (h21 : b ≤ a+c+d)
    (h22 : b+f+g+h ≤ a+c+d+e+i+j)
    (h23 : b+f+g+h+l ≤ a+c+d+e+i+j+k+m+n)
    (h24 : b+f+g+h+l+p+q+r ≤ a+c+d+e+i+j+k+m+n+o+s)
    (h25 : b+f+g+h+l+p ≤ a+c+d+e+i+j+k+m+n+o)
    (h26 : b+f ≤ a+c+d+e)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk1 b) c
    (Nat.zero_le _)
    (first_low (by omega))
  have s2 := step s1 (pk1 d) e
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (by omega)))
  have s3 := step s2 (pk2 f g h) i
    (first_high (high (by omega) (low (by omega) (by omega) (by omega))))
    (first_low (low (by omega) (by omega) (high (by omega) (by omega))))
  have s4 := step s3 (pk1 j) k
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have s5 := step s4 (pk1 l) m
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have s6 := step s5 (pk1 n) o
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))))
  have s7 := step s6 (pk2 p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))))
  have hs := finish s7
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout112212 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : h ≤ i+j+k)
    (h1 : h+n ≤ i+j+k+l+m+o+p+q)
    (h2 : l ≤ m+n)
    (h3 : l+p+q+r ≤ m+n+o+s)
    (h4 : l+p ≤ m+n+o)
    (h5 : r ≤ s)
    (h6 : p+q+r ≤ n+o+s)
    (h7 : p ≤ n+o)
    (h8 : n ≤ k+l+m+o+p+q)
    (h9 : j+k+l ≤ g+h+i+m+n)
    (h10 : j+k+l+p+q+r ≤ g+h+i+m+n+o+s)
    (h11 : j+k+l+p ≤ g+h+i+m+n+o)
    (h12 : j ≤ g+h+i)
    (h13 : f+g+h ≤ d+e+i+j+k)
    (h14 : f+g+h+n ≤ d+e+i+j+k+l+m+o+p+q)
    (h15 : f ≤ d+e)
    (h16 : d ≤ b+c+e+f+g)
    (h17 : d+j+k+l ≤ b+c+e+f+g+h+i+m+n)
    (h18 : d+j+k+l+p+q+r ≤ b+c+e+f+g+h+i+m+n+o+s)
    (h19 : d+j+k+l+p ≤ b+c+e+f+g+h+i+m+n+o)
    (h20 : d+j ≤ b+c+e+f+g+h+i)
    (h21 : b ≤ a+c+d)
    (h22 : b+f+g+h ≤ a+c+d+e+i+j+k)
    (h23 : b+f+g+h+n ≤ a+c+d+e+i+j+k+l+m+o+p+q)
    (h24 : b+f ≤ a+c+d+e)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk1 b) c
    (Nat.zero_le _)
    (first_low (by omega))
  have s2 := step s1 (pk1 d) e
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (by omega)))
  have s3 := step s2 (pk2 f g h) i
    (first_high (high (by omega) (low (by omega) (by omega) (by omega))))
    (first_low (low (by omega) (by omega) (high (by omega) (by omega))))
  have s4 := step s3 (pk2 j k l) m
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have s5 := step s4 (pk1 n) o
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have s6 := step s5 (pk2 p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))))
  have hs := finish s6
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout113112 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : i+j ≤ k+l)
    (h1 : i+j+n ≤ k+l+m+o+p+q)
    (h2 : r ≤ s)
    (h3 : p+q+r ≤ n+o+s)
    (h4 : p ≤ n+o)
    (h5 : n ≤ l+m+o+p+q)
    (h6 : l ≤ h+i+j+k+m+n)
    (h7 : l+p+q+r ≤ h+i+j+k+m+n+o+s)
    (h8 : l+p ≤ h+i+j+k+m+n+o)
    (h9 : f+g+h+i+j ≤ d+e+k+l)
    (h10 : f+g+h+i+j+n ≤ d+e+k+l+m+o+p+q)
    (h11 : f+g ≤ d+e)
    (h12 : d ≤ b+c+e+f+g+h)
    (h13 : d+l ≤ b+c+e+f+g+h+i+j+k+m+n)
    (h14 : d+l+p+q+r ≤ b+c+e+f+g+h+i+j+k+m+n+o+s)
    (h15 : d+l+p ≤ b+c+e+f+g+h+i+j+k+m+n+o)
    (h16 : b ≤ a+c+d)
    (h17 : b+f+g+h+i+j ≤ a+c+d+e+k+l)
    (h18 : b+f+g+h+i+j+n ≤ a+c+d+e+k+l+m+o+p+q)
    (h19 : b+f+g ≤ a+c+d+e)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk1 b) c
    (Nat.zero_le _)
    (first_low (by omega))
  have s2 := step s1 (pk1 d) e
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (by omega)))
  have s3 := step s2 (pk3 f g h i j) k
    (first_high (high (by omega) (low (by omega) (by omega) (by omega))))
    (first_low (low (by omega) (by omega) (high (by omega) (by omega))))
  have s4 := step s3 (pk1 l) m
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have s5 := step s4 (pk1 n) o
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have s6 := step s5 (pk2 p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))))
  have hs := finish s6
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout11412 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : j+k+l ≤ m+n)
    (h1 : j+k+l+p+q+r ≤ m+n+o+s)
    (h2 : j+k+l+p ≤ m+n+o)
    (h3 : r ≤ s)
    (h4 : p+q+r ≤ n+o+s)
    (h5 : p ≤ n+o)
    (h6 : n ≤ i+j+k+l+m+o+p+q)
    (h7 : f+g+h+i+j+k+l ≤ d+e+m+n)
    (h8 : f+g+h+i+j+k+l+p+q+r ≤ d+e+m+n+o+s)
    (h9 : f+g+h+i+j+k+l+p ≤ d+e+m+n+o)
    (h10 : f+g+h ≤ d+e)
    (h11 : d ≤ b+c+e+f+g+h+i)
    (h12 : d+n ≤ b+c+e+f+g+h+i+j+k+l+m+o+p+q)
    (h13 : b ≤ a+c+d)
    (h14 : b+f+g+h+i+j+k+l ≤ a+c+d+e+m+n)
    (h15 : b+f+g+h+i+j+k+l+p+q+r ≤ a+c+d+e+m+n+o+s)
    (h16 : b+f+g+h+i+j+k+l+p ≤ a+c+d+e+m+n+o)
    (h17 : b+f+g+h ≤ a+c+d+e)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk1 b) c
    (Nat.zero_le _)
    (first_low (by omega))
  have s2 := step s1 (pk1 d) e
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (by omega)))
  have s3 := step s2 (pk4 f g h i j k l) m
    (first_high (high (by omega) (low (by omega) (by omega) (by omega))))
    (first_low (low (by omega) (by omega) (high (by omega) (by omega))))
  have s4 := step s3 (pk1 n) o
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have s5 := step s4 (pk2 p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have hs := finish s5
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout1211112 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : f ≤ g+h)
    (h1 : f+j ≤ g+h+i+k+l)
    (h2 : f+j+n ≤ g+h+i+k+l+m+o+p+q)
    (h3 : r ≤ s)
    (h4 : p+q+r ≤ n+o+s)
    (h5 : p ≤ n+o)
    (h6 : n ≤ l+m+o+p+q)
    (h7 : l ≤ j+k+m+n)
    (h8 : l+p+q+r ≤ j+k+m+n+o+s)
    (h9 : l+p ≤ j+k+m+n+o)
    (h10 : j ≤ h+i+k+l)
    (h11 : j+n ≤ h+i+k+l+m+o+p+q)
    (h12 : h ≤ e+f+g+i+j)
    (h13 : h+l ≤ e+f+g+i+j+k+m+n)
    (h14 : h+l+p+q+r ≤ e+f+g+i+j+k+m+n+o+s)
    (h15 : h+l+p ≤ e+f+g+i+j+k+m+n+o)
    (h16 : d+e+f ≤ b+c+g+h)
    (h17 : d+e+f+j ≤ b+c+g+h+i+k+l)
    (h18 : d+e+f+j+n ≤ b+c+g+h+i+k+l+m+o+p+q)
    (h19 : d ≤ b+c)
    (h20 : b ≤ a+c+d+e)
    (h21 : b+h ≤ a+c+d+e+f+g+i+j)
    (h22 : b+h+l ≤ a+c+d+e+f+g+i+j+k+m+n)
    (h23 : b+h+l+p+q+r ≤ a+c+d+e+f+g+i+j+k+m+n+o+s)
    (h24 : b+h+l+p ≤ a+c+d+e+f+g+i+j+k+m+n+o)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk1 b) c
    (Nat.zero_le _)
    (first_low (by omega))
  have s2 := step s1 (pk2 d e f) g
    (first_high (high (by omega) (by omega)))
    (first_low (low (by omega) (by omega) (by omega)))
  have s3 := step s2 (pk1 h) i
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (by omega))))
  have s4 := step s3 (pk1 j) k
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have s5 := step s4 (pk1 l) m
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have s6 := step s5 (pk1 n) o
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))))
  have s7 := step s6 (pk2 p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))))
  have hs := finish s7
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout121212 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : f ≤ g+h)
    (h1 : f+j+k+l ≤ g+h+i+m+n)
    (h2 : f+j+k+l+p+q+r ≤ g+h+i+m+n+o+s)
    (h3 : f+j+k+l+p ≤ g+h+i+m+n+o)
    (h4 : f+j ≤ g+h+i)
    (h5 : l ≤ m+n)
    (h6 : l+p+q+r ≤ m+n+o+s)
    (h7 : l+p ≤ m+n+o)
    (h8 : r ≤ s)
    (h9 : p+q+r ≤ n+o+s)
    (h10 : p ≤ n+o)
    (h11 : n ≤ k+l+m+o+p+q)
    (h12 : j+k+l ≤ h+i+m+n)
    (h13 : j+k+l+p+q+r ≤ h+i+m+n+o+s)
    (h14 : j+k+l+p ≤ h+i+m+n+o)
    (h15 : j ≤ h+i)
    (h16 : h ≤ e+f+g+i+j+k)
    (h17 : h+n ≤ e+f+g+i+j+k+l+m+o+p+q)
    (h18 : d+e+f ≤ b+c+g+h)
    (h19 : d+e+f+j+k+l ≤ b+c+g+h+i+m+n)
    (h20 : d+e+f+j+k+l+p+q+r ≤ b+c+g+h+i+m+n+o+s)
    (h21 : d+e+f+j+k+l+p ≤ b+c+g+h+i+m+n+o)
    (h22 : d+e+f+j ≤ b+c+g+h+i)
    (h23 : d ≤ b+c)
    (h24 : b ≤ a+c+d+e)
    (h25 : b+h ≤ a+c+d+e+f+g+i+j+k)
    (h26 : b+h+n ≤ a+c+d+e+f+g+i+j+k+l+m+o+p+q)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk1 b) c
    (Nat.zero_le _)
    (first_low (by omega))
  have s2 := step s1 (pk2 d e f) g
    (first_high (high (by omega) (by omega)))
    (first_low (low (by omega) (by omega) (by omega)))
  have s3 := step s2 (pk1 h) i
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (by omega))))
  have s4 := step s3 (pk2 j k l) m
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have s5 := step s4 (pk1 n) o
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have s6 := step s5 (pk2 p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))))
  have hs := finish s6
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout122112 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : f ≤ g+h+i)
    (h1 : f+l ≤ g+h+i+j+k+m+n)
    (h2 : f+l+p+q+r ≤ g+h+i+j+k+m+n+o+s)
    (h3 : f+l+p ≤ g+h+i+j+k+m+n+o)
    (h4 : j ≤ k+l)
    (h5 : j+n ≤ k+l+m+o+p+q)
    (h6 : r ≤ s)
    (h7 : p+q+r ≤ n+o+s)
    (h8 : p ≤ n+o)
    (h9 : n ≤ l+m+o+p+q)
    (h10 : l ≤ i+j+k+m+n)
    (h11 : l+p+q+r ≤ i+j+k+m+n+o+s)
    (h12 : l+p ≤ i+j+k+m+n+o)
    (h13 : h+i+j ≤ e+f+g+k+l)
    (h14 : h+i+j+n ≤ e+f+g+k+l+m+o+p+q)
    (h15 : h ≤ e+f+g)
    (h16 : d+e+f ≤ b+c+g+h+i)
    (h17 : d+e+f+l ≤ b+c+g+h+i+j+k+m+n)
    (h18 : d+e+f+l+p+q+r ≤ b+c+g+h+i+j+k+m+n+o+s)
    (h19 : d+e+f+l+p ≤ b+c+g+h+i+j+k+m+n+o)
    (h20 : d ≤ b+c)
    (h21 : b ≤ a+c+d+e)
    (h22 : b+h+i+j ≤ a+c+d+e+f+g+k+l)
    (h23 : b+h+i+j+n ≤ a+c+d+e+f+g+k+l+m+o+p+q)
    (h24 : b+h ≤ a+c+d+e+f+g)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk1 b) c
    (Nat.zero_le _)
    (first_low (by omega))
  have s2 := step s1 (pk2 d e f) g
    (first_high (high (by omega) (by omega)))
    (first_low (low (by omega) (by omega) (by omega)))
  have s3 := step s2 (pk2 h i j) k
    (first_high (high (by omega) (low (by omega) (by omega) (by omega))))
    (first_low (low (by omega) (by omega) (high (by omega) (by omega))))
  have s4 := step s3 (pk1 l) m
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have s5 := step s4 (pk1 n) o
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have s6 := step s5 (pk2 p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))))
  have hs := finish s6
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout12312 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : f ≤ g+h+i+j)
    (h1 : f+n ≤ g+h+i+j+k+l+m+o+p+q)
    (h2 : k+l ≤ m+n)
    (h3 : k+l+p+q+r ≤ m+n+o+s)
    (h4 : k+l+p ≤ m+n+o)
    (h5 : r ≤ s)
    (h6 : p+q+r ≤ n+o+s)
    (h7 : p ≤ n+o)
    (h8 : n ≤ j+k+l+m+o+p+q)
    (h9 : h+i+j+k+l ≤ e+f+g+m+n)
    (h10 : h+i+j+k+l+p+q+r ≤ e+f+g+m+n+o+s)
    (h11 : h+i+j+k+l+p ≤ e+f+g+m+n+o)
    (h12 : h+i ≤ e+f+g)
    (h13 : d+e+f ≤ b+c+g+h+i+j)
    (h14 : d+e+f+n ≤ b+c+g+h+i+j+k+l+m+o+p+q)
    (h15 : d ≤ b+c)
    (h16 : b ≤ a+c+d+e)
    (h17 : b+h+i+j+k+l ≤ a+c+d+e+f+g+m+n)
    (h18 : b+h+i+j+k+l+p+q+r ≤ a+c+d+e+f+g+m+n+o+s)
    (h19 : b+h+i+j+k+l+p ≤ a+c+d+e+f+g+m+n+o)
    (h20 : b+h+i ≤ a+c+d+e+f+g)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk1 b) c
    (Nat.zero_le _)
    (first_low (by omega))
  have s2 := step s1 (pk2 d e f) g
    (first_high (high (by omega) (by omega)))
    (first_low (low (by omega) (by omega) (by omega)))
  have s3 := step s2 (pk3 h i j k l) m
    (first_high (high (by omega) (low (by omega) (by omega) (by omega))))
    (first_low (low (by omega) (by omega) (high (by omega) (by omega))))
  have s4 := step s3 (pk1 n) o
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have s5 := step s4 (pk2 p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have hs := finish s5
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout131112 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : g+h ≤ i+j)
    (h1 : g+h+l ≤ i+j+k+m+n)
    (h2 : g+h+l+p+q+r ≤ i+j+k+m+n+o+s)
    (h3 : g+h+l+p ≤ i+j+k+m+n+o)
    (h4 : r ≤ s)
    (h5 : p+q+r ≤ n+o+s)
    (h6 : p ≤ n+o)
    (h7 : n ≤ l+m+o+p+q)
    (h8 : l ≤ j+k+m+n)
    (h9 : l+p+q+r ≤ j+k+m+n+o+s)
    (h10 : l+p ≤ j+k+m+n+o)
    (h11 : j ≤ f+g+h+i+k+l)
    (h12 : j+n ≤ f+g+h+i+k+l+m+o+p+q)
    (h13 : d+e+f+g+h ≤ b+c+i+j)
    (h14 : d+e+f+g+h+l ≤ b+c+i+j+k+m+n)
    (h15 : d+e+f+g+h+l+p+q+r ≤ b+c+i+j+k+m+n+o+s)
    (h16 : d+e+f+g+h+l+p ≤ b+c+i+j+k+m+n+o)
    (h17 : d+e ≤ b+c)
    (h18 : b ≤ a+c+d+e+f)
    (h19 : b+j ≤ a+c+d+e+f+g+h+i+k+l)
    (h20 : b+j+n ≤ a+c+d+e+f+g+h+i+k+l+m+o+p+q)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk1 b) c
    (Nat.zero_le _)
    (first_low (by omega))
  have s2 := step s1 (pk3 d e f g h) i
    (first_high (high (by omega) (by omega)))
    (first_low (low (by omega) (by omega) (by omega)))
  have s3 := step s2 (pk1 j) k
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (by omega))))
  have s4 := step s3 (pk1 l) m
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have s5 := step s4 (pk1 n) o
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have s6 := step s5 (pk2 p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))))
  have hs := finish s6
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout13212 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : g+h ≤ i+j+k)
    (h1 : g+h+n ≤ i+j+k+l+m+o+p+q)
    (h2 : l ≤ m+n)
    (h3 : l+p+q+r ≤ m+n+o+s)
    (h4 : l+p ≤ m+n+o)
    (h5 : r ≤ s)
    (h6 : p+q+r ≤ n+o+s)
    (h7 : p ≤ n+o)
    (h8 : n ≤ k+l+m+o+p+q)
    (h9 : j+k+l ≤ f+g+h+i+m+n)
    (h10 : j+k+l+p+q+r ≤ f+g+h+i+m+n+o+s)
    (h11 : j+k+l+p ≤ f+g+h+i+m+n+o)
    (h12 : j ≤ f+g+h+i)
    (h13 : d+e+f+g+h ≤ b+c+i+j+k)
    (h14 : d+e+f+g+h+n ≤ b+c+i+j+k+l+m+o+p+q)
    (h15 : d+e ≤ b+c)
    (h16 : b ≤ a+c+d+e+f)
    (h17 : b+j+k+l ≤ a+c+d+e+f+g+h+i+m+n)
    (h18 : b+j+k+l+p+q+r ≤ a+c+d+e+f+g+h+i+m+n+o+s)
    (h19 : b+j+k+l+p ≤ a+c+d+e+f+g+h+i+m+n+o)
    (h20 : b+j ≤ a+c+d+e+f+g+h+i)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk1 b) c
    (Nat.zero_le _)
    (first_low (by omega))
  have s2 := step s1 (pk3 d e f g h) i
    (first_high (high (by omega) (by omega)))
    (first_low (low (by omega) (by omega) (by omega)))
  have s3 := step s2 (pk2 j k l) m
    (first_high (high (by omega) (low (by omega) (by omega) (by omega))))
    (first_low (low (by omega) (by omega) (high (by omega) (by omega))))
  have s4 := step s3 (pk1 n) o
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have s5 := step s4 (pk2 p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have hs := finish s5
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout14112 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : h+i+j ≤ k+l)
    (h1 : h+i+j+n ≤ k+l+m+o+p+q)
    (h2 : r ≤ s)
    (h3 : p+q+r ≤ n+o+s)
    (h4 : p ≤ n+o)
    (h5 : n ≤ l+m+o+p+q)
    (h6 : l ≤ g+h+i+j+k+m+n)
    (h7 : l+p+q+r ≤ g+h+i+j+k+m+n+o+s)
    (h8 : l+p ≤ g+h+i+j+k+m+n+o)
    (h9 : d+e+f+g+h+i+j ≤ b+c+k+l)
    (h10 : d+e+f+g+h+i+j+n ≤ b+c+k+l+m+o+p+q)
    (h11 : d+e+f ≤ b+c)
    (h12 : b ≤ a+c+d+e+f+g)
    (h13 : b+l ≤ a+c+d+e+f+g+h+i+j+k+m+n)
    (h14 : b+l+p+q+r ≤ a+c+d+e+f+g+h+i+j+k+m+n+o+s)
    (h15 : b+l+p ≤ a+c+d+e+f+g+h+i+j+k+m+n+o)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk1 b) c
    (Nat.zero_le _)
    (first_low (by omega))
  have s2 := step s1 (pk4 d e f g h i j) k
    (first_high (high (by omega) (by omega)))
    (first_low (low (by omega) (by omega) (by omega)))
  have s3 := step s2 (pk1 l) m
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (by omega))))
  have s4 := step s3 (pk1 n) o
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have s5 := step s4 (pk2 p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have hs := finish s5
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout1512 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : i+j+k+l ≤ m+n)
    (h1 : i+j+k+l+p+q+r ≤ m+n+o+s)
    (h2 : i+j+k+l+p ≤ m+n+o)
    (h3 : r ≤ s)
    (h4 : p+q+r ≤ n+o+s)
    (h5 : p ≤ n+o)
    (h6 : n ≤ h+i+j+k+l+m+o+p+q)
    (h7 : d+e+f+g+h+i+j+k+l ≤ b+c+m+n)
    (h8 : d+e+f+g+h+i+j+k+l+p+q+r ≤ b+c+m+n+o+s)
    (h9 : d+e+f+g+h+i+j+k+l+p ≤ b+c+m+n+o)
    (h10 : d+e+f+g ≤ b+c)
    (h11 : b ≤ a+c+d+e+f+g+h)
    (h12 : b+n ≤ a+c+d+e+f+g+h+i+j+k+l+m+o+p+q)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk1 b) c
    (Nat.zero_le _)
    (first_low (by omega))
  have s2 := step s1 (pk5 d e f g h i j k l) m
    (first_high (high (by omega) (by omega)))
    (first_low (low (by omega) (by omega) (by omega)))
  have s3 := step s2 (pk1 n) o
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (by omega))))
  have s4 := step s3 (pk2 p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have hs := finish s4
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout2111112 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : d ≤ e+f)
    (h1 : d+h ≤ e+f+g+i+j)
    (h2 : d+h+l ≤ e+f+g+i+j+k+m+n)
    (h3 : d+h+l+p+q+r ≤ e+f+g+i+j+k+m+n+o+s)
    (h4 : d+h+l+p ≤ e+f+g+i+j+k+m+n+o)
    (h5 : r ≤ s)
    (h6 : p+q+r ≤ n+o+s)
    (h7 : p ≤ n+o)
    (h8 : n ≤ l+m+o+p+q)
    (h9 : l ≤ j+k+m+n)
    (h10 : l+p+q+r ≤ j+k+m+n+o+s)
    (h11 : l+p ≤ j+k+m+n+o)
    (h12 : j ≤ h+i+k+l)
    (h13 : j+n ≤ h+i+k+l+m+o+p+q)
    (h14 : h ≤ f+g+i+j)
    (h15 : h+l ≤ f+g+i+j+k+m+n)
    (h16 : h+l+p+q+r ≤ f+g+i+j+k+m+n+o+s)
    (h17 : h+l+p ≤ f+g+i+j+k+m+n+o)
    (h18 : f ≤ c+d+e+g+h)
    (h19 : f+j ≤ c+d+e+g+h+i+k+l)
    (h20 : f+j+n ≤ c+d+e+g+h+i+k+l+m+o+p+q)
    (h21 : b+c+d ≤ a+e+f)
    (h22 : b+c+d+h ≤ a+e+f+g+i+j)
    (h23 : b+c+d+h+l ≤ a+e+f+g+i+j+k+m+n)
    (h24 : b+c+d+h+l+p+q+r ≤ a+e+f+g+i+j+k+m+n+o+s)
    (h25 : b+c+d+h+l+p ≤ a+e+f+g+i+j+k+m+n+o)
    (h26 : b ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk2 b c d) e
    (first_high (by omega))
    (first_low (by omega))
  have s2 := step s1 (pk1 f) g
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (by omega)))
  have s3 := step s2 (pk1 h) i
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (by omega))))
  have s4 := step s3 (pk1 j) k
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have s5 := step s4 (pk1 l) m
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have s6 := step s5 (pk1 n) o
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))))
  have s7 := step s6 (pk2 p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))))
  have hs := finish s7
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout211212 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : d ≤ e+f)
    (h1 : d+h ≤ e+f+g+i+j+k)
    (h2 : d+h+n ≤ e+f+g+i+j+k+l+m+o+p+q)
    (h3 : l ≤ m+n)
    (h4 : l+p+q+r ≤ m+n+o+s)
    (h5 : l+p ≤ m+n+o)
    (h6 : r ≤ s)
    (h7 : p+q+r ≤ n+o+s)
    (h8 : p ≤ n+o)
    (h9 : n ≤ k+l+m+o+p+q)
    (h10 : j+k+l ≤ h+i+m+n)
    (h11 : j+k+l+p+q+r ≤ h+i+m+n+o+s)
    (h12 : j+k+l+p ≤ h+i+m+n+o)
    (h13 : j ≤ h+i)
    (h14 : h ≤ f+g+i+j+k)
    (h15 : h+n ≤ f+g+i+j+k+l+m+o+p+q)
    (h16 : f ≤ c+d+e+g+h)
    (h17 : f+j+k+l ≤ c+d+e+g+h+i+m+n)
    (h18 : f+j+k+l+p+q+r ≤ c+d+e+g+h+i+m+n+o+s)
    (h19 : f+j+k+l+p ≤ c+d+e+g+h+i+m+n+o)
    (h20 : f+j ≤ c+d+e+g+h+i)
    (h21 : b+c+d ≤ a+e+f)
    (h22 : b+c+d+h ≤ a+e+f+g+i+j+k)
    (h23 : b+c+d+h+n ≤ a+e+f+g+i+j+k+l+m+o+p+q)
    (h24 : b ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk2 b c d) e
    (first_high (by omega))
    (first_low (by omega))
  have s2 := step s1 (pk1 f) g
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (by omega)))
  have s3 := step s2 (pk1 h) i
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (by omega))))
  have s4 := step s3 (pk2 j k l) m
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have s5 := step s4 (pk1 n) o
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have s6 := step s5 (pk2 p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))))
  have hs := finish s6
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout212112 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : d ≤ e+f)
    (h1 : d+h+i+j ≤ e+f+g+k+l)
    (h2 : d+h+i+j+n ≤ e+f+g+k+l+m+o+p+q)
    (h3 : d+h ≤ e+f+g)
    (h4 : j ≤ k+l)
    (h5 : j+n ≤ k+l+m+o+p+q)
    (h6 : r ≤ s)
    (h7 : p+q+r ≤ n+o+s)
    (h8 : p ≤ n+o)
    (h9 : n ≤ l+m+o+p+q)
    (h10 : l ≤ i+j+k+m+n)
    (h11 : l+p+q+r ≤ i+j+k+m+n+o+s)
    (h12 : l+p ≤ i+j+k+m+n+o)
    (h13 : h+i+j ≤ f+g+k+l)
    (h14 : h+i+j+n ≤ f+g+k+l+m+o+p+q)
    (h15 : h ≤ f+g)
    (h16 : f ≤ c+d+e+g+h+i)
    (h17 : f+l ≤ c+d+e+g+h+i+j+k+m+n)
    (h18 : f+l+p+q+r ≤ c+d+e+g+h+i+j+k+m+n+o+s)
    (h19 : f+l+p ≤ c+d+e+g+h+i+j+k+m+n+o)
    (h20 : b+c+d ≤ a+e+f)
    (h21 : b+c+d+h+i+j ≤ a+e+f+g+k+l)
    (h22 : b+c+d+h+i+j+n ≤ a+e+f+g+k+l+m+o+p+q)
    (h23 : b+c+d+h ≤ a+e+f+g)
    (h24 : b ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk2 b c d) e
    (first_high (by omega))
    (first_low (by omega))
  have s2 := step s1 (pk1 f) g
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (by omega)))
  have s3 := step s2 (pk2 h i j) k
    (first_high (high (by omega) (low (by omega) (by omega) (by omega))))
    (first_low (low (by omega) (by omega) (high (by omega) (by omega))))
  have s4 := step s3 (pk1 l) m
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have s5 := step s4 (pk1 n) o
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have s6 := step s5 (pk2 p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))))
  have hs := finish s6
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout21312 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : d ≤ e+f)
    (h1 : d+h+i+j+k+l ≤ e+f+g+m+n)
    (h2 : d+h+i+j+k+l+p+q+r ≤ e+f+g+m+n+o+s)
    (h3 : d+h+i+j+k+l+p ≤ e+f+g+m+n+o)
    (h4 : d+h+i ≤ e+f+g)
    (h5 : k+l ≤ m+n)
    (h6 : k+l+p+q+r ≤ m+n+o+s)
    (h7 : k+l+p ≤ m+n+o)
    (h8 : r ≤ s)
    (h9 : p+q+r ≤ n+o+s)
    (h10 : p ≤ n+o)
    (h11 : n ≤ j+k+l+m+o+p+q)
    (h12 : h+i+j+k+l ≤ f+g+m+n)
    (h13 : h+i+j+k+l+p+q+r ≤ f+g+m+n+o+s)
    (h14 : h+i+j+k+l+p ≤ f+g+m+n+o)
    (h15 : h+i ≤ f+g)
    (h16 : f ≤ c+d+e+g+h+i+j)
    (h17 : f+n ≤ c+d+e+g+h+i+j+k+l+m+o+p+q)
    (h18 : b+c+d ≤ a+e+f)
    (h19 : b+c+d+h+i+j+k+l ≤ a+e+f+g+m+n)
    (h20 : b+c+d+h+i+j+k+l+p+q+r ≤ a+e+f+g+m+n+o+s)
    (h21 : b+c+d+h+i+j+k+l+p ≤ a+e+f+g+m+n+o)
    (h22 : b+c+d+h+i ≤ a+e+f+g)
    (h23 : b ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk2 b c d) e
    (first_high (by omega))
    (first_low (by omega))
  have s2 := step s1 (pk1 f) g
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (by omega)))
  have s3 := step s2 (pk3 h i j k l) m
    (first_high (high (by omega) (low (by omega) (by omega) (by omega))))
    (first_low (low (by omega) (by omega) (high (by omega) (by omega))))
  have s4 := step s3 (pk1 n) o
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have s5 := step s4 (pk2 p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have hs := finish s5
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout221112 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : d ≤ e+f+g)
    (h1 : d+j ≤ e+f+g+h+i+k+l)
    (h2 : d+j+n ≤ e+f+g+h+i+k+l+m+o+p+q)
    (h3 : h ≤ i+j)
    (h4 : h+l ≤ i+j+k+m+n)
    (h5 : h+l+p+q+r ≤ i+j+k+m+n+o+s)
    (h6 : h+l+p ≤ i+j+k+m+n+o)
    (h7 : r ≤ s)
    (h8 : p+q+r ≤ n+o+s)
    (h9 : p ≤ n+o)
    (h10 : n ≤ l+m+o+p+q)
    (h11 : l ≤ j+k+m+n)
    (h12 : l+p+q+r ≤ j+k+m+n+o+s)
    (h13 : l+p ≤ j+k+m+n+o)
    (h14 : j ≤ g+h+i+k+l)
    (h15 : j+n ≤ g+h+i+k+l+m+o+p+q)
    (h16 : f+g+h ≤ c+d+e+i+j)
    (h17 : f+g+h+l ≤ c+d+e+i+j+k+m+n)
    (h18 : f+g+h+l+p+q+r ≤ c+d+e+i+j+k+m+n+o+s)
    (h19 : f+g+h+l+p ≤ c+d+e+i+j+k+m+n+o)
    (h20 : f ≤ c+d+e)
    (h21 : b+c+d ≤ a+e+f+g)
    (h22 : b+c+d+j ≤ a+e+f+g+h+i+k+l)
    (h23 : b+c+d+j+n ≤ a+e+f+g+h+i+k+l+m+o+p+q)
    (h24 : b ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk2 b c d) e
    (first_high (by omega))
    (first_low (by omega))
  have s2 := step s1 (pk2 f g h) i
    (first_high (high (by omega) (by omega)))
    (first_low (low (by omega) (by omega) (by omega)))
  have s3 := step s2 (pk1 j) k
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (by omega))))
  have s4 := step s3 (pk1 l) m
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have s5 := step s4 (pk1 n) o
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have s6 := step s5 (pk2 p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))))
  have hs := finish s6
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout22212 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : d ≤ e+f+g)
    (h1 : d+j+k+l ≤ e+f+g+h+i+m+n)
    (h2 : d+j+k+l+p+q+r ≤ e+f+g+h+i+m+n+o+s)
    (h3 : d+j+k+l+p ≤ e+f+g+h+i+m+n+o)
    (h4 : d+j ≤ e+f+g+h+i)
    (h5 : h ≤ i+j+k)
    (h6 : h+n ≤ i+j+k+l+m+o+p+q)
    (h7 : l ≤ m+n)
    (h8 : l+p+q+r ≤ m+n+o+s)
    (h9 : l+p ≤ m+n+o)
    (h10 : r ≤ s)
    (h11 : p+q+r ≤ n+o+s)
    (h12 : p ≤ n+o)
    (h13 : n ≤ k+l+m+o+p+q)
    (h14 : j+k+l ≤ g+h+i+m+n)
    (h15 : j+k+l+p+q+r ≤ g+h+i+m+n+o+s)
    (h16 : j+k+l+p ≤ g+h+i+m+n+o)
    (h17 : j ≤ g+h+i)
    (h18 : f+g+h ≤ c+d+e+i+j+k)
    (h19 : f+g+h+n ≤ c+d+e+i+j+k+l+m+o+p+q)
    (h20 : f ≤ c+d+e)
    (h21 : b+c+d ≤ a+e+f+g)
    (h22 : b+c+d+j+k+l ≤ a+e+f+g+h+i+m+n)
    (h23 : b+c+d+j+k+l+p+q+r ≤ a+e+f+g+h+i+m+n+o+s)
    (h24 : b+c+d+j+k+l+p ≤ a+e+f+g+h+i+m+n+o)
    (h25 : b+c+d+j ≤ a+e+f+g+h+i)
    (h26 : b ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk2 b c d) e
    (first_high (by omega))
    (first_low (by omega))
  have s2 := step s1 (pk2 f g h) i
    (first_high (high (by omega) (by omega)))
    (first_low (low (by omega) (by omega) (by omega)))
  have s3 := step s2 (pk2 j k l) m
    (first_high (high (by omega) (low (by omega) (by omega) (by omega))))
    (first_low (low (by omega) (by omega) (high (by omega) (by omega))))
  have s4 := step s3 (pk1 n) o
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have s5 := step s4 (pk2 p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have hs := finish s5
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout23112 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : d ≤ e+f+g+h)
    (h1 : d+l ≤ e+f+g+h+i+j+k+m+n)
    (h2 : d+l+p+q+r ≤ e+f+g+h+i+j+k+m+n+o+s)
    (h3 : d+l+p ≤ e+f+g+h+i+j+k+m+n+o)
    (h4 : i+j ≤ k+l)
    (h5 : i+j+n ≤ k+l+m+o+p+q)
    (h6 : r ≤ s)
    (h7 : p+q+r ≤ n+o+s)
    (h8 : p ≤ n+o)
    (h9 : n ≤ l+m+o+p+q)
    (h10 : l ≤ h+i+j+k+m+n)
    (h11 : l+p+q+r ≤ h+i+j+k+m+n+o+s)
    (h12 : l+p ≤ h+i+j+k+m+n+o)
    (h13 : f+g+h+i+j ≤ c+d+e+k+l)
    (h14 : f+g+h+i+j+n ≤ c+d+e+k+l+m+o+p+q)
    (h15 : f+g ≤ c+d+e)
    (h16 : b+c+d ≤ a+e+f+g+h)
    (h17 : b+c+d+l ≤ a+e+f+g+h+i+j+k+m+n)
    (h18 : b+c+d+l+p+q+r ≤ a+e+f+g+h+i+j+k+m+n+o+s)
    (h19 : b+c+d+l+p ≤ a+e+f+g+h+i+j+k+m+n+o)
    (h20 : b ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk2 b c d) e
    (first_high (by omega))
    (first_low (by omega))
  have s2 := step s1 (pk3 f g h i j) k
    (first_high (high (by omega) (by omega)))
    (first_low (low (by omega) (by omega) (by omega)))
  have s3 := step s2 (pk1 l) m
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (by omega))))
  have s4 := step s3 (pk1 n) o
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have s5 := step s4 (pk2 p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have hs := finish s5
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout2412 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : d ≤ e+f+g+h+i)
    (h1 : d+n ≤ e+f+g+h+i+j+k+l+m+o+p+q)
    (h2 : j+k+l ≤ m+n)
    (h3 : j+k+l+p+q+r ≤ m+n+o+s)
    (h4 : j+k+l+p ≤ m+n+o)
    (h5 : r ≤ s)
    (h6 : p+q+r ≤ n+o+s)
    (h7 : p ≤ n+o)
    (h8 : n ≤ i+j+k+l+m+o+p+q)
    (h9 : f+g+h+i+j+k+l ≤ c+d+e+m+n)
    (h10 : f+g+h+i+j+k+l+p+q+r ≤ c+d+e+m+n+o+s)
    (h11 : f+g+h+i+j+k+l+p ≤ c+d+e+m+n+o)
    (h12 : f+g+h ≤ c+d+e)
    (h13 : b+c+d ≤ a+e+f+g+h+i)
    (h14 : b+c+d+n ≤ a+e+f+g+h+i+j+k+l+m+o+p+q)
    (h15 : b ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk2 b c d) e
    (first_high (by omega))
    (first_low (by omega))
  have s2 := step s1 (pk4 f g h i j k l) m
    (first_high (high (by omega) (by omega)))
    (first_low (low (by omega) (by omega) (by omega)))
  have s3 := step s2 (pk1 n) o
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (by omega))))
  have s4 := step s3 (pk2 p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have hs := finish s4
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout311112 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : e+f ≤ g+h)
    (h1 : e+f+j ≤ g+h+i+k+l)
    (h2 : e+f+j+n ≤ g+h+i+k+l+m+o+p+q)
    (h3 : r ≤ s)
    (h4 : p+q+r ≤ n+o+s)
    (h5 : p ≤ n+o)
    (h6 : n ≤ l+m+o+p+q)
    (h7 : l ≤ j+k+m+n)
    (h8 : l+p+q+r ≤ j+k+m+n+o+s)
    (h9 : l+p ≤ j+k+m+n+o)
    (h10 : j ≤ h+i+k+l)
    (h11 : j+n ≤ h+i+k+l+m+o+p+q)
    (h12 : h ≤ d+e+f+g+i+j)
    (h13 : h+l ≤ d+e+f+g+i+j+k+m+n)
    (h14 : h+l+p+q+r ≤ d+e+f+g+i+j+k+m+n+o+s)
    (h15 : h+l+p ≤ d+e+f+g+i+j+k+m+n+o)
    (h16 : b+c+d+e+f ≤ a+g+h)
    (h17 : b+c+d+e+f+j ≤ a+g+h+i+k+l)
    (h18 : b+c+d+e+f+j+n ≤ a+g+h+i+k+l+m+o+p+q)
    (h19 : b+c ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk3 b c d e f) g
    (first_high (by omega))
    (first_low (by omega))
  have s2 := step s1 (pk1 h) i
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (by omega)))
  have s3 := step s2 (pk1 j) k
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (by omega))))
  have s4 := step s3 (pk1 l) m
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have s5 := step s4 (pk1 n) o
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have s6 := step s5 (pk2 p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))))
  have hs := finish s6
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout31212 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : e+f ≤ g+h)
    (h1 : e+f+j+k+l ≤ g+h+i+m+n)
    (h2 : e+f+j+k+l+p+q+r ≤ g+h+i+m+n+o+s)
    (h3 : e+f+j+k+l+p ≤ g+h+i+m+n+o)
    (h4 : e+f+j ≤ g+h+i)
    (h5 : l ≤ m+n)
    (h6 : l+p+q+r ≤ m+n+o+s)
    (h7 : l+p ≤ m+n+o)
    (h8 : r ≤ s)
    (h9 : p+q+r ≤ n+o+s)
    (h10 : p ≤ n+o)
    (h11 : n ≤ k+l+m+o+p+q)
    (h12 : j+k+l ≤ h+i+m+n)
    (h13 : j+k+l+p+q+r ≤ h+i+m+n+o+s)
    (h14 : j+k+l+p ≤ h+i+m+n+o)
    (h15 : j ≤ h+i)
    (h16 : h ≤ d+e+f+g+i+j+k)
    (h17 : h+n ≤ d+e+f+g+i+j+k+l+m+o+p+q)
    (h18 : b+c+d+e+f ≤ a+g+h)
    (h19 : b+c+d+e+f+j+k+l ≤ a+g+h+i+m+n)
    (h20 : b+c+d+e+f+j+k+l+p+q+r ≤ a+g+h+i+m+n+o+s)
    (h21 : b+c+d+e+f+j+k+l+p ≤ a+g+h+i+m+n+o)
    (h22 : b+c+d+e+f+j ≤ a+g+h+i)
    (h23 : b+c ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk3 b c d e f) g
    (first_high (by omega))
    (first_low (by omega))
  have s2 := step s1 (pk1 h) i
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (by omega)))
  have s3 := step s2 (pk2 j k l) m
    (first_high (high (by omega) (low (by omega) (by omega) (by omega))))
    (first_low (low (by omega) (by omega) (high (by omega) (by omega))))
  have s4 := step s3 (pk1 n) o
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have s5 := step s4 (pk2 p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have hs := finish s5
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout32112 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : e+f ≤ g+h+i)
    (h1 : e+f+l ≤ g+h+i+j+k+m+n)
    (h2 : e+f+l+p+q+r ≤ g+h+i+j+k+m+n+o+s)
    (h3 : e+f+l+p ≤ g+h+i+j+k+m+n+o)
    (h4 : j ≤ k+l)
    (h5 : j+n ≤ k+l+m+o+p+q)
    (h6 : r ≤ s)
    (h7 : p+q+r ≤ n+o+s)
    (h8 : p ≤ n+o)
    (h9 : n ≤ l+m+o+p+q)
    (h10 : l ≤ i+j+k+m+n)
    (h11 : l+p+q+r ≤ i+j+k+m+n+o+s)
    (h12 : l+p ≤ i+j+k+m+n+o)
    (h13 : h+i+j ≤ d+e+f+g+k+l)
    (h14 : h+i+j+n ≤ d+e+f+g+k+l+m+o+p+q)
    (h15 : h ≤ d+e+f+g)
    (h16 : b+c+d+e+f ≤ a+g+h+i)
    (h17 : b+c+d+e+f+l ≤ a+g+h+i+j+k+m+n)
    (h18 : b+c+d+e+f+l+p+q+r ≤ a+g+h+i+j+k+m+n+o+s)
    (h19 : b+c+d+e+f+l+p ≤ a+g+h+i+j+k+m+n+o)
    (h20 : b+c ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk3 b c d e f) g
    (first_high (by omega))
    (first_low (by omega))
  have s2 := step s1 (pk2 h i j) k
    (first_high (high (by omega) (by omega)))
    (first_low (low (by omega) (by omega) (by omega)))
  have s3 := step s2 (pk1 l) m
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (by omega))))
  have s4 := step s3 (pk1 n) o
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have s5 := step s4 (pk2 p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have hs := finish s5
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout3312 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : e+f ≤ g+h+i+j)
    (h1 : e+f+n ≤ g+h+i+j+k+l+m+o+p+q)
    (h2 : k+l ≤ m+n)
    (h3 : k+l+p+q+r ≤ m+n+o+s)
    (h4 : k+l+p ≤ m+n+o)
    (h5 : r ≤ s)
    (h6 : p+q+r ≤ n+o+s)
    (h7 : p ≤ n+o)
    (h8 : n ≤ j+k+l+m+o+p+q)
    (h9 : h+i+j+k+l ≤ d+e+f+g+m+n)
    (h10 : h+i+j+k+l+p+q+r ≤ d+e+f+g+m+n+o+s)
    (h11 : h+i+j+k+l+p ≤ d+e+f+g+m+n+o)
    (h12 : h+i ≤ d+e+f+g)
    (h13 : b+c+d+e+f ≤ a+g+h+i+j)
    (h14 : b+c+d+e+f+n ≤ a+g+h+i+j+k+l+m+o+p+q)
    (h15 : b+c ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk3 b c d e f) g
    (first_high (by omega))
    (first_low (by omega))
  have s2 := step s1 (pk3 h i j k l) m
    (first_high (high (by omega) (by omega)))
    (first_low (low (by omega) (by omega) (by omega)))
  have s3 := step s2 (pk1 n) o
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (by omega))))
  have s4 := step s3 (pk2 p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have hs := finish s4
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout41112 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : f+g+h ≤ i+j)
    (h1 : f+g+h+l ≤ i+j+k+m+n)
    (h2 : f+g+h+l+p+q+r ≤ i+j+k+m+n+o+s)
    (h3 : f+g+h+l+p ≤ i+j+k+m+n+o)
    (h4 : r ≤ s)
    (h5 : p+q+r ≤ n+o+s)
    (h6 : p ≤ n+o)
    (h7 : n ≤ l+m+o+p+q)
    (h8 : l ≤ j+k+m+n)
    (h9 : l+p+q+r ≤ j+k+m+n+o+s)
    (h10 : l+p ≤ j+k+m+n+o)
    (h11 : j ≤ e+f+g+h+i+k+l)
    (h12 : j+n ≤ e+f+g+h+i+k+l+m+o+p+q)
    (h13 : b+c+d+e+f+g+h ≤ a+i+j)
    (h14 : b+c+d+e+f+g+h+l ≤ a+i+j+k+m+n)
    (h15 : b+c+d+e+f+g+h+l+p+q+r ≤ a+i+j+k+m+n+o+s)
    (h16 : b+c+d+e+f+g+h+l+p ≤ a+i+j+k+m+n+o)
    (h17 : b+c+d ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk4 b c d e f g h) i
    (first_high (by omega))
    (first_low (by omega))
  have s2 := step s1 (pk1 j) k
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (by omega)))
  have s3 := step s2 (pk1 l) m
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (by omega))))
  have s4 := step s3 (pk1 n) o
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have s5 := step s4 (pk2 p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have hs := finish s5
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout4212 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : f+g+h ≤ i+j+k)
    (h1 : f+g+h+n ≤ i+j+k+l+m+o+p+q)
    (h2 : l ≤ m+n)
    (h3 : l+p+q+r ≤ m+n+o+s)
    (h4 : l+p ≤ m+n+o)
    (h5 : r ≤ s)
    (h6 : p+q+r ≤ n+o+s)
    (h7 : p ≤ n+o)
    (h8 : n ≤ k+l+m+o+p+q)
    (h9 : j+k+l ≤ e+f+g+h+i+m+n)
    (h10 : j+k+l+p+q+r ≤ e+f+g+h+i+m+n+o+s)
    (h11 : j+k+l+p ≤ e+f+g+h+i+m+n+o)
    (h12 : j ≤ e+f+g+h+i)
    (h13 : b+c+d+e+f+g+h ≤ a+i+j+k)
    (h14 : b+c+d+e+f+g+h+n ≤ a+i+j+k+l+m+o+p+q)
    (h15 : b+c+d ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk4 b c d e f g h) i
    (first_high (by omega))
    (first_low (by omega))
  have s2 := step s1 (pk2 j k l) m
    (first_high (high (by omega) (by omega)))
    (first_low (low (by omega) (by omega) (by omega)))
  have s3 := step s2 (pk1 n) o
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (by omega))))
  have s4 := step s3 (pk2 p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have hs := finish s4
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout5112 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : g+h+i+j ≤ k+l)
    (h1 : g+h+i+j+n ≤ k+l+m+o+p+q)
    (h2 : r ≤ s)
    (h3 : p+q+r ≤ n+o+s)
    (h4 : p ≤ n+o)
    (h5 : n ≤ l+m+o+p+q)
    (h6 : l ≤ f+g+h+i+j+k+m+n)
    (h7 : l+p+q+r ≤ f+g+h+i+j+k+m+n+o+s)
    (h8 : l+p ≤ f+g+h+i+j+k+m+n+o)
    (h9 : b+c+d+e+f+g+h+i+j ≤ a+k+l)
    (h10 : b+c+d+e+f+g+h+i+j+n ≤ a+k+l+m+o+p+q)
    (h11 : b+c+d+e ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk5 b c d e f g h i j) k
    (first_high (by omega))
    (first_low (by omega))
  have s2 := step s1 (pk1 l) m
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (by omega)))
  have s3 := step s2 (pk1 n) o
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (by omega))))
  have s4 := step s3 (pk2 p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have hs := finish s4
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout612 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : h+i+j+k+l ≤ m+n)
    (h1 : h+i+j+k+l+p+q+r ≤ m+n+o+s)
    (h2 : h+i+j+k+l+p ≤ m+n+o)
    (h3 : r ≤ s)
    (h4 : p+q+r ≤ n+o+s)
    (h5 : p ≤ n+o)
    (h6 : n ≤ g+h+i+j+k+l+m+o+p+q)
    (h7 : b+c+d+e+f+g+h+i+j+k+l ≤ a+m+n)
    (h8 : b+c+d+e+f+g+h+i+j+k+l+p+q+r ≤ a+m+n+o+s)
    (h9 : b+c+d+e+f+g+h+i+j+k+l+p ≤ a+m+n+o)
    (h10 : b+c+d+e+f ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk6 b c d e f g h i j k l) m
    (first_high (by omega))
    (first_low (by omega))
  have s2 := step s1 (pk1 n) o
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (by omega)))
  have s3 := step s2 (pk2 p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (by omega))))
    (first_low (low (by omega) (by omega) (high (by omega) (by omega))))
  have hs := finish s3
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

end HalfZero.Strips.Eighteen
