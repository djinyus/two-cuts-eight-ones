import NewPackets

namespace HalfZero.Strips.Eighteen

set_option maxHeartbeats 6000000 in
lemma layout311 (a b c d e f g h i j k : ℕ)
    (h0 : e+f ≤ g+h)
    (h1 : e+f+j ≤ g+h+i+k)
    (h2 : j ≤ h+i+k)
    (h3 : h ≤ d+e+f+g+i+j)
    (h4 : b+c+d+e+f ≤ a+g+h)
    (h5 : b+c+d+e+f+j ≤ a+g+h+i+k)
    (h6 : b+c ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k]) := by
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
  have hs := finish s3
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout1122 (a b c d e f g h i j k l m : ℕ)
    (h0 : h ≤ i+j+k)
    (h1 : l ≤ m)
    (h2 : j+k+l ≤ g+h+i+m)
    (h3 : j ≤ g+h+i)
    (h4 : f+g+h ≤ d+e+i+j+k)
    (h5 : f ≤ d+e)
    (h6 : d ≤ b+c+e+f+g)
    (h7 : d+j+k+l ≤ b+c+e+f+g+h+i+m)
    (h8 : d+j ≤ b+c+e+f+g+h+i)
    (h9 : b ≤ a+c+d)
    (h10 : b+f+g+h ≤ a+c+d+e+i+j+k)
    (h11 : b+f ≤ a+c+d+e)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m]) := by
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
  have hs := finish s4
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout132 (a b c d e f g h i j k l m : ℕ)
    (h0 : g+h ≤ i+j+k)
    (h1 : l ≤ m)
    (h2 : j+k+l ≤ f+g+h+i+m)
    (h3 : j ≤ f+g+h+i)
    (h4 : d+e+f+g+h ≤ b+c+i+j+k)
    (h5 : d+e ≤ b+c)
    (h6 : b ≤ a+c+d+e+f)
    (h7 : b+j+k+l ≤ a+c+d+e+f+g+h+i+m)
    (h8 : b+j ≤ a+c+d+e+f+g+h+i)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m]) := by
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
  have hs := finish s3
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout222 (a b c d e f g h i j k l m : ℕ)
    (h0 : d ≤ e+f+g)
    (h1 : d+j+k+l ≤ e+f+g+h+i+m)
    (h2 : d+j ≤ e+f+g+h+i)
    (h3 : h ≤ i+j+k)
    (h4 : l ≤ m)
    (h5 : j+k+l ≤ g+h+i+m)
    (h6 : j ≤ g+h+i)
    (h7 : f+g+h ≤ c+d+e+i+j+k)
    (h8 : f ≤ c+d+e)
    (h9 : b+c+d ≤ a+e+f+g)
    (h10 : b+c+d+j+k+l ≤ a+e+f+g+h+i+m)
    (h11 : b+c+d+j ≤ a+e+f+g+h+i)
    (h12 : b ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m]) := by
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
  have hs := finish s3
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout51 (a b c d e f g h i j k l m : ℕ)
    (h0 : g+h+i+j ≤ k+l)
    (h1 : l ≤ f+g+h+i+j+k+m)
    (h2 : b+c+d+e+f+g+h+i+j ≤ a+k+l)
    (h3 : b+c+d+e ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk5 b c d e f g h i j) k
    (first_high (by omega))
    (first_low (by omega))
  have s2 := step s1 (pk1 l) m
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (by omega)))
  have hs := finish s2
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (by omega)))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout11212 (a b c d e f g h i j k l m n o : ℕ)
    (h0 : h ≤ i+j)
    (h1 : h+l+m+n ≤ i+j+k+o)
    (h2 : h+l ≤ i+j+k)
    (h3 : n ≤ o)
    (h4 : l+m+n ≤ j+k+o)
    (h5 : l ≤ j+k)
    (h6 : j ≤ g+h+i+k+l+m)
    (h7 : f+g+h ≤ d+e+i+j)
    (h8 : f+g+h+l+m+n ≤ d+e+i+j+k+o)
    (h9 : f+g+h+l ≤ d+e+i+j+k)
    (h10 : f ≤ d+e)
    (h11 : d ≤ b+c+e+f+g)
    (h12 : d+j ≤ b+c+e+f+g+h+i+k+l+m)
    (h13 : b ≤ a+c+d)
    (h14 : b+f+g+h ≤ a+c+d+e+i+j)
    (h15 : b+f+g+h+l+m+n ≤ a+c+d+e+i+j+k+o)
    (h16 : b+f+g+h+l ≤ a+c+d+e+i+j+k)
    (h17 : b+f ≤ a+c+d+e)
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
  have s4 := step s3 (pk1 j) k
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have s5 := step s4 (pk2 l m n) o
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have hs := finish s5
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout12112 (a b c d e f g h i j k l m n o : ℕ)
    (h0 : f ≤ g+h)
    (h1 : f+j ≤ g+h+i+k+l+m)
    (h2 : n ≤ o)
    (h3 : l+m+n ≤ j+k+o)
    (h4 : l ≤ j+k)
    (h5 : j ≤ h+i+k+l+m)
    (h6 : h ≤ e+f+g+i+j)
    (h7 : h+l+m+n ≤ e+f+g+i+j+k+o)
    (h8 : h+l ≤ e+f+g+i+j+k)
    (h9 : d+e+f ≤ b+c+g+h)
    (h10 : d+e+f+j ≤ b+c+g+h+i+k+l+m)
    (h11 : d ≤ b+c)
    (h12 : b ≤ a+c+d+e)
    (h13 : b+h ≤ a+c+d+e+f+g+i+j)
    (h14 : b+h+l+m+n ≤ a+c+d+e+f+g+i+j+k+o)
    (h15 : b+h+l ≤ a+c+d+e+f+g+i+j+k)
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
  have s4 := step s3 (pk1 j) k
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have s5 := step s4 (pk2 l m n) o
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have hs := finish s5
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout1411 (a b c d e f g h i j k l m n o : ℕ)
    (h0 : h+i+j ≤ k+l)
    (h1 : h+i+j+n ≤ k+l+m+o)
    (h2 : n ≤ l+m+o)
    (h3 : l ≤ g+h+i+j+k+m+n)
    (h4 : d+e+f+g+h+i+j ≤ b+c+k+l)
    (h5 : d+e+f+g+h+i+j+n ≤ b+c+k+l+m+o)
    (h6 : d+e+f ≤ b+c)
    (h7 : b ≤ a+c+d+e+f+g)
    (h8 : b+l ≤ a+c+d+e+f+g+h+i+j+k+m+n)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o]) := by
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
  have hs := finish s4
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout21211 (a b c d e f g h i j k l m n o : ℕ)
    (h0 : d ≤ e+f)
    (h1 : d+h+i+j ≤ e+f+g+k+l)
    (h2 : d+h+i+j+n ≤ e+f+g+k+l+m+o)
    (h3 : d+h ≤ e+f+g)
    (h4 : j ≤ k+l)
    (h5 : j+n ≤ k+l+m+o)
    (h6 : n ≤ l+m+o)
    (h7 : l ≤ i+j+k+m+n)
    (h8 : h+i+j ≤ f+g+k+l)
    (h9 : h+i+j+n ≤ f+g+k+l+m+o)
    (h10 : h ≤ f+g)
    (h11 : f ≤ c+d+e+g+h+i)
    (h12 : f+l ≤ c+d+e+g+h+i+j+k+m+n)
    (h13 : b+c+d ≤ a+e+f)
    (h14 : b+c+d+h+i+j ≤ a+e+f+g+k+l)
    (h15 : b+c+d+h+i+j+n ≤ a+e+f+g+k+l+m+o)
    (h16 : b+c+d+h ≤ a+e+f+g)
    (h17 : b ≤ a)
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
  have s4 := step s3 (pk1 l) m
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have s5 := step s4 (pk1 n) o
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have hs := finish s5
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout2311 (a b c d e f g h i j k l m n o : ℕ)
    (h0 : d ≤ e+f+g+h)
    (h1 : d+l ≤ e+f+g+h+i+j+k+m+n)
    (h2 : i+j ≤ k+l)
    (h3 : i+j+n ≤ k+l+m+o)
    (h4 : n ≤ l+m+o)
    (h5 : l ≤ h+i+j+k+m+n)
    (h6 : f+g+h+i+j ≤ c+d+e+k+l)
    (h7 : f+g+h+i+j+n ≤ c+d+e+k+l+m+o)
    (h8 : f+g ≤ c+d+e)
    (h9 : b+c+d ≤ a+e+f+g+h)
    (h10 : b+c+d+l ≤ a+e+f+g+h+i+j+k+m+n)
    (h11 : b ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o]) := by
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
  have hs := finish s4
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout3211 (a b c d e f g h i j k l m n o : ℕ)
    (h0 : e+f ≤ g+h+i)
    (h1 : e+f+l ≤ g+h+i+j+k+m+n)
    (h2 : j ≤ k+l)
    (h3 : j+n ≤ k+l+m+o)
    (h4 : n ≤ l+m+o)
    (h5 : l ≤ i+j+k+m+n)
    (h6 : h+i+j ≤ d+e+f+g+k+l)
    (h7 : h+i+j+n ≤ d+e+f+g+k+l+m+o)
    (h8 : h ≤ d+e+f+g)
    (h9 : b+c+d+e+f ≤ a+g+h+i)
    (h10 : b+c+d+e+f+l ≤ a+g+h+i+j+k+m+n)
    (h11 : b+c ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o]) := by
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
  have hs := finish s4
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout7 (a b c d e f g h i j k l m n o : ℕ)
    (h0 : i+j+k+l+m+n ≤ o)
    (h1 : b+c+d+e+f+g+h+i+j+k+l+m+n ≤ a+o)
    (h2 : b+c+d+e+f+g ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk7 b c d e f g h i j k l m n) o
    (first_high (by omega))
    (first_low (by omega))
  have hs := finish s1
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (by omega))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout12113 (a b c d e f g h i j k l m n o p q : ℕ)
    (h0 : f ≤ g+h)
    (h1 : f+j ≤ g+h+i+k+l+m+n)
    (h2 : o+p ≤ q)
    (h3 : l+m+n+o+p ≤ j+k+q)
    (h4 : l+m ≤ j+k)
    (h5 : j ≤ h+i+k+l+m+n)
    (h6 : h ≤ e+f+g+i+j)
    (h7 : h+l+m+n+o+p ≤ e+f+g+i+j+k+q)
    (h8 : h+l+m ≤ e+f+g+i+j+k)
    (h9 : d+e+f ≤ b+c+g+h)
    (h10 : d+e+f+j ≤ b+c+g+h+i+k+l+m+n)
    (h11 : d ≤ b+c)
    (h12 : b ≤ a+c+d+e)
    (h13 : b+h ≤ a+c+d+e+f+g+i+j)
    (h14 : b+h+l+m+n+o+p ≤ a+c+d+e+f+g+i+j+k+q)
    (h15 : b+h+l+m ≤ a+c+d+e+f+g+i+j+k)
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
  have s4 := step s3 (pk1 j) k
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have s5 := step s4 (pk3 l m n o p) q
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have hs := finish s5
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout14111 (a b c d e f g h i j k l m n o p q : ℕ)
    (h0 : h+i+j ≤ k+l)
    (h1 : h+i+j+n ≤ k+l+m+o+p)
    (h2 : p ≤ n+o+q)
    (h3 : n ≤ l+m+o+p)
    (h4 : l ≤ g+h+i+j+k+m+n)
    (h5 : l+p ≤ g+h+i+j+k+m+n+o+q)
    (h6 : d+e+f+g+h+i+j ≤ b+c+k+l)
    (h7 : d+e+f+g+h+i+j+n ≤ b+c+k+l+m+o+p)
    (h8 : d+e+f ≤ b+c)
    (h9 : b ≤ a+c+d+e+f+g)
    (h10 : b+l ≤ a+c+d+e+f+g+h+i+j+k+m+n)
    (h11 : b+l+p ≤ a+c+d+e+f+g+h+i+j+k+m+n+o+q)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q]) := by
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
  have s5 := step s4 (pk1 p) q
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have hs := finish s5
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout21212 (a b c d e f g h i j k l m n o p q : ℕ)
    (h0 : d ≤ e+f)
    (h1 : d+h+i+j ≤ e+f+g+k+l)
    (h2 : d+h+i+j+n+o+p ≤ e+f+g+k+l+m+q)
    (h3 : d+h+i+j+n ≤ e+f+g+k+l+m)
    (h4 : d+h ≤ e+f+g)
    (h5 : j ≤ k+l)
    (h6 : j+n+o+p ≤ k+l+m+q)
    (h7 : j+n ≤ k+l+m)
    (h8 : p ≤ q)
    (h9 : n+o+p ≤ l+m+q)
    (h10 : n ≤ l+m)
    (h11 : l ≤ i+j+k+m+n+o)
    (h12 : h+i+j ≤ f+g+k+l)
    (h13 : h+i+j+n+o+p ≤ f+g+k+l+m+q)
    (h14 : h+i+j+n ≤ f+g+k+l+m)
    (h15 : h ≤ f+g)
    (h16 : f ≤ c+d+e+g+h+i)
    (h17 : f+l ≤ c+d+e+g+h+i+j+k+m+n+o)
    (h18 : b+c+d ≤ a+e+f)
    (h19 : b+c+d+h+i+j ≤ a+e+f+g+k+l)
    (h20 : b+c+d+h+i+j+n+o+p ≤ a+e+f+g+k+l+m+q)
    (h21 : b+c+d+h+i+j+n ≤ a+e+f+g+k+l+m)
    (h22 : b+c+d+h ≤ a+e+f+g)
    (h23 : b ≤ a)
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
lemma layout2312 (a b c d e f g h i j k l m n o p q : ℕ)
    (h0 : d ≤ e+f+g+h)
    (h1 : d+l ≤ e+f+g+h+i+j+k+m+n+o)
    (h2 : i+j ≤ k+l)
    (h3 : i+j+n+o+p ≤ k+l+m+q)
    (h4 : i+j+n ≤ k+l+m)
    (h5 : p ≤ q)
    (h6 : n+o+p ≤ l+m+q)
    (h7 : n ≤ l+m)
    (h8 : l ≤ h+i+j+k+m+n+o)
    (h9 : f+g+h+i+j ≤ c+d+e+k+l)
    (h10 : f+g+h+i+j+n+o+p ≤ c+d+e+k+l+m+q)
    (h11 : f+g+h+i+j+n ≤ c+d+e+k+l+m)
    (h12 : f+g ≤ c+d+e)
    (h13 : b+c+d ≤ a+e+f+g+h)
    (h14 : b+c+d+l ≤ a+e+f+g+h+i+j+k+m+n+o)
    (h15 : b ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q]) := by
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
  have s4 := step s3 (pk2 n o p) q
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have hs := finish s4
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout4211 (a b c d e f g h i j k l m n o p q : ℕ)
    (h0 : f+g+h ≤ i+j+k)
    (h1 : f+g+h+n ≤ i+j+k+l+m+o+p)
    (h2 : l ≤ m+n)
    (h3 : l+p ≤ m+n+o+q)
    (h4 : p ≤ n+o+q)
    (h5 : n ≤ k+l+m+o+p)
    (h6 : j+k+l ≤ e+f+g+h+i+m+n)
    (h7 : j+k+l+p ≤ e+f+g+h+i+m+n+o+q)
    (h8 : j ≤ e+f+g+h+i)
    (h9 : b+c+d+e+f+g+h ≤ a+i+j+k)
    (h10 : b+c+d+e+f+g+h+n ≤ a+i+j+k+l+m+o+p)
    (h11 : b+c+d ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q]) := by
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
  have s4 := step s3 (pk1 p) q
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have hs := finish s4
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout111111111 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : r ≤ p+q+s)
    (h1 : p ≤ n+o+q+r)
    (h2 : n ≤ l+m+o+p)
    (h3 : n+r ≤ l+m+o+p+q+s)
    (h4 : l ≤ j+k+m+n)
    (h5 : l+p ≤ j+k+m+n+o+q+r)
    (h6 : j ≤ h+i+k+l)
    (h7 : j+n ≤ h+i+k+l+m+o+p)
    (h8 : j+n+r ≤ h+i+k+l+m+o+p+q+s)
    (h9 : h ≤ f+g+i+j)
    (h10 : h+l ≤ f+g+i+j+k+m+n)
    (h11 : h+l+p ≤ f+g+i+j+k+m+n+o+q+r)
    (h12 : f ≤ d+e+g+h)
    (h13 : f+j ≤ d+e+g+h+i+k+l)
    (h14 : f+j+n ≤ d+e+g+h+i+k+l+m+o+p)
    (h15 : f+j+n+r ≤ d+e+g+h+i+k+l+m+o+p+q+s)
    (h16 : d ≤ b+c+e+f)
    (h17 : d+h ≤ b+c+e+f+g+i+j)
    (h18 : d+h+l ≤ b+c+e+f+g+i+j+k+m+n)
    (h19 : d+h+l+p ≤ b+c+e+f+g+i+j+k+m+n+o+q+r)
    (h20 : b ≤ a+c+d)
    (h21 : b+f ≤ a+c+d+e+g+h)
    (h22 : b+f+j ≤ a+c+d+e+g+h+i+k+l)
    (h23 : b+f+j+n ≤ a+c+d+e+g+h+i+k+l+m+o+p)
    (h24 : b+f+j+n+r ≤ a+c+d+e+g+h+i+k+l+m+o+p+q+s)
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
  have s8 := step s7 (pk1 p) q
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))))))
  have s9 := step s8 (pk1 r) s
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))))))
  have hs := finish s9
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout11112111 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : l ≤ m+n)
    (h1 : l+p ≤ m+n+o+q+r)
    (h2 : r ≤ p+q+s)
    (h3 : p ≤ n+o+q+r)
    (h4 : n ≤ k+l+m+o+p)
    (h5 : n+r ≤ k+l+m+o+p+q+s)
    (h6 : j+k+l ≤ h+i+m+n)
    (h7 : j+k+l+p ≤ h+i+m+n+o+q+r)
    (h8 : j ≤ h+i)
    (h9 : h ≤ f+g+i+j+k)
    (h10 : h+n ≤ f+g+i+j+k+l+m+o+p)
    (h11 : h+n+r ≤ f+g+i+j+k+l+m+o+p+q+s)
    (h12 : f ≤ d+e+g+h)
    (h13 : f+j+k+l ≤ d+e+g+h+i+m+n)
    (h14 : f+j+k+l+p ≤ d+e+g+h+i+m+n+o+q+r)
    (h15 : f+j ≤ d+e+g+h+i)
    (h16 : d ≤ b+c+e+f)
    (h17 : d+h ≤ b+c+e+f+g+i+j+k)
    (h18 : d+h+n ≤ b+c+e+f+g+i+j+k+l+m+o+p)
    (h19 : d+h+n+r ≤ b+c+e+f+g+i+j+k+l+m+o+p+q+s)
    (h20 : b ≤ a+c+d)
    (h21 : b+f ≤ a+c+d+e+g+h)
    (h22 : b+f+j+k+l ≤ a+c+d+e+g+h+i+m+n)
    (h23 : b+f+j+k+l+p ≤ a+c+d+e+g+h+i+m+n+o+q+r)
    (h24 : b+f+j ≤ a+c+d+e+g+h+i)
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
  have s7 := step s6 (pk1 p) q
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))))
  have s8 := step s7 (pk1 r) s
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))))))
  have hs := finish s8
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout11121111 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : j ≤ k+l)
    (h1 : j+n ≤ k+l+m+o+p)
    (h2 : j+n+r ≤ k+l+m+o+p+q+s)
    (h3 : r ≤ p+q+s)
    (h4 : p ≤ n+o+q+r)
    (h5 : n ≤ l+m+o+p)
    (h6 : n+r ≤ l+m+o+p+q+s)
    (h7 : l ≤ i+j+k+m+n)
    (h8 : l+p ≤ i+j+k+m+n+o+q+r)
    (h9 : h+i+j ≤ f+g+k+l)
    (h10 : h+i+j+n ≤ f+g+k+l+m+o+p)
    (h11 : h+i+j+n+r ≤ f+g+k+l+m+o+p+q+s)
    (h12 : h ≤ f+g)
    (h13 : f ≤ d+e+g+h+i)
    (h14 : f+l ≤ d+e+g+h+i+j+k+m+n)
    (h15 : f+l+p ≤ d+e+g+h+i+j+k+m+n+o+q+r)
    (h16 : d ≤ b+c+e+f)
    (h17 : d+h+i+j ≤ b+c+e+f+g+k+l)
    (h18 : d+h+i+j+n ≤ b+c+e+f+g+k+l+m+o+p)
    (h19 : d+h+i+j+n+r ≤ b+c+e+f+g+k+l+m+o+p+q+s)
    (h20 : d+h ≤ b+c+e+f+g)
    (h21 : b ≤ a+c+d)
    (h22 : b+f ≤ a+c+d+e+g+h+i)
    (h23 : b+f+l ≤ a+c+d+e+g+h+i+j+k+m+n)
    (h24 : b+f+l+p ≤ a+c+d+e+g+h+i+j+k+m+n+o+q+r)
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
  have s7 := step s6 (pk1 p) q
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))))
  have s8 := step s7 (pk1 r) s
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))))))
  have hs := finish s8
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout1113111 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : k+l ≤ m+n)
    (h1 : k+l+p ≤ m+n+o+q+r)
    (h2 : r ≤ p+q+s)
    (h3 : p ≤ n+o+q+r)
    (h4 : n ≤ j+k+l+m+o+p)
    (h5 : n+r ≤ j+k+l+m+o+p+q+s)
    (h6 : h+i+j+k+l ≤ f+g+m+n)
    (h7 : h+i+j+k+l+p ≤ f+g+m+n+o+q+r)
    (h8 : h+i ≤ f+g)
    (h9 : f ≤ d+e+g+h+i+j)
    (h10 : f+n ≤ d+e+g+h+i+j+k+l+m+o+p)
    (h11 : f+n+r ≤ d+e+g+h+i+j+k+l+m+o+p+q+s)
    (h12 : d ≤ b+c+e+f)
    (h13 : d+h+i+j+k+l ≤ b+c+e+f+g+m+n)
    (h14 : d+h+i+j+k+l+p ≤ b+c+e+f+g+m+n+o+q+r)
    (h15 : d+h+i ≤ b+c+e+f+g)
    (h16 : b ≤ a+c+d)
    (h17 : b+f ≤ a+c+d+e+g+h+i+j)
    (h18 : b+f+n ≤ a+c+d+e+g+h+i+j+k+l+m+o+p)
    (h19 : b+f+n+r ≤ a+c+d+e+g+h+i+j+k+l+m+o+p+q+s)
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
  have s6 := step s5 (pk1 p) q
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))))
  have s7 := step s6 (pk1 r) s
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))))
  have hs := finish s7
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout11211111 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : h ≤ i+j)
    (h1 : h+l ≤ i+j+k+m+n)
    (h2 : h+l+p ≤ i+j+k+m+n+o+q+r)
    (h3 : r ≤ p+q+s)
    (h4 : p ≤ n+o+q+r)
    (h5 : n ≤ l+m+o+p)
    (h6 : n+r ≤ l+m+o+p+q+s)
    (h7 : l ≤ j+k+m+n)
    (h8 : l+p ≤ j+k+m+n+o+q+r)
    (h9 : j ≤ g+h+i+k+l)
    (h10 : j+n ≤ g+h+i+k+l+m+o+p)
    (h11 : j+n+r ≤ g+h+i+k+l+m+o+p+q+s)
    (h12 : f+g+h ≤ d+e+i+j)
    (h13 : f+g+h+l ≤ d+e+i+j+k+m+n)
    (h14 : f+g+h+l+p ≤ d+e+i+j+k+m+n+o+q+r)
    (h15 : f ≤ d+e)
    (h16 : d ≤ b+c+e+f+g)
    (h17 : d+j ≤ b+c+e+f+g+h+i+k+l)
    (h18 : d+j+n ≤ b+c+e+f+g+h+i+k+l+m+o+p)
    (h19 : d+j+n+r ≤ b+c+e+f+g+h+i+k+l+m+o+p+q+s)
    (h20 : b ≤ a+c+d)
    (h21 : b+f+g+h ≤ a+c+d+e+i+j)
    (h22 : b+f+g+h+l ≤ a+c+d+e+i+j+k+m+n)
    (h23 : b+f+g+h+l+p ≤ a+c+d+e+i+j+k+m+n+o+q+r)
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
  have s4 := step s3 (pk1 j) k
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have s5 := step s4 (pk1 l) m
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have s6 := step s5 (pk1 n) o
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))))
  have s7 := step s6 (pk1 p) q
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))))
  have s8 := step s7 (pk1 r) s
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))))))
  have hs := finish s8
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout1122111 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : h ≤ i+j+k)
    (h1 : h+n ≤ i+j+k+l+m+o+p)
    (h2 : h+n+r ≤ i+j+k+l+m+o+p+q+s)
    (h3 : l ≤ m+n)
    (h4 : l+p ≤ m+n+o+q+r)
    (h5 : r ≤ p+q+s)
    (h6 : p ≤ n+o+q+r)
    (h7 : n ≤ k+l+m+o+p)
    (h8 : n+r ≤ k+l+m+o+p+q+s)
    (h9 : j+k+l ≤ g+h+i+m+n)
    (h10 : j+k+l+p ≤ g+h+i+m+n+o+q+r)
    (h11 : j ≤ g+h+i)
    (h12 : f+g+h ≤ d+e+i+j+k)
    (h13 : f+g+h+n ≤ d+e+i+j+k+l+m+o+p)
    (h14 : f+g+h+n+r ≤ d+e+i+j+k+l+m+o+p+q+s)
    (h15 : f ≤ d+e)
    (h16 : d ≤ b+c+e+f+g)
    (h17 : d+j+k+l ≤ b+c+e+f+g+h+i+m+n)
    (h18 : d+j+k+l+p ≤ b+c+e+f+g+h+i+m+n+o+q+r)
    (h19 : d+j ≤ b+c+e+f+g+h+i)
    (h20 : b ≤ a+c+d)
    (h21 : b+f+g+h ≤ a+c+d+e+i+j+k)
    (h22 : b+f+g+h+n ≤ a+c+d+e+i+j+k+l+m+o+p)
    (h23 : b+f+g+h+n+r ≤ a+c+d+e+i+j+k+l+m+o+p+q+s)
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
  have s6 := step s5 (pk1 p) q
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))))
  have s7 := step s6 (pk1 r) s
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))))
  have hs := finish s7
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout1131111 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : i+j ≤ k+l)
    (h1 : i+j+n ≤ k+l+m+o+p)
    (h2 : i+j+n+r ≤ k+l+m+o+p+q+s)
    (h3 : r ≤ p+q+s)
    (h4 : p ≤ n+o+q+r)
    (h5 : n ≤ l+m+o+p)
    (h6 : n+r ≤ l+m+o+p+q+s)
    (h7 : l ≤ h+i+j+k+m+n)
    (h8 : l+p ≤ h+i+j+k+m+n+o+q+r)
    (h9 : f+g+h+i+j ≤ d+e+k+l)
    (h10 : f+g+h+i+j+n ≤ d+e+k+l+m+o+p)
    (h11 : f+g+h+i+j+n+r ≤ d+e+k+l+m+o+p+q+s)
    (h12 : f+g ≤ d+e)
    (h13 : d ≤ b+c+e+f+g+h)
    (h14 : d+l ≤ b+c+e+f+g+h+i+j+k+m+n)
    (h15 : d+l+p ≤ b+c+e+f+g+h+i+j+k+m+n+o+q+r)
    (h16 : b ≤ a+c+d)
    (h17 : b+f+g+h+i+j ≤ a+c+d+e+k+l)
    (h18 : b+f+g+h+i+j+n ≤ a+c+d+e+k+l+m+o+p)
    (h19 : b+f+g+h+i+j+n+r ≤ a+c+d+e+k+l+m+o+p+q+s)
    (h20 : b+f+g ≤ a+c+d+e)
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
  have s6 := step s5 (pk1 p) q
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))))
  have s7 := step s6 (pk1 r) s
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))))
  have hs := finish s7
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout114111 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : j+k+l ≤ m+n)
    (h1 : j+k+l+p ≤ m+n+o+q+r)
    (h2 : r ≤ p+q+s)
    (h3 : p ≤ n+o+q+r)
    (h4 : n ≤ i+j+k+l+m+o+p)
    (h5 : n+r ≤ i+j+k+l+m+o+p+q+s)
    (h6 : f+g+h+i+j+k+l ≤ d+e+m+n)
    (h7 : f+g+h+i+j+k+l+p ≤ d+e+m+n+o+q+r)
    (h8 : f+g+h ≤ d+e)
    (h9 : d ≤ b+c+e+f+g+h+i)
    (h10 : d+n ≤ b+c+e+f+g+h+i+j+k+l+m+o+p)
    (h11 : d+n+r ≤ b+c+e+f+g+h+i+j+k+l+m+o+p+q+s)
    (h12 : b ≤ a+c+d)
    (h13 : b+f+g+h+i+j+k+l ≤ a+c+d+e+m+n)
    (h14 : b+f+g+h+i+j+k+l+p ≤ a+c+d+e+m+n+o+q+r)
    (h15 : b+f+g+h ≤ a+c+d+e)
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
  have s5 := step s4 (pk1 p) q
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have s6 := step s5 (pk1 r) s
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))))
  have hs := finish s6
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout12111111 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : f ≤ g+h)
    (h1 : f+j ≤ g+h+i+k+l)
    (h2 : f+j+n ≤ g+h+i+k+l+m+o+p)
    (h3 : f+j+n+r ≤ g+h+i+k+l+m+o+p+q+s)
    (h4 : r ≤ p+q+s)
    (h5 : p ≤ n+o+q+r)
    (h6 : n ≤ l+m+o+p)
    (h7 : n+r ≤ l+m+o+p+q+s)
    (h8 : l ≤ j+k+m+n)
    (h9 : l+p ≤ j+k+m+n+o+q+r)
    (h10 : j ≤ h+i+k+l)
    (h11 : j+n ≤ h+i+k+l+m+o+p)
    (h12 : j+n+r ≤ h+i+k+l+m+o+p+q+s)
    (h13 : h ≤ e+f+g+i+j)
    (h14 : h+l ≤ e+f+g+i+j+k+m+n)
    (h15 : h+l+p ≤ e+f+g+i+j+k+m+n+o+q+r)
    (h16 : d+e+f ≤ b+c+g+h)
    (h17 : d+e+f+j ≤ b+c+g+h+i+k+l)
    (h18 : d+e+f+j+n ≤ b+c+g+h+i+k+l+m+o+p)
    (h19 : d+e+f+j+n+r ≤ b+c+g+h+i+k+l+m+o+p+q+s)
    (h20 : d ≤ b+c)
    (h21 : b ≤ a+c+d+e)
    (h22 : b+h ≤ a+c+d+e+f+g+i+j)
    (h23 : b+h+l ≤ a+c+d+e+f+g+i+j+k+m+n)
    (h24 : b+h+l+p ≤ a+c+d+e+f+g+i+j+k+m+n+o+q+r)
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
  have s7 := step s6 (pk1 p) q
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))))
  have s8 := step s7 (pk1 r) s
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))))))
  have hs := finish s8
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout1212111 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : f ≤ g+h)
    (h1 : f+j+k+l ≤ g+h+i+m+n)
    (h2 : f+j+k+l+p ≤ g+h+i+m+n+o+q+r)
    (h3 : f+j ≤ g+h+i)
    (h4 : l ≤ m+n)
    (h5 : l+p ≤ m+n+o+q+r)
    (h6 : r ≤ p+q+s)
    (h7 : p ≤ n+o+q+r)
    (h8 : n ≤ k+l+m+o+p)
    (h9 : n+r ≤ k+l+m+o+p+q+s)
    (h10 : j+k+l ≤ h+i+m+n)
    (h11 : j+k+l+p ≤ h+i+m+n+o+q+r)
    (h12 : j ≤ h+i)
    (h13 : h ≤ e+f+g+i+j+k)
    (h14 : h+n ≤ e+f+g+i+j+k+l+m+o+p)
    (h15 : h+n+r ≤ e+f+g+i+j+k+l+m+o+p+q+s)
    (h16 : d+e+f ≤ b+c+g+h)
    (h17 : d+e+f+j+k+l ≤ b+c+g+h+i+m+n)
    (h18 : d+e+f+j+k+l+p ≤ b+c+g+h+i+m+n+o+q+r)
    (h19 : d+e+f+j ≤ b+c+g+h+i)
    (h20 : d ≤ b+c)
    (h21 : b ≤ a+c+d+e)
    (h22 : b+h ≤ a+c+d+e+f+g+i+j+k)
    (h23 : b+h+n ≤ a+c+d+e+f+g+i+j+k+l+m+o+p)
    (h24 : b+h+n+r ≤ a+c+d+e+f+g+i+j+k+l+m+o+p+q+s)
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
  have s6 := step s5 (pk1 p) q
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))))
  have s7 := step s6 (pk1 r) s
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))))
  have hs := finish s7
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout1221111 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : f ≤ g+h+i)
    (h1 : f+l ≤ g+h+i+j+k+m+n)
    (h2 : f+l+p ≤ g+h+i+j+k+m+n+o+q+r)
    (h3 : j ≤ k+l)
    (h4 : j+n ≤ k+l+m+o+p)
    (h5 : j+n+r ≤ k+l+m+o+p+q+s)
    (h6 : r ≤ p+q+s)
    (h7 : p ≤ n+o+q+r)
    (h8 : n ≤ l+m+o+p)
    (h9 : n+r ≤ l+m+o+p+q+s)
    (h10 : l ≤ i+j+k+m+n)
    (h11 : l+p ≤ i+j+k+m+n+o+q+r)
    (h12 : h+i+j ≤ e+f+g+k+l)
    (h13 : h+i+j+n ≤ e+f+g+k+l+m+o+p)
    (h14 : h+i+j+n+r ≤ e+f+g+k+l+m+o+p+q+s)
    (h15 : h ≤ e+f+g)
    (h16 : d+e+f ≤ b+c+g+h+i)
    (h17 : d+e+f+l ≤ b+c+g+h+i+j+k+m+n)
    (h18 : d+e+f+l+p ≤ b+c+g+h+i+j+k+m+n+o+q+r)
    (h19 : d ≤ b+c)
    (h20 : b ≤ a+c+d+e)
    (h21 : b+h+i+j ≤ a+c+d+e+f+g+k+l)
    (h22 : b+h+i+j+n ≤ a+c+d+e+f+g+k+l+m+o+p)
    (h23 : b+h+i+j+n+r ≤ a+c+d+e+f+g+k+l+m+o+p+q+s)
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
  have s6 := step s5 (pk1 p) q
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))))
  have s7 := step s6 (pk1 r) s
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))))
  have hs := finish s7
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout123111 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : f ≤ g+h+i+j)
    (h1 : f+n ≤ g+h+i+j+k+l+m+o+p)
    (h2 : f+n+r ≤ g+h+i+j+k+l+m+o+p+q+s)
    (h3 : k+l ≤ m+n)
    (h4 : k+l+p ≤ m+n+o+q+r)
    (h5 : r ≤ p+q+s)
    (h6 : p ≤ n+o+q+r)
    (h7 : n ≤ j+k+l+m+o+p)
    (h8 : n+r ≤ j+k+l+m+o+p+q+s)
    (h9 : h+i+j+k+l ≤ e+f+g+m+n)
    (h10 : h+i+j+k+l+p ≤ e+f+g+m+n+o+q+r)
    (h11 : h+i ≤ e+f+g)
    (h12 : d+e+f ≤ b+c+g+h+i+j)
    (h13 : d+e+f+n ≤ b+c+g+h+i+j+k+l+m+o+p)
    (h14 : d+e+f+n+r ≤ b+c+g+h+i+j+k+l+m+o+p+q+s)
    (h15 : d ≤ b+c)
    (h16 : b ≤ a+c+d+e)
    (h17 : b+h+i+j+k+l ≤ a+c+d+e+f+g+m+n)
    (h18 : b+h+i+j+k+l+p ≤ a+c+d+e+f+g+m+n+o+q+r)
    (h19 : b+h+i ≤ a+c+d+e+f+g)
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
  have s5 := step s4 (pk1 p) q
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have s6 := step s5 (pk1 r) s
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))))
  have hs := finish s6
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout1311111 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : g+h ≤ i+j)
    (h1 : g+h+l ≤ i+j+k+m+n)
    (h2 : g+h+l+p ≤ i+j+k+m+n+o+q+r)
    (h3 : r ≤ p+q+s)
    (h4 : p ≤ n+o+q+r)
    (h5 : n ≤ l+m+o+p)
    (h6 : n+r ≤ l+m+o+p+q+s)
    (h7 : l ≤ j+k+m+n)
    (h8 : l+p ≤ j+k+m+n+o+q+r)
    (h9 : j ≤ f+g+h+i+k+l)
    (h10 : j+n ≤ f+g+h+i+k+l+m+o+p)
    (h11 : j+n+r ≤ f+g+h+i+k+l+m+o+p+q+s)
    (h12 : d+e+f+g+h ≤ b+c+i+j)
    (h13 : d+e+f+g+h+l ≤ b+c+i+j+k+m+n)
    (h14 : d+e+f+g+h+l+p ≤ b+c+i+j+k+m+n+o+q+r)
    (h15 : d+e ≤ b+c)
    (h16 : b ≤ a+c+d+e+f)
    (h17 : b+j ≤ a+c+d+e+f+g+h+i+k+l)
    (h18 : b+j+n ≤ a+c+d+e+f+g+h+i+k+l+m+o+p)
    (h19 : b+j+n+r ≤ a+c+d+e+f+g+h+i+k+l+m+o+p+q+s)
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
  have s6 := step s5 (pk1 p) q
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))))
  have s7 := step s6 (pk1 r) s
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))))
  have hs := finish s7
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout132111 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : g+h ≤ i+j+k)
    (h1 : g+h+n ≤ i+j+k+l+m+o+p)
    (h2 : g+h+n+r ≤ i+j+k+l+m+o+p+q+s)
    (h3 : l ≤ m+n)
    (h4 : l+p ≤ m+n+o+q+r)
    (h5 : r ≤ p+q+s)
    (h6 : p ≤ n+o+q+r)
    (h7 : n ≤ k+l+m+o+p)
    (h8 : n+r ≤ k+l+m+o+p+q+s)
    (h9 : j+k+l ≤ f+g+h+i+m+n)
    (h10 : j+k+l+p ≤ f+g+h+i+m+n+o+q+r)
    (h11 : j ≤ f+g+h+i)
    (h12 : d+e+f+g+h ≤ b+c+i+j+k)
    (h13 : d+e+f+g+h+n ≤ b+c+i+j+k+l+m+o+p)
    (h14 : d+e+f+g+h+n+r ≤ b+c+i+j+k+l+m+o+p+q+s)
    (h15 : d+e ≤ b+c)
    (h16 : b ≤ a+c+d+e+f)
    (h17 : b+j+k+l ≤ a+c+d+e+f+g+h+i+m+n)
    (h18 : b+j+k+l+p ≤ a+c+d+e+f+g+h+i+m+n+o+q+r)
    (h19 : b+j ≤ a+c+d+e+f+g+h+i)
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
  have s5 := step s4 (pk1 p) q
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have s6 := step s5 (pk1 r) s
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))))
  have hs := finish s6
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout141111 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : h+i+j ≤ k+l)
    (h1 : h+i+j+n ≤ k+l+m+o+p)
    (h2 : h+i+j+n+r ≤ k+l+m+o+p+q+s)
    (h3 : r ≤ p+q+s)
    (h4 : p ≤ n+o+q+r)
    (h5 : n ≤ l+m+o+p)
    (h6 : n+r ≤ l+m+o+p+q+s)
    (h7 : l ≤ g+h+i+j+k+m+n)
    (h8 : l+p ≤ g+h+i+j+k+m+n+o+q+r)
    (h9 : d+e+f+g+h+i+j ≤ b+c+k+l)
    (h10 : d+e+f+g+h+i+j+n ≤ b+c+k+l+m+o+p)
    (h11 : d+e+f+g+h+i+j+n+r ≤ b+c+k+l+m+o+p+q+s)
    (h12 : d+e+f ≤ b+c)
    (h13 : b ≤ a+c+d+e+f+g)
    (h14 : b+l ≤ a+c+d+e+f+g+h+i+j+k+m+n)
    (h15 : b+l+p ≤ a+c+d+e+f+g+h+i+j+k+m+n+o+q+r)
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
  have s5 := step s4 (pk1 p) q
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have s6 := step s5 (pk1 r) s
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))))
  have hs := finish s6
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout15111 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : i+j+k+l ≤ m+n)
    (h1 : i+j+k+l+p ≤ m+n+o+q+r)
    (h2 : r ≤ p+q+s)
    (h3 : p ≤ n+o+q+r)
    (h4 : n ≤ h+i+j+k+l+m+o+p)
    (h5 : n+r ≤ h+i+j+k+l+m+o+p+q+s)
    (h6 : d+e+f+g+h+i+j+k+l ≤ b+c+m+n)
    (h7 : d+e+f+g+h+i+j+k+l+p ≤ b+c+m+n+o+q+r)
    (h8 : d+e+f+g ≤ b+c)
    (h9 : b ≤ a+c+d+e+f+g+h)
    (h10 : b+n ≤ a+c+d+e+f+g+h+i+j+k+l+m+o+p)
    (h11 : b+n+r ≤ a+c+d+e+f+g+h+i+j+k+l+m+o+p+q+s)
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
  have s4 := step s3 (pk1 p) q
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have s5 := step s4 (pk1 r) s
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have hs := finish s5
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout21111111 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : d ≤ e+f)
    (h1 : d+h ≤ e+f+g+i+j)
    (h2 : d+h+l ≤ e+f+g+i+j+k+m+n)
    (h3 : d+h+l+p ≤ e+f+g+i+j+k+m+n+o+q+r)
    (h4 : r ≤ p+q+s)
    (h5 : p ≤ n+o+q+r)
    (h6 : n ≤ l+m+o+p)
    (h7 : n+r ≤ l+m+o+p+q+s)
    (h8 : l ≤ j+k+m+n)
    (h9 : l+p ≤ j+k+m+n+o+q+r)
    (h10 : j ≤ h+i+k+l)
    (h11 : j+n ≤ h+i+k+l+m+o+p)
    (h12 : j+n+r ≤ h+i+k+l+m+o+p+q+s)
    (h13 : h ≤ f+g+i+j)
    (h14 : h+l ≤ f+g+i+j+k+m+n)
    (h15 : h+l+p ≤ f+g+i+j+k+m+n+o+q+r)
    (h16 : f ≤ c+d+e+g+h)
    (h17 : f+j ≤ c+d+e+g+h+i+k+l)
    (h18 : f+j+n ≤ c+d+e+g+h+i+k+l+m+o+p)
    (h19 : f+j+n+r ≤ c+d+e+g+h+i+k+l+m+o+p+q+s)
    (h20 : b+c+d ≤ a+e+f)
    (h21 : b+c+d+h ≤ a+e+f+g+i+j)
    (h22 : b+c+d+h+l ≤ a+e+f+g+i+j+k+m+n)
    (h23 : b+c+d+h+l+p ≤ a+e+f+g+i+j+k+m+n+o+q+r)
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
  have s4 := step s3 (pk1 j) k
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have s5 := step s4 (pk1 l) m
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have s6 := step s5 (pk1 n) o
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))))
  have s7 := step s6 (pk1 p) q
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))))
  have s8 := step s7 (pk1 r) s
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))))))
  have hs := finish s8
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout2112111 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : d ≤ e+f)
    (h1 : d+h ≤ e+f+g+i+j+k)
    (h2 : d+h+n ≤ e+f+g+i+j+k+l+m+o+p)
    (h3 : d+h+n+r ≤ e+f+g+i+j+k+l+m+o+p+q+s)
    (h4 : l ≤ m+n)
    (h5 : l+p ≤ m+n+o+q+r)
    (h6 : r ≤ p+q+s)
    (h7 : p ≤ n+o+q+r)
    (h8 : n ≤ k+l+m+o+p)
    (h9 : n+r ≤ k+l+m+o+p+q+s)
    (h10 : j+k+l ≤ h+i+m+n)
    (h11 : j+k+l+p ≤ h+i+m+n+o+q+r)
    (h12 : j ≤ h+i)
    (h13 : h ≤ f+g+i+j+k)
    (h14 : h+n ≤ f+g+i+j+k+l+m+o+p)
    (h15 : h+n+r ≤ f+g+i+j+k+l+m+o+p+q+s)
    (h16 : f ≤ c+d+e+g+h)
    (h17 : f+j+k+l ≤ c+d+e+g+h+i+m+n)
    (h18 : f+j+k+l+p ≤ c+d+e+g+h+i+m+n+o+q+r)
    (h19 : f+j ≤ c+d+e+g+h+i)
    (h20 : b+c+d ≤ a+e+f)
    (h21 : b+c+d+h ≤ a+e+f+g+i+j+k)
    (h22 : b+c+d+h+n ≤ a+e+f+g+i+j+k+l+m+o+p)
    (h23 : b+c+d+h+n+r ≤ a+e+f+g+i+j+k+l+m+o+p+q+s)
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
  have s6 := step s5 (pk1 p) q
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))))
  have s7 := step s6 (pk1 r) s
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))))
  have hs := finish s7
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout2121111 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : d ≤ e+f)
    (h1 : d+h+i+j ≤ e+f+g+k+l)
    (h2 : d+h+i+j+n ≤ e+f+g+k+l+m+o+p)
    (h3 : d+h+i+j+n+r ≤ e+f+g+k+l+m+o+p+q+s)
    (h4 : d+h ≤ e+f+g)
    (h5 : j ≤ k+l)
    (h6 : j+n ≤ k+l+m+o+p)
    (h7 : j+n+r ≤ k+l+m+o+p+q+s)
    (h8 : r ≤ p+q+s)
    (h9 : p ≤ n+o+q+r)
    (h10 : n ≤ l+m+o+p)
    (h11 : n+r ≤ l+m+o+p+q+s)
    (h12 : l ≤ i+j+k+m+n)
    (h13 : l+p ≤ i+j+k+m+n+o+q+r)
    (h14 : h+i+j ≤ f+g+k+l)
    (h15 : h+i+j+n ≤ f+g+k+l+m+o+p)
    (h16 : h+i+j+n+r ≤ f+g+k+l+m+o+p+q+s)
    (h17 : h ≤ f+g)
    (h18 : f ≤ c+d+e+g+h+i)
    (h19 : f+l ≤ c+d+e+g+h+i+j+k+m+n)
    (h20 : f+l+p ≤ c+d+e+g+h+i+j+k+m+n+o+q+r)
    (h21 : b+c+d ≤ a+e+f)
    (h22 : b+c+d+h+i+j ≤ a+e+f+g+k+l)
    (h23 : b+c+d+h+i+j+n ≤ a+e+f+g+k+l+m+o+p)
    (h24 : b+c+d+h+i+j+n+r ≤ a+e+f+g+k+l+m+o+p+q+s)
    (h25 : b+c+d+h ≤ a+e+f+g)
    (h26 : b ≤ a)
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
  have s6 := step s5 (pk1 p) q
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))))
  have s7 := step s6 (pk1 r) s
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))))
  have hs := finish s7
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout213111 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : d ≤ e+f)
    (h1 : d+h+i+j+k+l ≤ e+f+g+m+n)
    (h2 : d+h+i+j+k+l+p ≤ e+f+g+m+n+o+q+r)
    (h3 : d+h+i ≤ e+f+g)
    (h4 : k+l ≤ m+n)
    (h5 : k+l+p ≤ m+n+o+q+r)
    (h6 : r ≤ p+q+s)
    (h7 : p ≤ n+o+q+r)
    (h8 : n ≤ j+k+l+m+o+p)
    (h9 : n+r ≤ j+k+l+m+o+p+q+s)
    (h10 : h+i+j+k+l ≤ f+g+m+n)
    (h11 : h+i+j+k+l+p ≤ f+g+m+n+o+q+r)
    (h12 : h+i ≤ f+g)
    (h13 : f ≤ c+d+e+g+h+i+j)
    (h14 : f+n ≤ c+d+e+g+h+i+j+k+l+m+o+p)
    (h15 : f+n+r ≤ c+d+e+g+h+i+j+k+l+m+o+p+q+s)
    (h16 : b+c+d ≤ a+e+f)
    (h17 : b+c+d+h+i+j+k+l ≤ a+e+f+g+m+n)
    (h18 : b+c+d+h+i+j+k+l+p ≤ a+e+f+g+m+n+o+q+r)
    (h19 : b+c+d+h+i ≤ a+e+f+g)
    (h20 : b ≤ a)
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
  have s5 := step s4 (pk1 p) q
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have s6 := step s5 (pk1 r) s
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))))
  have hs := finish s6
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout2211111 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : d ≤ e+f+g)
    (h1 : d+j ≤ e+f+g+h+i+k+l)
    (h2 : d+j+n ≤ e+f+g+h+i+k+l+m+o+p)
    (h3 : d+j+n+r ≤ e+f+g+h+i+k+l+m+o+p+q+s)
    (h4 : h ≤ i+j)
    (h5 : h+l ≤ i+j+k+m+n)
    (h6 : h+l+p ≤ i+j+k+m+n+o+q+r)
    (h7 : r ≤ p+q+s)
    (h8 : p ≤ n+o+q+r)
    (h9 : n ≤ l+m+o+p)
    (h10 : n+r ≤ l+m+o+p+q+s)
    (h11 : l ≤ j+k+m+n)
    (h12 : l+p ≤ j+k+m+n+o+q+r)
    (h13 : j ≤ g+h+i+k+l)
    (h14 : j+n ≤ g+h+i+k+l+m+o+p)
    (h15 : j+n+r ≤ g+h+i+k+l+m+o+p+q+s)
    (h16 : f+g+h ≤ c+d+e+i+j)
    (h17 : f+g+h+l ≤ c+d+e+i+j+k+m+n)
    (h18 : f+g+h+l+p ≤ c+d+e+i+j+k+m+n+o+q+r)
    (h19 : f ≤ c+d+e)
    (h20 : b+c+d ≤ a+e+f+g)
    (h21 : b+c+d+j ≤ a+e+f+g+h+i+k+l)
    (h22 : b+c+d+j+n ≤ a+e+f+g+h+i+k+l+m+o+p)
    (h23 : b+c+d+j+n+r ≤ a+e+f+g+h+i+k+l+m+o+p+q+s)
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
  have s6 := step s5 (pk1 p) q
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))))
  have s7 := step s6 (pk1 r) s
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))))
  have hs := finish s7
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout222111 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : d ≤ e+f+g)
    (h1 : d+j+k+l ≤ e+f+g+h+i+m+n)
    (h2 : d+j+k+l+p ≤ e+f+g+h+i+m+n+o+q+r)
    (h3 : d+j ≤ e+f+g+h+i)
    (h4 : h ≤ i+j+k)
    (h5 : h+n ≤ i+j+k+l+m+o+p)
    (h6 : h+n+r ≤ i+j+k+l+m+o+p+q+s)
    (h7 : l ≤ m+n)
    (h8 : l+p ≤ m+n+o+q+r)
    (h9 : r ≤ p+q+s)
    (h10 : p ≤ n+o+q+r)
    (h11 : n ≤ k+l+m+o+p)
    (h12 : n+r ≤ k+l+m+o+p+q+s)
    (h13 : j+k+l ≤ g+h+i+m+n)
    (h14 : j+k+l+p ≤ g+h+i+m+n+o+q+r)
    (h15 : j ≤ g+h+i)
    (h16 : f+g+h ≤ c+d+e+i+j+k)
    (h17 : f+g+h+n ≤ c+d+e+i+j+k+l+m+o+p)
    (h18 : f+g+h+n+r ≤ c+d+e+i+j+k+l+m+o+p+q+s)
    (h19 : f ≤ c+d+e)
    (h20 : b+c+d ≤ a+e+f+g)
    (h21 : b+c+d+j+k+l ≤ a+e+f+g+h+i+m+n)
    (h22 : b+c+d+j+k+l+p ≤ a+e+f+g+h+i+m+n+o+q+r)
    (h23 : b+c+d+j ≤ a+e+f+g+h+i)
    (h24 : b ≤ a)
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
  have s5 := step s4 (pk1 p) q
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have s6 := step s5 (pk1 r) s
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))))
  have hs := finish s6
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout231111 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : d ≤ e+f+g+h)
    (h1 : d+l ≤ e+f+g+h+i+j+k+m+n)
    (h2 : d+l+p ≤ e+f+g+h+i+j+k+m+n+o+q+r)
    (h3 : i+j ≤ k+l)
    (h4 : i+j+n ≤ k+l+m+o+p)
    (h5 : i+j+n+r ≤ k+l+m+o+p+q+s)
    (h6 : r ≤ p+q+s)
    (h7 : p ≤ n+o+q+r)
    (h8 : n ≤ l+m+o+p)
    (h9 : n+r ≤ l+m+o+p+q+s)
    (h10 : l ≤ h+i+j+k+m+n)
    (h11 : l+p ≤ h+i+j+k+m+n+o+q+r)
    (h12 : f+g+h+i+j ≤ c+d+e+k+l)
    (h13 : f+g+h+i+j+n ≤ c+d+e+k+l+m+o+p)
    (h14 : f+g+h+i+j+n+r ≤ c+d+e+k+l+m+o+p+q+s)
    (h15 : f+g ≤ c+d+e)
    (h16 : b+c+d ≤ a+e+f+g+h)
    (h17 : b+c+d+l ≤ a+e+f+g+h+i+j+k+m+n)
    (h18 : b+c+d+l+p ≤ a+e+f+g+h+i+j+k+m+n+o+q+r)
    (h19 : b ≤ a)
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
  have s5 := step s4 (pk1 p) q
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have s6 := step s5 (pk1 r) s
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))))
  have hs := finish s6
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout24111 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : d ≤ e+f+g+h+i)
    (h1 : d+n ≤ e+f+g+h+i+j+k+l+m+o+p)
    (h2 : d+n+r ≤ e+f+g+h+i+j+k+l+m+o+p+q+s)
    (h3 : j+k+l ≤ m+n)
    (h4 : j+k+l+p ≤ m+n+o+q+r)
    (h5 : r ≤ p+q+s)
    (h6 : p ≤ n+o+q+r)
    (h7 : n ≤ i+j+k+l+m+o+p)
    (h8 : n+r ≤ i+j+k+l+m+o+p+q+s)
    (h9 : f+g+h+i+j+k+l ≤ c+d+e+m+n)
    (h10 : f+g+h+i+j+k+l+p ≤ c+d+e+m+n+o+q+r)
    (h11 : f+g+h ≤ c+d+e)
    (h12 : b+c+d ≤ a+e+f+g+h+i)
    (h13 : b+c+d+n ≤ a+e+f+g+h+i+j+k+l+m+o+p)
    (h14 : b+c+d+n+r ≤ a+e+f+g+h+i+j+k+l+m+o+p+q+s)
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
  have s4 := step s3 (pk1 p) q
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have s5 := step s4 (pk1 r) s
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have hs := finish s5
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout3111111 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : e+f ≤ g+h)
    (h1 : e+f+j ≤ g+h+i+k+l)
    (h2 : e+f+j+n ≤ g+h+i+k+l+m+o+p)
    (h3 : e+f+j+n+r ≤ g+h+i+k+l+m+o+p+q+s)
    (h4 : r ≤ p+q+s)
    (h5 : p ≤ n+o+q+r)
    (h6 : n ≤ l+m+o+p)
    (h7 : n+r ≤ l+m+o+p+q+s)
    (h8 : l ≤ j+k+m+n)
    (h9 : l+p ≤ j+k+m+n+o+q+r)
    (h10 : j ≤ h+i+k+l)
    (h11 : j+n ≤ h+i+k+l+m+o+p)
    (h12 : j+n+r ≤ h+i+k+l+m+o+p+q+s)
    (h13 : h ≤ d+e+f+g+i+j)
    (h14 : h+l ≤ d+e+f+g+i+j+k+m+n)
    (h15 : h+l+p ≤ d+e+f+g+i+j+k+m+n+o+q+r)
    (h16 : b+c+d+e+f ≤ a+g+h)
    (h17 : b+c+d+e+f+j ≤ a+g+h+i+k+l)
    (h18 : b+c+d+e+f+j+n ≤ a+g+h+i+k+l+m+o+p)
    (h19 : b+c+d+e+f+j+n+r ≤ a+g+h+i+k+l+m+o+p+q+s)
    (h20 : b+c ≤ a)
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
  have s6 := step s5 (pk1 p) q
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))))
  have s7 := step s6 (pk1 r) s
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))))
  have hs := finish s7
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout312111 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : e+f ≤ g+h)
    (h1 : e+f+j+k+l ≤ g+h+i+m+n)
    (h2 : e+f+j+k+l+p ≤ g+h+i+m+n+o+q+r)
    (h3 : e+f+j ≤ g+h+i)
    (h4 : l ≤ m+n)
    (h5 : l+p ≤ m+n+o+q+r)
    (h6 : r ≤ p+q+s)
    (h7 : p ≤ n+o+q+r)
    (h8 : n ≤ k+l+m+o+p)
    (h9 : n+r ≤ k+l+m+o+p+q+s)
    (h10 : j+k+l ≤ h+i+m+n)
    (h11 : j+k+l+p ≤ h+i+m+n+o+q+r)
    (h12 : j ≤ h+i)
    (h13 : h ≤ d+e+f+g+i+j+k)
    (h14 : h+n ≤ d+e+f+g+i+j+k+l+m+o+p)
    (h15 : h+n+r ≤ d+e+f+g+i+j+k+l+m+o+p+q+s)
    (h16 : b+c+d+e+f ≤ a+g+h)
    (h17 : b+c+d+e+f+j+k+l ≤ a+g+h+i+m+n)
    (h18 : b+c+d+e+f+j+k+l+p ≤ a+g+h+i+m+n+o+q+r)
    (h19 : b+c+d+e+f+j ≤ a+g+h+i)
    (h20 : b+c ≤ a)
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
  have s5 := step s4 (pk1 p) q
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have s6 := step s5 (pk1 r) s
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))))
  have hs := finish s6
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout321111 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : e+f ≤ g+h+i)
    (h1 : e+f+l ≤ g+h+i+j+k+m+n)
    (h2 : e+f+l+p ≤ g+h+i+j+k+m+n+o+q+r)
    (h3 : j ≤ k+l)
    (h4 : j+n ≤ k+l+m+o+p)
    (h5 : j+n+r ≤ k+l+m+o+p+q+s)
    (h6 : r ≤ p+q+s)
    (h7 : p ≤ n+o+q+r)
    (h8 : n ≤ l+m+o+p)
    (h9 : n+r ≤ l+m+o+p+q+s)
    (h10 : l ≤ i+j+k+m+n)
    (h11 : l+p ≤ i+j+k+m+n+o+q+r)
    (h12 : h+i+j ≤ d+e+f+g+k+l)
    (h13 : h+i+j+n ≤ d+e+f+g+k+l+m+o+p)
    (h14 : h+i+j+n+r ≤ d+e+f+g+k+l+m+o+p+q+s)
    (h15 : h ≤ d+e+f+g)
    (h16 : b+c+d+e+f ≤ a+g+h+i)
    (h17 : b+c+d+e+f+l ≤ a+g+h+i+j+k+m+n)
    (h18 : b+c+d+e+f+l+p ≤ a+g+h+i+j+k+m+n+o+q+r)
    (h19 : b+c ≤ a)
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
  have s5 := step s4 (pk1 p) q
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have s6 := step s5 (pk1 r) s
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))))
  have hs := finish s6
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout33111 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : e+f ≤ g+h+i+j)
    (h1 : e+f+n ≤ g+h+i+j+k+l+m+o+p)
    (h2 : e+f+n+r ≤ g+h+i+j+k+l+m+o+p+q+s)
    (h3 : k+l ≤ m+n)
    (h4 : k+l+p ≤ m+n+o+q+r)
    (h5 : r ≤ p+q+s)
    (h6 : p ≤ n+o+q+r)
    (h7 : n ≤ j+k+l+m+o+p)
    (h8 : n+r ≤ j+k+l+m+o+p+q+s)
    (h9 : h+i+j+k+l ≤ d+e+f+g+m+n)
    (h10 : h+i+j+k+l+p ≤ d+e+f+g+m+n+o+q+r)
    (h11 : h+i ≤ d+e+f+g)
    (h12 : b+c+d+e+f ≤ a+g+h+i+j)
    (h13 : b+c+d+e+f+n ≤ a+g+h+i+j+k+l+m+o+p)
    (h14 : b+c+d+e+f+n+r ≤ a+g+h+i+j+k+l+m+o+p+q+s)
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
  have s4 := step s3 (pk1 p) q
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have s5 := step s4 (pk1 r) s
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have hs := finish s5
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout411111 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : f+g+h ≤ i+j)
    (h1 : f+g+h+l ≤ i+j+k+m+n)
    (h2 : f+g+h+l+p ≤ i+j+k+m+n+o+q+r)
    (h3 : r ≤ p+q+s)
    (h4 : p ≤ n+o+q+r)
    (h5 : n ≤ l+m+o+p)
    (h6 : n+r ≤ l+m+o+p+q+s)
    (h7 : l ≤ j+k+m+n)
    (h8 : l+p ≤ j+k+m+n+o+q+r)
    (h9 : j ≤ e+f+g+h+i+k+l)
    (h10 : j+n ≤ e+f+g+h+i+k+l+m+o+p)
    (h11 : j+n+r ≤ e+f+g+h+i+k+l+m+o+p+q+s)
    (h12 : b+c+d+e+f+g+h ≤ a+i+j)
    (h13 : b+c+d+e+f+g+h+l ≤ a+i+j+k+m+n)
    (h14 : b+c+d+e+f+g+h+l+p ≤ a+i+j+k+m+n+o+q+r)
    (h15 : b+c+d ≤ a)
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
  have s5 := step s4 (pk1 p) q
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have s6 := step s5 (pk1 r) s
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))))
  have hs := finish s6
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout42111 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : f+g+h ≤ i+j+k)
    (h1 : f+g+h+n ≤ i+j+k+l+m+o+p)
    (h2 : f+g+h+n+r ≤ i+j+k+l+m+o+p+q+s)
    (h3 : l ≤ m+n)
    (h4 : l+p ≤ m+n+o+q+r)
    (h5 : r ≤ p+q+s)
    (h6 : p ≤ n+o+q+r)
    (h7 : n ≤ k+l+m+o+p)
    (h8 : n+r ≤ k+l+m+o+p+q+s)
    (h9 : j+k+l ≤ e+f+g+h+i+m+n)
    (h10 : j+k+l+p ≤ e+f+g+h+i+m+n+o+q+r)
    (h11 : j ≤ e+f+g+h+i)
    (h12 : b+c+d+e+f+g+h ≤ a+i+j+k)
    (h13 : b+c+d+e+f+g+h+n ≤ a+i+j+k+l+m+o+p)
    (h14 : b+c+d+e+f+g+h+n+r ≤ a+i+j+k+l+m+o+p+q+s)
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
  have s4 := step s3 (pk1 p) q
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have s5 := step s4 (pk1 r) s
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have hs := finish s5
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout51111 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : g+h+i+j ≤ k+l)
    (h1 : g+h+i+j+n ≤ k+l+m+o+p)
    (h2 : g+h+i+j+n+r ≤ k+l+m+o+p+q+s)
    (h3 : r ≤ p+q+s)
    (h4 : p ≤ n+o+q+r)
    (h5 : n ≤ l+m+o+p)
    (h6 : n+r ≤ l+m+o+p+q+s)
    (h7 : l ≤ f+g+h+i+j+k+m+n)
    (h8 : l+p ≤ f+g+h+i+j+k+m+n+o+q+r)
    (h9 : b+c+d+e+f+g+h+i+j ≤ a+k+l)
    (h10 : b+c+d+e+f+g+h+i+j+n ≤ a+k+l+m+o+p)
    (h11 : b+c+d+e+f+g+h+i+j+n+r ≤ a+k+l+m+o+p+q+s)
    (h12 : b+c+d+e ≤ a)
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
  have s4 := step s3 (pk1 p) q
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have s5 := step s4 (pk1 r) s
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have hs := finish s5
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout6111 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : h+i+j+k+l ≤ m+n)
    (h1 : h+i+j+k+l+p ≤ m+n+o+q+r)
    (h2 : r ≤ p+q+s)
    (h3 : p ≤ n+o+q+r)
    (h4 : n ≤ g+h+i+j+k+l+m+o+p)
    (h5 : n+r ≤ g+h+i+j+k+l+m+o+p+q+s)
    (h6 : b+c+d+e+f+g+h+i+j+k+l ≤ a+m+n)
    (h7 : b+c+d+e+f+g+h+i+j+k+l+p ≤ a+m+n+o+q+r)
    (h8 : b+c+d+e+f ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk6 b c d e f g h i j k l) m
    (first_high (by omega))
    (first_low (by omega))
  have s2 := step s1 (pk1 n) o
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (by omega)))
  have s3 := step s2 (pk1 p) q
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (by omega))))
  have s4 := step s3 (pk1 r) s
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have hs := finish s4
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

end HalfZero.Strips.Eighteen
