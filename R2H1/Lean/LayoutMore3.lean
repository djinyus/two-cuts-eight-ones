import NewPackets

namespace HalfZero.Strips.Eighteen

set_option maxHeartbeats 6000000 in
lemma layout4 (a b c d e f g h i : ℕ)
    (h0 : f+g+h ≤ i)
    (h1 : b+c+d+e+f+g+h ≤ a+i)
    (h2 : b+c+d ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk4 b c d e f g h) i
    (first_high (by omega))
    (first_low (by omega))
  have hs := finish s1
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (by omega))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout11121 (a b c d e f g h i j k l m : ℕ)
    (h0 : j ≤ k+l)
    (h1 : l ≤ i+j+k+m)
    (h2 : h+i+j ≤ f+g+k+l)
    (h3 : h ≤ f+g)
    (h4 : f ≤ d+e+g+h+i)
    (h5 : f+l ≤ d+e+g+h+i+j+k+m)
    (h6 : d ≤ b+c+e+f)
    (h7 : d+h+i+j ≤ b+c+e+f+g+k+l)
    (h8 : d+h ≤ b+c+e+f+g)
    (h9 : b ≤ a+c+d)
    (h10 : b+f ≤ a+c+d+e+g+h+i)
    (h11 : b+f+l ≤ a+c+d+e+g+h+i+j+k+m)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m]) := by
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
  have hs := finish s5
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout1221 (a b c d e f g h i j k l m : ℕ)
    (h0 : f ≤ g+h+i)
    (h1 : f+l ≤ g+h+i+j+k+m)
    (h2 : j ≤ k+l)
    (h3 : l ≤ i+j+k+m)
    (h4 : h+i+j ≤ e+f+g+k+l)
    (h5 : h ≤ e+f+g)
    (h6 : d+e+f ≤ b+c+g+h+i)
    (h7 : d+e+f+l ≤ b+c+g+h+i+j+k+m)
    (h8 : d ≤ b+c)
    (h9 : b ≤ a+c+d+e)
    (h10 : b+h+i+j ≤ a+c+d+e+f+g+k+l)
    (h11 : b+h ≤ a+c+d+e+f+g)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m]) := by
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
  have hs := finish s4
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout2121 (a b c d e f g h i j k l m : ℕ)
    (h0 : d ≤ e+f)
    (h1 : d+h+i+j ≤ e+f+g+k+l)
    (h2 : d+h ≤ e+f+g)
    (h3 : j ≤ k+l)
    (h4 : l ≤ i+j+k+m)
    (h5 : h+i+j ≤ f+g+k+l)
    (h6 : h ≤ f+g)
    (h7 : f ≤ c+d+e+g+h+i)
    (h8 : f+l ≤ c+d+e+g+h+i+j+k+m)
    (h9 : b+c+d ≤ a+e+f)
    (h10 : b+c+d+h+i+j ≤ a+e+f+g+k+l)
    (h11 : b+c+d+h ≤ a+e+f+g)
    (h12 : b ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m]) := by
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
  have hs := finish s4
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout33 (a b c d e f g h i j k l m : ℕ)
    (h0 : e+f ≤ g+h+i+j)
    (h1 : k+l ≤ m)
    (h2 : h+i+j+k+l ≤ d+e+f+g+m)
    (h3 : h+i ≤ d+e+f+g)
    (h4 : b+c+d+e+f ≤ a+g+h+i+j)
    (h5 : b+c ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk3 b c d e f) g
    (first_high (by omega))
    (first_low (by omega))
  have s2 := step s1 (pk3 h i j k l) m
    (first_high (high (by omega) (by omega)))
    (first_low (low (by omega) (by omega) (by omega)))
  have hs := finish s2
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (by omega)))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout11122 (a b c d e f g h i j k l m n o : ℕ)
    (h0 : j ≤ k+l+m)
    (h1 : n ≤ o)
    (h2 : l+m+n ≤ i+j+k+o)
    (h3 : l ≤ i+j+k)
    (h4 : h+i+j ≤ f+g+k+l+m)
    (h5 : h ≤ f+g)
    (h6 : f ≤ d+e+g+h+i)
    (h7 : f+l+m+n ≤ d+e+g+h+i+j+k+o)
    (h8 : f+l ≤ d+e+g+h+i+j+k)
    (h9 : d ≤ b+c+e+f)
    (h10 : d+h+i+j ≤ b+c+e+f+g+k+l+m)
    (h11 : d+h ≤ b+c+e+f+g)
    (h12 : b ≤ a+c+d)
    (h13 : b+f ≤ a+c+d+e+g+h+i)
    (h14 : b+f+l+m+n ≤ a+c+d+e+g+h+i+j+k+o)
    (h15 : b+f+l ≤ a+c+d+e+g+h+i+j+k)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o]) := by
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
  have s5 := step s4 (pk2 l m n) o
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have hs := finish s5
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout1141 (a b c d e f g h i j k l m n o : ℕ)
    (h0 : j+k+l ≤ m+n)
    (h1 : n ≤ i+j+k+l+m+o)
    (h2 : f+g+h+i+j+k+l ≤ d+e+m+n)
    (h3 : f+g+h ≤ d+e)
    (h4 : d ≤ b+c+e+f+g+h+i)
    (h5 : d+n ≤ b+c+e+f+g+h+i+j+k+l+m+o)
    (h6 : b ≤ a+c+d)
    (h7 : b+f+g+h+i+j+k+l ≤ a+c+d+e+m+n)
    (h8 : b+f+g+h ≤ a+c+d+e)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o]) := by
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
  have hs := finish s4
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout124 (a b c d e f g h i j k l m n o : ℕ)
    (h0 : f ≤ g+h+i+j+k)
    (h1 : l+m+n ≤ o)
    (h2 : h+i+j+k+l+m+n ≤ e+f+g+o)
    (h3 : h+i+j ≤ e+f+g)
    (h4 : d+e+f ≤ b+c+g+h+i+j+k)
    (h5 : d ≤ b+c)
    (h6 : b ≤ a+c+d+e)
    (h7 : b+h+i+j+k+l+m+n ≤ a+c+d+e+f+g+o)
    (h8 : b+h+i+j ≤ a+c+d+e+f+g)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk1 b) c
    (Nat.zero_le _)
    (first_low (by omega))
  have s2 := step s1 (pk2 d e f) g
    (first_high (high (by omega) (by omega)))
    (first_low (low (by omega) (by omega) (by omega)))
  have s3 := step s2 (pk4 h i j k l m n) o
    (first_high (high (by omega) (low (by omega) (by omega) (by omega))))
    (first_low (low (by omega) (by omega) (high (by omega) (by omega))))
  have hs := finish s3
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout21112 (a b c d e f g h i j k l m n o : ℕ)
    (h0 : d ≤ e+f)
    (h1 : d+h ≤ e+f+g+i+j)
    (h2 : d+h+l+m+n ≤ e+f+g+i+j+k+o)
    (h3 : d+h+l ≤ e+f+g+i+j+k)
    (h4 : n ≤ o)
    (h5 : l+m+n ≤ j+k+o)
    (h6 : l ≤ j+k)
    (h7 : j ≤ h+i+k+l+m)
    (h8 : h ≤ f+g+i+j)
    (h9 : h+l+m+n ≤ f+g+i+j+k+o)
    (h10 : h+l ≤ f+g+i+j+k)
    (h11 : f ≤ c+d+e+g+h)
    (h12 : f+j ≤ c+d+e+g+h+i+k+l+m)
    (h13 : b+c+d ≤ a+e+f)
    (h14 : b+c+d+h ≤ a+e+f+g+i+j)
    (h15 : b+c+d+h+l+m+n ≤ a+e+f+g+i+j+k+o)
    (h16 : b+c+d+h+l ≤ a+e+f+g+i+j+k)
    (h17 : b ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o]) := by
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
  have s5 := step s4 (pk2 l m n) o
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have hs := finish s5
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout2212 (a b c d e f g h i j k l m n o : ℕ)
    (h0 : d ≤ e+f+g)
    (h1 : d+j ≤ e+f+g+h+i+k+l+m)
    (h2 : h ≤ i+j)
    (h3 : h+l+m+n ≤ i+j+k+o)
    (h4 : h+l ≤ i+j+k)
    (h5 : n ≤ o)
    (h6 : l+m+n ≤ j+k+o)
    (h7 : l ≤ j+k)
    (h8 : j ≤ g+h+i+k+l+m)
    (h9 : f+g+h ≤ c+d+e+i+j)
    (h10 : f+g+h+l+m+n ≤ c+d+e+i+j+k+o)
    (h11 : f+g+h+l ≤ c+d+e+i+j+k)
    (h12 : f ≤ c+d+e)
    (h13 : b+c+d ≤ a+e+f+g)
    (h14 : b+c+d+j ≤ a+e+f+g+h+i+k+l+m)
    (h15 : b ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o]) := by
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
  have s4 := step s3 (pk2 l m n) o
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have hs := finish s4
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout3112 (a b c d e f g h i j k l m n o : ℕ)
    (h0 : e+f ≤ g+h)
    (h1 : e+f+j ≤ g+h+i+k+l+m)
    (h2 : n ≤ o)
    (h3 : l+m+n ≤ j+k+o)
    (h4 : l ≤ j+k)
    (h5 : j ≤ h+i+k+l+m)
    (h6 : h ≤ d+e+f+g+i+j)
    (h7 : h+l+m+n ≤ d+e+f+g+i+j+k+o)
    (h8 : h+l ≤ d+e+f+g+i+j+k)
    (h9 : b+c+d+e+f ≤ a+g+h)
    (h10 : b+c+d+e+f+j ≤ a+g+h+i+k+l+m)
    (h11 : b+c ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o]) := by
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
  have s4 := step s3 (pk2 l m n) o
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have hs := finish s4
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout43 (a b c d e f g h i j k l m n o : ℕ)
    (h0 : f+g+h ≤ i+j+k+l)
    (h1 : m+n ≤ o)
    (h2 : j+k+l+m+n ≤ e+f+g+h+i+o)
    (h3 : j+k ≤ e+f+g+h+i)
    (h4 : b+c+d+e+f+g+h ≤ a+i+j+k+l)
    (h5 : b+c+d ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk4 b c d e f g h) i
    (first_high (by omega))
    (first_low (by omega))
  have s2 := step s1 (pk3 j k l m n) o
    (first_high (high (by omega) (by omega)))
    (first_low (low (by omega) (by omega) (by omega)))
  have hs := finish s2
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (by omega)))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout112211 (a b c d e f g h i j k l m n o p q : ℕ)
    (h0 : h ≤ i+j+k)
    (h1 : h+n ≤ i+j+k+l+m+o+p)
    (h2 : l ≤ m+n)
    (h3 : l+p ≤ m+n+o+q)
    (h4 : p ≤ n+o+q)
    (h5 : n ≤ k+l+m+o+p)
    (h6 : j+k+l ≤ g+h+i+m+n)
    (h7 : j+k+l+p ≤ g+h+i+m+n+o+q)
    (h8 : j ≤ g+h+i)
    (h9 : f+g+h ≤ d+e+i+j+k)
    (h10 : f+g+h+n ≤ d+e+i+j+k+l+m+o+p)
    (h11 : f ≤ d+e)
    (h12 : d ≤ b+c+e+f+g)
    (h13 : d+j+k+l ≤ b+c+e+f+g+h+i+m+n)
    (h14 : d+j+k+l+p ≤ b+c+e+f+g+h+i+m+n+o+q)
    (h15 : d+j ≤ b+c+e+f+g+h+i)
    (h16 : b ≤ a+c+d)
    (h17 : b+f+g+h ≤ a+c+d+e+i+j+k)
    (h18 : b+f+g+h+n ≤ a+c+d+e+i+j+k+l+m+o+p)
    (h19 : b+f ≤ a+c+d+e)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q]) := by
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
  have hs := finish s6
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout1223 (a b c d e f g h i j k l m n o p q : ℕ)
    (h0 : f ≤ g+h+i)
    (h1 : f+l+m+n+o+p ≤ g+h+i+j+k+q)
    (h2 : f+l+m ≤ g+h+i+j+k)
    (h3 : j ≤ k+l+m+n)
    (h4 : o+p ≤ q)
    (h5 : l+m+n+o+p ≤ i+j+k+q)
    (h6 : l+m ≤ i+j+k)
    (h7 : h+i+j ≤ e+f+g+k+l+m+n)
    (h8 : h ≤ e+f+g)
    (h9 : d+e+f ≤ b+c+g+h+i)
    (h10 : d+e+f+l+m+n+o+p ≤ b+c+g+h+i+j+k+q)
    (h11 : d+e+f+l+m ≤ b+c+g+h+i+j+k)
    (h12 : d ≤ b+c)
    (h13 : b ≤ a+c+d+e)
    (h14 : b+h+i+j ≤ a+c+d+e+f+g+k+l+m+n)
    (h15 : b+h ≤ a+c+d+e+f+g)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q]) := by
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
  have s4 := step s3 (pk3 l m n o p) q
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have hs := finish s4
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout21122 (a b c d e f g h i j k l m n o p q : ℕ)
    (h0 : d ≤ e+f)
    (h1 : d+h ≤ e+f+g+i+j+k)
    (h2 : d+h+n+o+p ≤ e+f+g+i+j+k+l+m+q)
    (h3 : d+h+n ≤ e+f+g+i+j+k+l+m)
    (h4 : l ≤ m+n+o)
    (h5 : p ≤ q)
    (h6 : n+o+p ≤ k+l+m+q)
    (h7 : n ≤ k+l+m)
    (h8 : j+k+l ≤ h+i+m+n+o)
    (h9 : j ≤ h+i)
    (h10 : h ≤ f+g+i+j+k)
    (h11 : h+n+o+p ≤ f+g+i+j+k+l+m+q)
    (h12 : h+n ≤ f+g+i+j+k+l+m)
    (h13 : f ≤ c+d+e+g+h)
    (h14 : f+j+k+l ≤ c+d+e+g+h+i+m+n+o)
    (h15 : f+j ≤ c+d+e+g+h+i)
    (h16 : b+c+d ≤ a+e+f)
    (h17 : b+c+d+h ≤ a+e+f+g+i+j+k)
    (h18 : b+c+d+h+n+o+p ≤ a+e+f+g+i+j+k+l+m+q)
    (h19 : b+c+d+h+n ≤ a+e+f+g+i+j+k+l+m)
    (h20 : b ≤ a)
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
lemma layout221111 (a b c d e f g h i j k l m n o p q : ℕ)
    (h0 : d ≤ e+f+g)
    (h1 : d+j ≤ e+f+g+h+i+k+l)
    (h2 : d+j+n ≤ e+f+g+h+i+k+l+m+o+p)
    (h3 : h ≤ i+j)
    (h4 : h+l ≤ i+j+k+m+n)
    (h5 : h+l+p ≤ i+j+k+m+n+o+q)
    (h6 : p ≤ n+o+q)
    (h7 : n ≤ l+m+o+p)
    (h8 : l ≤ j+k+m+n)
    (h9 : l+p ≤ j+k+m+n+o+q)
    (h10 : j ≤ g+h+i+k+l)
    (h11 : j+n ≤ g+h+i+k+l+m+o+p)
    (h12 : f+g+h ≤ c+d+e+i+j)
    (h13 : f+g+h+l ≤ c+d+e+i+j+k+m+n)
    (h14 : f+g+h+l+p ≤ c+d+e+i+j+k+m+n+o+q)
    (h15 : f ≤ c+d+e)
    (h16 : b+c+d ≤ a+e+f+g)
    (h17 : b+c+d+j ≤ a+e+f+g+h+i+k+l)
    (h18 : b+c+d+j+n ≤ a+e+f+g+h+i+k+l+m+o+p)
    (h19 : b ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q]) := by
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
  have hs := finish s6
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout3212 (a b c d e f g h i j k l m n o p q : ℕ)
    (h0 : e+f ≤ g+h+i)
    (h1 : e+f+l ≤ g+h+i+j+k+m+n+o)
    (h2 : j ≤ k+l)
    (h3 : j+n+o+p ≤ k+l+m+q)
    (h4 : j+n ≤ k+l+m)
    (h5 : p ≤ q)
    (h6 : n+o+p ≤ l+m+q)
    (h7 : n ≤ l+m)
    (h8 : l ≤ i+j+k+m+n+o)
    (h9 : h+i+j ≤ d+e+f+g+k+l)
    (h10 : h+i+j+n+o+p ≤ d+e+f+g+k+l+m+q)
    (h11 : h+i+j+n ≤ d+e+f+g+k+l+m)
    (h12 : h ≤ d+e+f+g)
    (h13 : b+c+d+e+f ≤ a+g+h+i)
    (h14 : b+c+d+e+f+l ≤ a+g+h+i+j+k+m+n+o)
    (h15 : b+c ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q]) := by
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
  have s4 := step s3 (pk2 n o p) q
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have hs := finish s4
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout62 (a b c d e f g h i j k l m n o p q : ℕ)
    (h0 : h+i+j+k+l ≤ m+n+o)
    (h1 : p ≤ q)
    (h2 : n+o+p ≤ g+h+i+j+k+l+m+q)
    (h3 : n ≤ g+h+i+j+k+l+m)
    (h4 : b+c+d+e+f+g+h+i+j+k+l ≤ a+m+n+o)
    (h5 : b+c+d+e+f ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk6 b c d e f g h i j k l) m
    (first_high (by omega))
    (first_low (by omega))
  have s2 := step s1 (pk2 n o p) q
    (first_high (high (by omega) (by omega)))
    (first_low (low (by omega) (by omega) (by omega)))
  have hs := finish s2
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (by omega)))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout1111122 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : n ≤ o+p+q)
    (h1 : r ≤ s)
    (h2 : p+q+r ≤ m+n+o+s)
    (h3 : p ≤ m+n+o)
    (h4 : l+m+n ≤ j+k+o+p+q)
    (h5 : l ≤ j+k)
    (h6 : j ≤ h+i+k+l+m)
    (h7 : j+p+q+r ≤ h+i+k+l+m+n+o+s)
    (h8 : j+p ≤ h+i+k+l+m+n+o)
    (h9 : h ≤ f+g+i+j)
    (h10 : h+l+m+n ≤ f+g+i+j+k+o+p+q)
    (h11 : h+l ≤ f+g+i+j+k)
    (h12 : f ≤ d+e+g+h)
    (h13 : f+j ≤ d+e+g+h+i+k+l+m)
    (h14 : f+j+p+q+r ≤ d+e+g+h+i+k+l+m+n+o+s)
    (h15 : f+j+p ≤ d+e+g+h+i+k+l+m+n+o)
    (h16 : d ≤ b+c+e+f)
    (h17 : d+h ≤ b+c+e+f+g+i+j)
    (h18 : d+h+l+m+n ≤ b+c+e+f+g+i+j+k+o+p+q)
    (h19 : d+h+l ≤ b+c+e+f+g+i+j+k)
    (h20 : b ≤ a+c+d)
    (h21 : b+f ≤ a+c+d+e+g+h)
    (h22 : b+f+j ≤ a+c+d+e+g+h+i+k+l+m)
    (h23 : b+f+j+p+q+r ≤ a+c+d+e+g+h+i+k+l+m+n+o+s)
    (h24 : b+f+j+p ≤ a+c+d+e+g+h+i+k+l+m+n+o)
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
  have s6 := step s5 (pk2 l m n) o
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))))
  have s7 := step s6 (pk2 p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))))
  have hs := finish s7
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout111132 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : m+n ≤ o+p+q)
    (h1 : r ≤ s)
    (h2 : p+q+r ≤ l+m+n+o+s)
    (h3 : p ≤ l+m+n+o)
    (h4 : j+k+l+m+n ≤ h+i+o+p+q)
    (h5 : j+k ≤ h+i)
    (h6 : h ≤ f+g+i+j+k+l)
    (h7 : h+p+q+r ≤ f+g+i+j+k+l+m+n+o+s)
    (h8 : h+p ≤ f+g+i+j+k+l+m+n+o)
    (h9 : f ≤ d+e+g+h)
    (h10 : f+j+k+l+m+n ≤ d+e+g+h+i+o+p+q)
    (h11 : f+j+k ≤ d+e+g+h+i)
    (h12 : d ≤ b+c+e+f)
    (h13 : d+h ≤ b+c+e+f+g+i+j+k+l)
    (h14 : d+h+p+q+r ≤ b+c+e+f+g+i+j+k+l+m+n+o+s)
    (h15 : d+h+p ≤ b+c+e+f+g+i+j+k+l+m+n+o)
    (h16 : b ≤ a+c+d)
    (h17 : b+f ≤ a+c+d+e+g+h)
    (h18 : b+f+j+k+l+m+n ≤ a+c+d+e+g+h+i+o+p+q)
    (h19 : b+f+j+k ≤ a+c+d+e+g+h+i)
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
  have s5 := step s4 (pk3 j k l m n) o
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have s6 := step s5 (pk2 p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))))
  have hs := finish s6
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout111222 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : j ≤ k+l+m)
    (h1 : j+p+q+r ≤ k+l+m+n+o+s)
    (h2 : j+p ≤ k+l+m+n+o)
    (h3 : n ≤ o+p+q)
    (h4 : r ≤ s)
    (h5 : p+q+r ≤ m+n+o+s)
    (h6 : p ≤ m+n+o)
    (h7 : l+m+n ≤ i+j+k+o+p+q)
    (h8 : l ≤ i+j+k)
    (h9 : h+i+j ≤ f+g+k+l+m)
    (h10 : h+i+j+p+q+r ≤ f+g+k+l+m+n+o+s)
    (h11 : h+i+j+p ≤ f+g+k+l+m+n+o)
    (h12 : h ≤ f+g)
    (h13 : f ≤ d+e+g+h+i)
    (h14 : f+l+m+n ≤ d+e+g+h+i+j+k+o+p+q)
    (h15 : f+l ≤ d+e+g+h+i+j+k)
    (h16 : d ≤ b+c+e+f)
    (h17 : d+h+i+j ≤ b+c+e+f+g+k+l+m)
    (h18 : d+h+i+j+p+q+r ≤ b+c+e+f+g+k+l+m+n+o+s)
    (h19 : d+h+i+j+p ≤ b+c+e+f+g+k+l+m+n+o)
    (h20 : d+h ≤ b+c+e+f+g)
    (h21 : b ≤ a+c+d)
    (h22 : b+f ≤ a+c+d+e+g+h+i)
    (h23 : b+f+l+m+n ≤ a+c+d+e+g+h+i+j+k+o+p+q)
    (h24 : b+f+l ≤ a+c+d+e+g+h+i+j+k)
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
  have s5 := step s4 (pk2 l m n) o
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have s6 := step s5 (pk2 p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))))
  have hs := finish s6
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout11142 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : l+m+n ≤ o+p+q)
    (h1 : r ≤ s)
    (h2 : p+q+r ≤ k+l+m+n+o+s)
    (h3 : p ≤ k+l+m+n+o)
    (h4 : h+i+j+k+l+m+n ≤ f+g+o+p+q)
    (h5 : h+i+j ≤ f+g)
    (h6 : f ≤ d+e+g+h+i+j+k)
    (h7 : f+p+q+r ≤ d+e+g+h+i+j+k+l+m+n+o+s)
    (h8 : f+p ≤ d+e+g+h+i+j+k+l+m+n+o)
    (h9 : d ≤ b+c+e+f)
    (h10 : d+h+i+j+k+l+m+n ≤ b+c+e+f+g+o+p+q)
    (h11 : d+h+i+j ≤ b+c+e+f+g)
    (h12 : b ≤ a+c+d)
    (h13 : b+f ≤ a+c+d+e+g+h+i+j+k)
    (h14 : b+f+p+q+r ≤ a+c+d+e+g+h+i+j+k+l+m+n+o+s)
    (h15 : b+f+p ≤ a+c+d+e+g+h+i+j+k+l+m+n+o)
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
  have s4 := step s3 (pk4 h i j k l m n) o
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have s5 := step s4 (pk2 p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have hs := finish s5
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout112122 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : h ≤ i+j)
    (h1 : h+l+m+n ≤ i+j+k+o+p+q)
    (h2 : h+l ≤ i+j+k)
    (h3 : n ≤ o+p+q)
    (h4 : r ≤ s)
    (h5 : p+q+r ≤ m+n+o+s)
    (h6 : p ≤ m+n+o)
    (h7 : l+m+n ≤ j+k+o+p+q)
    (h8 : l ≤ j+k)
    (h9 : j ≤ g+h+i+k+l+m)
    (h10 : j+p+q+r ≤ g+h+i+k+l+m+n+o+s)
    (h11 : j+p ≤ g+h+i+k+l+m+n+o)
    (h12 : f+g+h ≤ d+e+i+j)
    (h13 : f+g+h+l+m+n ≤ d+e+i+j+k+o+p+q)
    (h14 : f+g+h+l ≤ d+e+i+j+k)
    (h15 : f ≤ d+e)
    (h16 : d ≤ b+c+e+f+g)
    (h17 : d+j ≤ b+c+e+f+g+h+i+k+l+m)
    (h18 : d+j+p+q+r ≤ b+c+e+f+g+h+i+k+l+m+n+o+s)
    (h19 : d+j+p ≤ b+c+e+f+g+h+i+k+l+m+n+o)
    (h20 : b ≤ a+c+d)
    (h21 : b+f+g+h ≤ a+c+d+e+i+j)
    (h22 : b+f+g+h+l+m+n ≤ a+c+d+e+i+j+k+o+p+q)
    (h23 : b+f+g+h+l ≤ a+c+d+e+i+j+k)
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
  have s5 := step s4 (pk2 l m n) o
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have s6 := step s5 (pk2 p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))))
  have hs := finish s6
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout11232 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : h ≤ i+j+k+l)
    (h1 : h+p+q+r ≤ i+j+k+l+m+n+o+s)
    (h2 : h+p ≤ i+j+k+l+m+n+o)
    (h3 : m+n ≤ o+p+q)
    (h4 : r ≤ s)
    (h5 : p+q+r ≤ l+m+n+o+s)
    (h6 : p ≤ l+m+n+o)
    (h7 : j+k+l+m+n ≤ g+h+i+o+p+q)
    (h8 : j+k ≤ g+h+i)
    (h9 : f+g+h ≤ d+e+i+j+k+l)
    (h10 : f+g+h+p+q+r ≤ d+e+i+j+k+l+m+n+o+s)
    (h11 : f+g+h+p ≤ d+e+i+j+k+l+m+n+o)
    (h12 : f ≤ d+e)
    (h13 : d ≤ b+c+e+f+g)
    (h14 : d+j+k+l+m+n ≤ b+c+e+f+g+h+i+o+p+q)
    (h15 : d+j+k ≤ b+c+e+f+g+h+i)
    (h16 : b ≤ a+c+d)
    (h17 : b+f+g+h ≤ a+c+d+e+i+j+k+l)
    (h18 : b+f+g+h+p+q+r ≤ a+c+d+e+i+j+k+l+m+n+o+s)
    (h19 : b+f+g+h+p ≤ a+c+d+e+i+j+k+l+m+n+o)
    (h20 : b+f ≤ a+c+d+e)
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
  have s4 := step s3 (pk3 j k l m n) o
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have s5 := step s4 (pk2 p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have hs := finish s5
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout11322 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : i+j ≤ k+l+m)
    (h1 : i+j+p+q+r ≤ k+l+m+n+o+s)
    (h2 : i+j+p ≤ k+l+m+n+o)
    (h3 : n ≤ o+p+q)
    (h4 : r ≤ s)
    (h5 : p+q+r ≤ m+n+o+s)
    (h6 : p ≤ m+n+o)
    (h7 : l+m+n ≤ h+i+j+k+o+p+q)
    (h8 : l ≤ h+i+j+k)
    (h9 : f+g+h+i+j ≤ d+e+k+l+m)
    (h10 : f+g+h+i+j+p+q+r ≤ d+e+k+l+m+n+o+s)
    (h11 : f+g+h+i+j+p ≤ d+e+k+l+m+n+o)
    (h12 : f+g ≤ d+e)
    (h13 : d ≤ b+c+e+f+g+h)
    (h14 : d+l+m+n ≤ b+c+e+f+g+h+i+j+k+o+p+q)
    (h15 : d+l ≤ b+c+e+f+g+h+i+j+k)
    (h16 : b ≤ a+c+d)
    (h17 : b+f+g+h+i+j ≤ a+c+d+e+k+l+m)
    (h18 : b+f+g+h+i+j+p+q+r ≤ a+c+d+e+k+l+m+n+o+s)
    (h19 : b+f+g+h+i+j+p ≤ a+c+d+e+k+l+m+n+o)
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
  have s4 := step s3 (pk2 l m n) o
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have s5 := step s4 (pk2 p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have hs := finish s5
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout1152 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : k+l+m+n ≤ o+p+q)
    (h1 : r ≤ s)
    (h2 : p+q+r ≤ j+k+l+m+n+o+s)
    (h3 : p ≤ j+k+l+m+n+o)
    (h4 : f+g+h+i+j+k+l+m+n ≤ d+e+o+p+q)
    (h5 : f+g+h+i ≤ d+e)
    (h6 : d ≤ b+c+e+f+g+h+i+j)
    (h7 : d+p+q+r ≤ b+c+e+f+g+h+i+j+k+l+m+n+o+s)
    (h8 : d+p ≤ b+c+e+f+g+h+i+j+k+l+m+n+o)
    (h9 : b ≤ a+c+d)
    (h10 : b+f+g+h+i+j+k+l+m+n ≤ a+c+d+e+o+p+q)
    (h11 : b+f+g+h+i ≤ a+c+d+e)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk1 b) c
    (Nat.zero_le _)
    (first_low (by omega))
  have s2 := step s1 (pk1 d) e
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (by omega)))
  have s3 := step s2 (pk5 f g h i j k l m n) o
    (first_high (high (by omega) (low (by omega) (by omega) (by omega))))
    (first_low (low (by omega) (by omega) (high (by omega) (by omega))))
  have s4 := step s3 (pk2 p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have hs := finish s4
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout121122 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : f ≤ g+h)
    (h1 : f+j ≤ g+h+i+k+l+m)
    (h2 : f+j+p+q+r ≤ g+h+i+k+l+m+n+o+s)
    (h3 : f+j+p ≤ g+h+i+k+l+m+n+o)
    (h4 : n ≤ o+p+q)
    (h5 : r ≤ s)
    (h6 : p+q+r ≤ m+n+o+s)
    (h7 : p ≤ m+n+o)
    (h8 : l+m+n ≤ j+k+o+p+q)
    (h9 : l ≤ j+k)
    (h10 : j ≤ h+i+k+l+m)
    (h11 : j+p+q+r ≤ h+i+k+l+m+n+o+s)
    (h12 : j+p ≤ h+i+k+l+m+n+o)
    (h13 : h ≤ e+f+g+i+j)
    (h14 : h+l+m+n ≤ e+f+g+i+j+k+o+p+q)
    (h15 : h+l ≤ e+f+g+i+j+k)
    (h16 : d+e+f ≤ b+c+g+h)
    (h17 : d+e+f+j ≤ b+c+g+h+i+k+l+m)
    (h18 : d+e+f+j+p+q+r ≤ b+c+g+h+i+k+l+m+n+o+s)
    (h19 : d+e+f+j+p ≤ b+c+g+h+i+k+l+m+n+o)
    (h20 : d ≤ b+c)
    (h21 : b ≤ a+c+d+e)
    (h22 : b+h ≤ a+c+d+e+f+g+i+j)
    (h23 : b+h+l+m+n ≤ a+c+d+e+f+g+i+j+k+o+p+q)
    (h24 : b+h+l ≤ a+c+d+e+f+g+i+j+k)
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
  have s5 := step s4 (pk2 l m n) o
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have s6 := step s5 (pk2 p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))))
  have hs := finish s6
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout12132 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : f ≤ g+h)
    (h1 : f+j+k+l+m+n ≤ g+h+i+o+p+q)
    (h2 : f+j+k ≤ g+h+i)
    (h3 : m+n ≤ o+p+q)
    (h4 : r ≤ s)
    (h5 : p+q+r ≤ l+m+n+o+s)
    (h6 : p ≤ l+m+n+o)
    (h7 : j+k+l+m+n ≤ h+i+o+p+q)
    (h8 : j+k ≤ h+i)
    (h9 : h ≤ e+f+g+i+j+k+l)
    (h10 : h+p+q+r ≤ e+f+g+i+j+k+l+m+n+o+s)
    (h11 : h+p ≤ e+f+g+i+j+k+l+m+n+o)
    (h12 : d+e+f ≤ b+c+g+h)
    (h13 : d+e+f+j+k+l+m+n ≤ b+c+g+h+i+o+p+q)
    (h14 : d+e+f+j+k ≤ b+c+g+h+i)
    (h15 : d ≤ b+c)
    (h16 : b ≤ a+c+d+e)
    (h17 : b+h ≤ a+c+d+e+f+g+i+j+k+l)
    (h18 : b+h+p+q+r ≤ a+c+d+e+f+g+i+j+k+l+m+n+o+s)
    (h19 : b+h+p ≤ a+c+d+e+f+g+i+j+k+l+m+n+o)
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
  have s4 := step s3 (pk3 j k l m n) o
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have s5 := step s4 (pk2 p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have hs := finish s5
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout12222 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : f ≤ g+h+i)
    (h1 : f+l+m+n ≤ g+h+i+j+k+o+p+q)
    (h2 : f+l ≤ g+h+i+j+k)
    (h3 : j ≤ k+l+m)
    (h4 : j+p+q+r ≤ k+l+m+n+o+s)
    (h5 : j+p ≤ k+l+m+n+o)
    (h6 : n ≤ o+p+q)
    (h7 : r ≤ s)
    (h8 : p+q+r ≤ m+n+o+s)
    (h9 : p ≤ m+n+o)
    (h10 : l+m+n ≤ i+j+k+o+p+q)
    (h11 : l ≤ i+j+k)
    (h12 : h+i+j ≤ e+f+g+k+l+m)
    (h13 : h+i+j+p+q+r ≤ e+f+g+k+l+m+n+o+s)
    (h14 : h+i+j+p ≤ e+f+g+k+l+m+n+o)
    (h15 : h ≤ e+f+g)
    (h16 : d+e+f ≤ b+c+g+h+i)
    (h17 : d+e+f+l+m+n ≤ b+c+g+h+i+j+k+o+p+q)
    (h18 : d+e+f+l ≤ b+c+g+h+i+j+k)
    (h19 : d ≤ b+c)
    (h20 : b ≤ a+c+d+e)
    (h21 : b+h+i+j ≤ a+c+d+e+f+g+k+l+m)
    (h22 : b+h+i+j+p+q+r ≤ a+c+d+e+f+g+k+l+m+n+o+s)
    (h23 : b+h+i+j+p ≤ a+c+d+e+f+g+k+l+m+n+o)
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
  have s4 := step s3 (pk2 l m n) o
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have s5 := step s4 (pk2 p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have hs := finish s5
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout1242 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : f ≤ g+h+i+j+k)
    (h1 : f+p+q+r ≤ g+h+i+j+k+l+m+n+o+s)
    (h2 : f+p ≤ g+h+i+j+k+l+m+n+o)
    (h3 : l+m+n ≤ o+p+q)
    (h4 : r ≤ s)
    (h5 : p+q+r ≤ k+l+m+n+o+s)
    (h6 : p ≤ k+l+m+n+o)
    (h7 : h+i+j+k+l+m+n ≤ e+f+g+o+p+q)
    (h8 : h+i+j ≤ e+f+g)
    (h9 : d+e+f ≤ b+c+g+h+i+j+k)
    (h10 : d+e+f+p+q+r ≤ b+c+g+h+i+j+k+l+m+n+o+s)
    (h11 : d+e+f+p ≤ b+c+g+h+i+j+k+l+m+n+o)
    (h12 : d ≤ b+c)
    (h13 : b ≤ a+c+d+e)
    (h14 : b+h+i+j+k+l+m+n ≤ a+c+d+e+f+g+o+p+q)
    (h15 : b+h+i+j ≤ a+c+d+e+f+g)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk1 b) c
    (Nat.zero_le _)
    (first_low (by omega))
  have s2 := step s1 (pk2 d e f) g
    (first_high (high (by omega) (by omega)))
    (first_low (low (by omega) (by omega) (by omega)))
  have s3 := step s2 (pk4 h i j k l m n) o
    (first_high (high (by omega) (low (by omega) (by omega) (by omega))))
    (first_low (low (by omega) (by omega) (high (by omega) (by omega))))
  have s4 := step s3 (pk2 p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have hs := finish s4
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout13122 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : g+h ≤ i+j)
    (h1 : g+h+l+m+n ≤ i+j+k+o+p+q)
    (h2 : g+h+l ≤ i+j+k)
    (h3 : n ≤ o+p+q)
    (h4 : r ≤ s)
    (h5 : p+q+r ≤ m+n+o+s)
    (h6 : p ≤ m+n+o)
    (h7 : l+m+n ≤ j+k+o+p+q)
    (h8 : l ≤ j+k)
    (h9 : j ≤ f+g+h+i+k+l+m)
    (h10 : j+p+q+r ≤ f+g+h+i+k+l+m+n+o+s)
    (h11 : j+p ≤ f+g+h+i+k+l+m+n+o)
    (h12 : d+e+f+g+h ≤ b+c+i+j)
    (h13 : d+e+f+g+h+l+m+n ≤ b+c+i+j+k+o+p+q)
    (h14 : d+e+f+g+h+l ≤ b+c+i+j+k)
    (h15 : d+e ≤ b+c)
    (h16 : b ≤ a+c+d+e+f)
    (h17 : b+j ≤ a+c+d+e+f+g+h+i+k+l+m)
    (h18 : b+j+p+q+r ≤ a+c+d+e+f+g+h+i+k+l+m+n+o+s)
    (h19 : b+j+p ≤ a+c+d+e+f+g+h+i+k+l+m+n+o)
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
  have s4 := step s3 (pk2 l m n) o
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have s5 := step s4 (pk2 p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have hs := finish s5
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout1332 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : g+h ≤ i+j+k+l)
    (h1 : g+h+p+q+r ≤ i+j+k+l+m+n+o+s)
    (h2 : g+h+p ≤ i+j+k+l+m+n+o)
    (h3 : m+n ≤ o+p+q)
    (h4 : r ≤ s)
    (h5 : p+q+r ≤ l+m+n+o+s)
    (h6 : p ≤ l+m+n+o)
    (h7 : j+k+l+m+n ≤ f+g+h+i+o+p+q)
    (h8 : j+k ≤ f+g+h+i)
    (h9 : d+e+f+g+h ≤ b+c+i+j+k+l)
    (h10 : d+e+f+g+h+p+q+r ≤ b+c+i+j+k+l+m+n+o+s)
    (h11 : d+e+f+g+h+p ≤ b+c+i+j+k+l+m+n+o)
    (h12 : d+e ≤ b+c)
    (h13 : b ≤ a+c+d+e+f)
    (h14 : b+j+k+l+m+n ≤ a+c+d+e+f+g+h+i+o+p+q)
    (h15 : b+j+k ≤ a+c+d+e+f+g+h+i)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk1 b) c
    (Nat.zero_le _)
    (first_low (by omega))
  have s2 := step s1 (pk3 d e f g h) i
    (first_high (high (by omega) (by omega)))
    (first_low (low (by omega) (by omega) (by omega)))
  have s3 := step s2 (pk3 j k l m n) o
    (first_high (high (by omega) (low (by omega) (by omega) (by omega))))
    (first_low (low (by omega) (by omega) (high (by omega) (by omega))))
  have s4 := step s3 (pk2 p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have hs := finish s4
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout1422 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : h+i+j ≤ k+l+m)
    (h1 : h+i+j+p+q+r ≤ k+l+m+n+o+s)
    (h2 : h+i+j+p ≤ k+l+m+n+o)
    (h3 : n ≤ o+p+q)
    (h4 : r ≤ s)
    (h5 : p+q+r ≤ m+n+o+s)
    (h6 : p ≤ m+n+o)
    (h7 : l+m+n ≤ g+h+i+j+k+o+p+q)
    (h8 : l ≤ g+h+i+j+k)
    (h9 : d+e+f+g+h+i+j ≤ b+c+k+l+m)
    (h10 : d+e+f+g+h+i+j+p+q+r ≤ b+c+k+l+m+n+o+s)
    (h11 : d+e+f+g+h+i+j+p ≤ b+c+k+l+m+n+o)
    (h12 : d+e+f ≤ b+c)
    (h13 : b ≤ a+c+d+e+f+g)
    (h14 : b+l+m+n ≤ a+c+d+e+f+g+h+i+j+k+o+p+q)
    (h15 : b+l ≤ a+c+d+e+f+g+h+i+j+k)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s]) := by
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
  have s4 := step s3 (pk2 p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have hs := finish s4
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout162 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : j+k+l+m+n ≤ o+p+q)
    (h1 : r ≤ s)
    (h2 : p+q+r ≤ i+j+k+l+m+n+o+s)
    (h3 : p ≤ i+j+k+l+m+n+o)
    (h4 : d+e+f+g+h+i+j+k+l+m+n ≤ b+c+o+p+q)
    (h5 : d+e+f+g+h ≤ b+c)
    (h6 : b ≤ a+c+d+e+f+g+h+i)
    (h7 : b+p+q+r ≤ a+c+d+e+f+g+h+i+j+k+l+m+n+o+s)
    (h8 : b+p ≤ a+c+d+e+f+g+h+i+j+k+l+m+n+o)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk1 b) c
    (Nat.zero_le _)
    (first_low (by omega))
  have s2 := step s1 (pk6 d e f g h i j k l m n) o
    (first_high (high (by omega) (by omega)))
    (first_low (low (by omega) (by omega) (by omega)))
  have s3 := step s2 (pk2 p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (by omega))))
    (first_low (low (by omega) (by omega) (high (by omega) (by omega))))
  have hs := finish s3
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout211122 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : d ≤ e+f)
    (h1 : d+h ≤ e+f+g+i+j)
    (h2 : d+h+l+m+n ≤ e+f+g+i+j+k+o+p+q)
    (h3 : d+h+l ≤ e+f+g+i+j+k)
    (h4 : n ≤ o+p+q)
    (h5 : r ≤ s)
    (h6 : p+q+r ≤ m+n+o+s)
    (h7 : p ≤ m+n+o)
    (h8 : l+m+n ≤ j+k+o+p+q)
    (h9 : l ≤ j+k)
    (h10 : j ≤ h+i+k+l+m)
    (h11 : j+p+q+r ≤ h+i+k+l+m+n+o+s)
    (h12 : j+p ≤ h+i+k+l+m+n+o)
    (h13 : h ≤ f+g+i+j)
    (h14 : h+l+m+n ≤ f+g+i+j+k+o+p+q)
    (h15 : h+l ≤ f+g+i+j+k)
    (h16 : f ≤ c+d+e+g+h)
    (h17 : f+j ≤ c+d+e+g+h+i+k+l+m)
    (h18 : f+j+p+q+r ≤ c+d+e+g+h+i+k+l+m+n+o+s)
    (h19 : f+j+p ≤ c+d+e+g+h+i+k+l+m+n+o)
    (h20 : b+c+d ≤ a+e+f)
    (h21 : b+c+d+h ≤ a+e+f+g+i+j)
    (h22 : b+c+d+h+l+m+n ≤ a+e+f+g+i+j+k+o+p+q)
    (h23 : b+c+d+h+l ≤ a+e+f+g+i+j+k)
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
  have s5 := step s4 (pk2 l m n) o
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have s6 := step s5 (pk2 p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))))
  have hs := finish s6
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout21132 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : d ≤ e+f)
    (h1 : d+h ≤ e+f+g+i+j+k+l)
    (h2 : d+h+p+q+r ≤ e+f+g+i+j+k+l+m+n+o+s)
    (h3 : d+h+p ≤ e+f+g+i+j+k+l+m+n+o)
    (h4 : m+n ≤ o+p+q)
    (h5 : r ≤ s)
    (h6 : p+q+r ≤ l+m+n+o+s)
    (h7 : p ≤ l+m+n+o)
    (h8 : j+k+l+m+n ≤ h+i+o+p+q)
    (h9 : j+k ≤ h+i)
    (h10 : h ≤ f+g+i+j+k+l)
    (h11 : h+p+q+r ≤ f+g+i+j+k+l+m+n+o+s)
    (h12 : h+p ≤ f+g+i+j+k+l+m+n+o)
    (h13 : f ≤ c+d+e+g+h)
    (h14 : f+j+k+l+m+n ≤ c+d+e+g+h+i+o+p+q)
    (h15 : f+j+k ≤ c+d+e+g+h+i)
    (h16 : b+c+d ≤ a+e+f)
    (h17 : b+c+d+h ≤ a+e+f+g+i+j+k+l)
    (h18 : b+c+d+h+p+q+r ≤ a+e+f+g+i+j+k+l+m+n+o+s)
    (h19 : b+c+d+h+p ≤ a+e+f+g+i+j+k+l+m+n+o)
    (h20 : b ≤ a)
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
  have s4 := step s3 (pk3 j k l m n) o
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have s5 := step s4 (pk2 p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have hs := finish s5
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout21222 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : d ≤ e+f)
    (h1 : d+h+i+j ≤ e+f+g+k+l+m)
    (h2 : d+h+i+j+p+q+r ≤ e+f+g+k+l+m+n+o+s)
    (h3 : d+h+i+j+p ≤ e+f+g+k+l+m+n+o)
    (h4 : d+h ≤ e+f+g)
    (h5 : j ≤ k+l+m)
    (h6 : j+p+q+r ≤ k+l+m+n+o+s)
    (h7 : j+p ≤ k+l+m+n+o)
    (h8 : n ≤ o+p+q)
    (h9 : r ≤ s)
    (h10 : p+q+r ≤ m+n+o+s)
    (h11 : p ≤ m+n+o)
    (h12 : l+m+n ≤ i+j+k+o+p+q)
    (h13 : l ≤ i+j+k)
    (h14 : h+i+j ≤ f+g+k+l+m)
    (h15 : h+i+j+p+q+r ≤ f+g+k+l+m+n+o+s)
    (h16 : h+i+j+p ≤ f+g+k+l+m+n+o)
    (h17 : h ≤ f+g)
    (h18 : f ≤ c+d+e+g+h+i)
    (h19 : f+l+m+n ≤ c+d+e+g+h+i+j+k+o+p+q)
    (h20 : f+l ≤ c+d+e+g+h+i+j+k)
    (h21 : b+c+d ≤ a+e+f)
    (h22 : b+c+d+h+i+j ≤ a+e+f+g+k+l+m)
    (h23 : b+c+d+h+i+j+p+q+r ≤ a+e+f+g+k+l+m+n+o+s)
    (h24 : b+c+d+h+i+j+p ≤ a+e+f+g+k+l+m+n+o)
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
  have s4 := step s3 (pk2 l m n) o
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have s5 := step s4 (pk2 p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have hs := finish s5
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout2142 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : d ≤ e+f)
    (h1 : d+h+i+j+k+l+m+n ≤ e+f+g+o+p+q)
    (h2 : d+h+i+j ≤ e+f+g)
    (h3 : l+m+n ≤ o+p+q)
    (h4 : r ≤ s)
    (h5 : p+q+r ≤ k+l+m+n+o+s)
    (h6 : p ≤ k+l+m+n+o)
    (h7 : h+i+j+k+l+m+n ≤ f+g+o+p+q)
    (h8 : h+i+j ≤ f+g)
    (h9 : f ≤ c+d+e+g+h+i+j+k)
    (h10 : f+p+q+r ≤ c+d+e+g+h+i+j+k+l+m+n+o+s)
    (h11 : f+p ≤ c+d+e+g+h+i+j+k+l+m+n+o)
    (h12 : b+c+d ≤ a+e+f)
    (h13 : b+c+d+h+i+j+k+l+m+n ≤ a+e+f+g+o+p+q)
    (h14 : b+c+d+h+i+j ≤ a+e+f+g)
    (h15 : b ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk2 b c d) e
    (first_high (by omega))
    (first_low (by omega))
  have s2 := step s1 (pk1 f) g
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (by omega)))
  have s3 := step s2 (pk4 h i j k l m n) o
    (first_high (high (by omega) (low (by omega) (by omega) (by omega))))
    (first_low (low (by omega) (by omega) (high (by omega) (by omega))))
  have s4 := step s3 (pk2 p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have hs := finish s4
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout22122 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : d ≤ e+f+g)
    (h1 : d+j ≤ e+f+g+h+i+k+l+m)
    (h2 : d+j+p+q+r ≤ e+f+g+h+i+k+l+m+n+o+s)
    (h3 : d+j+p ≤ e+f+g+h+i+k+l+m+n+o)
    (h4 : h ≤ i+j)
    (h5 : h+l+m+n ≤ i+j+k+o+p+q)
    (h6 : h+l ≤ i+j+k)
    (h7 : n ≤ o+p+q)
    (h8 : r ≤ s)
    (h9 : p+q+r ≤ m+n+o+s)
    (h10 : p ≤ m+n+o)
    (h11 : l+m+n ≤ j+k+o+p+q)
    (h12 : l ≤ j+k)
    (h13 : j ≤ g+h+i+k+l+m)
    (h14 : j+p+q+r ≤ g+h+i+k+l+m+n+o+s)
    (h15 : j+p ≤ g+h+i+k+l+m+n+o)
    (h16 : f+g+h ≤ c+d+e+i+j)
    (h17 : f+g+h+l+m+n ≤ c+d+e+i+j+k+o+p+q)
    (h18 : f+g+h+l ≤ c+d+e+i+j+k)
    (h19 : f ≤ c+d+e)
    (h20 : b+c+d ≤ a+e+f+g)
    (h21 : b+c+d+j ≤ a+e+f+g+h+i+k+l+m)
    (h22 : b+c+d+j+p+q+r ≤ a+e+f+g+h+i+k+l+m+n+o+s)
    (h23 : b+c+d+j+p ≤ a+e+f+g+h+i+k+l+m+n+o)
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
  have s4 := step s3 (pk2 l m n) o
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have s5 := step s4 (pk2 p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have hs := finish s5
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout2232 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : d ≤ e+f+g)
    (h1 : d+j+k+l+m+n ≤ e+f+g+h+i+o+p+q)
    (h2 : d+j+k ≤ e+f+g+h+i)
    (h3 : h ≤ i+j+k+l)
    (h4 : h+p+q+r ≤ i+j+k+l+m+n+o+s)
    (h5 : h+p ≤ i+j+k+l+m+n+o)
    (h6 : m+n ≤ o+p+q)
    (h7 : r ≤ s)
    (h8 : p+q+r ≤ l+m+n+o+s)
    (h9 : p ≤ l+m+n+o)
    (h10 : j+k+l+m+n ≤ g+h+i+o+p+q)
    (h11 : j+k ≤ g+h+i)
    (h12 : f+g+h ≤ c+d+e+i+j+k+l)
    (h13 : f+g+h+p+q+r ≤ c+d+e+i+j+k+l+m+n+o+s)
    (h14 : f+g+h+p ≤ c+d+e+i+j+k+l+m+n+o)
    (h15 : f ≤ c+d+e)
    (h16 : b+c+d ≤ a+e+f+g)
    (h17 : b+c+d+j+k+l+m+n ≤ a+e+f+g+h+i+o+p+q)
    (h18 : b+c+d+j+k ≤ a+e+f+g+h+i)
    (h19 : b ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk2 b c d) e
    (first_high (by omega))
    (first_low (by omega))
  have s2 := step s1 (pk2 f g h) i
    (first_high (high (by omega) (by omega)))
    (first_low (low (by omega) (by omega) (by omega)))
  have s3 := step s2 (pk3 j k l m n) o
    (first_high (high (by omega) (low (by omega) (by omega) (by omega))))
    (first_low (low (by omega) (by omega) (high (by omega) (by omega))))
  have s4 := step s3 (pk2 p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have hs := finish s4
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout2322 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : d ≤ e+f+g+h)
    (h1 : d+l+m+n ≤ e+f+g+h+i+j+k+o+p+q)
    (h2 : d+l ≤ e+f+g+h+i+j+k)
    (h3 : i+j ≤ k+l+m)
    (h4 : i+j+p+q+r ≤ k+l+m+n+o+s)
    (h5 : i+j+p ≤ k+l+m+n+o)
    (h6 : n ≤ o+p+q)
    (h7 : r ≤ s)
    (h8 : p+q+r ≤ m+n+o+s)
    (h9 : p ≤ m+n+o)
    (h10 : l+m+n ≤ h+i+j+k+o+p+q)
    (h11 : l ≤ h+i+j+k)
    (h12 : f+g+h+i+j ≤ c+d+e+k+l+m)
    (h13 : f+g+h+i+j+p+q+r ≤ c+d+e+k+l+m+n+o+s)
    (h14 : f+g+h+i+j+p ≤ c+d+e+k+l+m+n+o)
    (h15 : f+g ≤ c+d+e)
    (h16 : b+c+d ≤ a+e+f+g+h)
    (h17 : b+c+d+l+m+n ≤ a+e+f+g+h+i+j+k+o+p+q)
    (h18 : b+c+d+l ≤ a+e+f+g+h+i+j+k)
    (h19 : b ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s]) := by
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
  have s4 := step s3 (pk2 p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have hs := finish s4
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout252 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : d ≤ e+f+g+h+i+j)
    (h1 : d+p+q+r ≤ e+f+g+h+i+j+k+l+m+n+o+s)
    (h2 : d+p ≤ e+f+g+h+i+j+k+l+m+n+o)
    (h3 : k+l+m+n ≤ o+p+q)
    (h4 : r ≤ s)
    (h5 : p+q+r ≤ j+k+l+m+n+o+s)
    (h6 : p ≤ j+k+l+m+n+o)
    (h7 : f+g+h+i+j+k+l+m+n ≤ c+d+e+o+p+q)
    (h8 : f+g+h+i ≤ c+d+e)
    (h9 : b+c+d ≤ a+e+f+g+h+i+j)
    (h10 : b+c+d+p+q+r ≤ a+e+f+g+h+i+j+k+l+m+n+o+s)
    (h11 : b+c+d+p ≤ a+e+f+g+h+i+j+k+l+m+n+o)
    (h12 : b ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk2 b c d) e
    (first_high (by omega))
    (first_low (by omega))
  have s2 := step s1 (pk5 f g h i j k l m n) o
    (first_high (high (by omega) (by omega)))
    (first_low (low (by omega) (by omega) (by omega)))
  have s3 := step s2 (pk2 p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (by omega))))
    (first_low (low (by omega) (by omega) (high (by omega) (by omega))))
  have hs := finish s3
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout31122 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : e+f ≤ g+h)
    (h1 : e+f+j ≤ g+h+i+k+l+m)
    (h2 : e+f+j+p+q+r ≤ g+h+i+k+l+m+n+o+s)
    (h3 : e+f+j+p ≤ g+h+i+k+l+m+n+o)
    (h4 : n ≤ o+p+q)
    (h5 : r ≤ s)
    (h6 : p+q+r ≤ m+n+o+s)
    (h7 : p ≤ m+n+o)
    (h8 : l+m+n ≤ j+k+o+p+q)
    (h9 : l ≤ j+k)
    (h10 : j ≤ h+i+k+l+m)
    (h11 : j+p+q+r ≤ h+i+k+l+m+n+o+s)
    (h12 : j+p ≤ h+i+k+l+m+n+o)
    (h13 : h ≤ d+e+f+g+i+j)
    (h14 : h+l+m+n ≤ d+e+f+g+i+j+k+o+p+q)
    (h15 : h+l ≤ d+e+f+g+i+j+k)
    (h16 : b+c+d+e+f ≤ a+g+h)
    (h17 : b+c+d+e+f+j ≤ a+g+h+i+k+l+m)
    (h18 : b+c+d+e+f+j+p+q+r ≤ a+g+h+i+k+l+m+n+o+s)
    (h19 : b+c+d+e+f+j+p ≤ a+g+h+i+k+l+m+n+o)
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
  have s4 := step s3 (pk2 l m n) o
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have s5 := step s4 (pk2 p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have hs := finish s5
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout3132 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : e+f ≤ g+h)
    (h1 : e+f+j+k+l+m+n ≤ g+h+i+o+p+q)
    (h2 : e+f+j+k ≤ g+h+i)
    (h3 : m+n ≤ o+p+q)
    (h4 : r ≤ s)
    (h5 : p+q+r ≤ l+m+n+o+s)
    (h6 : p ≤ l+m+n+o)
    (h7 : j+k+l+m+n ≤ h+i+o+p+q)
    (h8 : j+k ≤ h+i)
    (h9 : h ≤ d+e+f+g+i+j+k+l)
    (h10 : h+p+q+r ≤ d+e+f+g+i+j+k+l+m+n+o+s)
    (h11 : h+p ≤ d+e+f+g+i+j+k+l+m+n+o)
    (h12 : b+c+d+e+f ≤ a+g+h)
    (h13 : b+c+d+e+f+j+k+l+m+n ≤ a+g+h+i+o+p+q)
    (h14 : b+c+d+e+f+j+k ≤ a+g+h+i)
    (h15 : b+c ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk3 b c d e f) g
    (first_high (by omega))
    (first_low (by omega))
  have s2 := step s1 (pk1 h) i
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (by omega)))
  have s3 := step s2 (pk3 j k l m n) o
    (first_high (high (by omega) (low (by omega) (by omega) (by omega))))
    (first_low (low (by omega) (by omega) (high (by omega) (by omega))))
  have s4 := step s3 (pk2 p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have hs := finish s4
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout3222 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : e+f ≤ g+h+i)
    (h1 : e+f+l+m+n ≤ g+h+i+j+k+o+p+q)
    (h2 : e+f+l ≤ g+h+i+j+k)
    (h3 : j ≤ k+l+m)
    (h4 : j+p+q+r ≤ k+l+m+n+o+s)
    (h5 : j+p ≤ k+l+m+n+o)
    (h6 : n ≤ o+p+q)
    (h7 : r ≤ s)
    (h8 : p+q+r ≤ m+n+o+s)
    (h9 : p ≤ m+n+o)
    (h10 : l+m+n ≤ i+j+k+o+p+q)
    (h11 : l ≤ i+j+k)
    (h12 : h+i+j ≤ d+e+f+g+k+l+m)
    (h13 : h+i+j+p+q+r ≤ d+e+f+g+k+l+m+n+o+s)
    (h14 : h+i+j+p ≤ d+e+f+g+k+l+m+n+o)
    (h15 : h ≤ d+e+f+g)
    (h16 : b+c+d+e+f ≤ a+g+h+i)
    (h17 : b+c+d+e+f+l+m+n ≤ a+g+h+i+j+k+o+p+q)
    (h18 : b+c+d+e+f+l ≤ a+g+h+i+j+k)
    (h19 : b+c ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s]) := by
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
  have s4 := step s3 (pk2 p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have hs := finish s4
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout342 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : e+f ≤ g+h+i+j+k)
    (h1 : e+f+p+q+r ≤ g+h+i+j+k+l+m+n+o+s)
    (h2 : e+f+p ≤ g+h+i+j+k+l+m+n+o)
    (h3 : l+m+n ≤ o+p+q)
    (h4 : r ≤ s)
    (h5 : p+q+r ≤ k+l+m+n+o+s)
    (h6 : p ≤ k+l+m+n+o)
    (h7 : h+i+j+k+l+m+n ≤ d+e+f+g+o+p+q)
    (h8 : h+i+j ≤ d+e+f+g)
    (h9 : b+c+d+e+f ≤ a+g+h+i+j+k)
    (h10 : b+c+d+e+f+p+q+r ≤ a+g+h+i+j+k+l+m+n+o+s)
    (h11 : b+c+d+e+f+p ≤ a+g+h+i+j+k+l+m+n+o)
    (h12 : b+c ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk3 b c d e f) g
    (first_high (by omega))
    (first_low (by omega))
  have s2 := step s1 (pk4 h i j k l m n) o
    (first_high (high (by omega) (by omega)))
    (first_low (low (by omega) (by omega) (by omega)))
  have s3 := step s2 (pk2 p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (by omega))))
    (first_low (low (by omega) (by omega) (high (by omega) (by omega))))
  have hs := finish s3
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout4122 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : f+g+h ≤ i+j)
    (h1 : f+g+h+l+m+n ≤ i+j+k+o+p+q)
    (h2 : f+g+h+l ≤ i+j+k)
    (h3 : n ≤ o+p+q)
    (h4 : r ≤ s)
    (h5 : p+q+r ≤ m+n+o+s)
    (h6 : p ≤ m+n+o)
    (h7 : l+m+n ≤ j+k+o+p+q)
    (h8 : l ≤ j+k)
    (h9 : j ≤ e+f+g+h+i+k+l+m)
    (h10 : j+p+q+r ≤ e+f+g+h+i+k+l+m+n+o+s)
    (h11 : j+p ≤ e+f+g+h+i+k+l+m+n+o)
    (h12 : b+c+d+e+f+g+h ≤ a+i+j)
    (h13 : b+c+d+e+f+g+h+l+m+n ≤ a+i+j+k+o+p+q)
    (h14 : b+c+d+e+f+g+h+l ≤ a+i+j+k)
    (h15 : b+c+d ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk4 b c d e f g h) i
    (first_high (by omega))
    (first_low (by omega))
  have s2 := step s1 (pk1 j) k
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (by omega)))
  have s3 := step s2 (pk2 l m n) o
    (first_high (high (by omega) (low (by omega) (by omega) (by omega))))
    (first_low (low (by omega) (by omega) (high (by omega) (by omega))))
  have s4 := step s3 (pk2 p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have hs := finish s4
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout432 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : f+g+h ≤ i+j+k+l)
    (h1 : f+g+h+p+q+r ≤ i+j+k+l+m+n+o+s)
    (h2 : f+g+h+p ≤ i+j+k+l+m+n+o)
    (h3 : m+n ≤ o+p+q)
    (h4 : r ≤ s)
    (h5 : p+q+r ≤ l+m+n+o+s)
    (h6 : p ≤ l+m+n+o)
    (h7 : j+k+l+m+n ≤ e+f+g+h+i+o+p+q)
    (h8 : j+k ≤ e+f+g+h+i)
    (h9 : b+c+d+e+f+g+h ≤ a+i+j+k+l)
    (h10 : b+c+d+e+f+g+h+p+q+r ≤ a+i+j+k+l+m+n+o+s)
    (h11 : b+c+d+e+f+g+h+p ≤ a+i+j+k+l+m+n+o)
    (h12 : b+c+d ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk4 b c d e f g h) i
    (first_high (by omega))
    (first_low (by omega))
  have s2 := step s1 (pk3 j k l m n) o
    (first_high (high (by omega) (by omega)))
    (first_low (low (by omega) (by omega) (by omega)))
  have s3 := step s2 (pk2 p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (by omega))))
    (first_low (low (by omega) (by omega) (high (by omega) (by omega))))
  have hs := finish s3
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout522 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : g+h+i+j ≤ k+l+m)
    (h1 : g+h+i+j+p+q+r ≤ k+l+m+n+o+s)
    (h2 : g+h+i+j+p ≤ k+l+m+n+o)
    (h3 : n ≤ o+p+q)
    (h4 : r ≤ s)
    (h5 : p+q+r ≤ m+n+o+s)
    (h6 : p ≤ m+n+o)
    (h7 : l+m+n ≤ f+g+h+i+j+k+o+p+q)
    (h8 : l ≤ f+g+h+i+j+k)
    (h9 : b+c+d+e+f+g+h+i+j ≤ a+k+l+m)
    (h10 : b+c+d+e+f+g+h+i+j+p+q+r ≤ a+k+l+m+n+o+s)
    (h11 : b+c+d+e+f+g+h+i+j+p ≤ a+k+l+m+n+o)
    (h12 : b+c+d+e ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk5 b c d e f g h i j) k
    (first_high (by omega))
    (first_low (by omega))
  have s2 := step s1 (pk2 l m n) o
    (first_high (high (by omega) (by omega)))
    (first_low (low (by omega) (by omega) (by omega)))
  have s3 := step s2 (pk2 p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (by omega))))
    (first_low (low (by omega) (by omega) (high (by omega) (by omega))))
  have hs := finish s3
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout72 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : i+j+k+l+m+n ≤ o+p+q)
    (h1 : r ≤ s)
    (h2 : p+q+r ≤ h+i+j+k+l+m+n+o+s)
    (h3 : p ≤ h+i+j+k+l+m+n+o)
    (h4 : b+c+d+e+f+g+h+i+j+k+l+m+n ≤ a+o+p+q)
    (h5 : b+c+d+e+f+g ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk7 b c d e f g h i j k l m n) o
    (first_high (by omega))
    (first_low (by omega))
  have s2 := step s1 (pk2 p q r) s
    (first_high (high (by omega) (by omega)))
    (first_low (low (by omega) (by omega) (by omega)))
  have hs := finish s2
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (by omega)))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

end HalfZero.Strips.Eighteen
