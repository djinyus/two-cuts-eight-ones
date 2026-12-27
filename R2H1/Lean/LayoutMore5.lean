import NewPackets

namespace HalfZero.Strips.Eighteen

set_option maxHeartbeats 6000000 in
lemma layout212 (a b c d e f g h i j k : ℕ)
    (h0 : d ≤ e+f)
    (h1 : d+h+i+j ≤ e+f+g+k)
    (h2 : d+h ≤ e+f+g)
    (h3 : j ≤ k)
    (h4 : h+i+j ≤ f+g+k)
    (h5 : h ≤ f+g)
    (h6 : f ≤ c+d+e+g+h+i)
    (h7 : b+c+d ≤ a+e+f)
    (h8 : b+c+d+h+i+j ≤ a+e+f+g+k)
    (h9 : b+c+d+h ≤ a+e+f+g)
    (h10 : b ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k]) := by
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
  have hs := finish s3
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout11211 (a b c d e f g h i j k l m : ℕ)
    (h0 : h ≤ i+j)
    (h1 : h+l ≤ i+j+k+m)
    (h2 : l ≤ j+k+m)
    (h3 : j ≤ g+h+i+k+l)
    (h4 : f+g+h ≤ d+e+i+j)
    (h5 : f+g+h+l ≤ d+e+i+j+k+m)
    (h6 : f ≤ d+e)
    (h7 : d ≤ b+c+e+f+g)
    (h8 : d+j ≤ b+c+e+f+g+h+i+k+l)
    (h9 : b ≤ a+c+d)
    (h10 : b+f+g+h ≤ a+c+d+e+i+j)
    (h11 : b+f+g+h+l ≤ a+c+d+e+i+j+k+m)
    (h12 : b+f ≤ a+c+d+e)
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
  have s4 := step s3 (pk1 j) k
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have s5 := step s4 (pk1 l) m
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have hs := finish s5
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout1311 (a b c d e f g h i j k l m : ℕ)
    (h0 : g+h ≤ i+j)
    (h1 : g+h+l ≤ i+j+k+m)
    (h2 : l ≤ j+k+m)
    (h3 : j ≤ f+g+h+i+k+l)
    (h4 : d+e+f+g+h ≤ b+c+i+j)
    (h5 : d+e+f+g+h+l ≤ b+c+i+j+k+m)
    (h6 : d+e ≤ b+c)
    (h7 : b ≤ a+c+d+e+f)
    (h8 : b+j ≤ a+c+d+e+f+g+h+i+k+l)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m]) := by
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
  have hs := finish s4
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout2211 (a b c d e f g h i j k l m : ℕ)
    (h0 : d ≤ e+f+g)
    (h1 : d+j ≤ e+f+g+h+i+k+l)
    (h2 : h ≤ i+j)
    (h3 : h+l ≤ i+j+k+m)
    (h4 : l ≤ j+k+m)
    (h5 : j ≤ g+h+i+k+l)
    (h6 : f+g+h ≤ c+d+e+i+j)
    (h7 : f+g+h+l ≤ c+d+e+i+j+k+m)
    (h8 : f ≤ c+d+e)
    (h9 : b+c+d ≤ a+e+f+g)
    (h10 : b+c+d+j ≤ a+e+f+g+h+i+k+l)
    (h11 : b ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m]) := by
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
  have hs := finish s4
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout42 (a b c d e f g h i j k l m : ℕ)
    (h0 : f+g+h ≤ i+j+k)
    (h1 : l ≤ m)
    (h2 : j+k+l ≤ e+f+g+h+i+m)
    (h3 : j ≤ e+f+g+h+i)
    (h4 : b+c+d+e+f+g+h ≤ a+i+j+k)
    (h5 : b+c+d ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk4 b c d e f g h) i
    (first_high (by omega))
    (first_low (by omega))
  have s2 := step s1 (pk2 j k l) m
    (first_high (high (by omega) (by omega)))
    (first_low (low (by omega) (by omega) (by omega)))
  have hs := finish s2
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (by omega)))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout112111 (a b c d e f g h i j k l m n o : ℕ)
    (h0 : h ≤ i+j)
    (h1 : h+l ≤ i+j+k+m+n)
    (h2 : n ≤ l+m+o)
    (h3 : l ≤ j+k+m+n)
    (h4 : j ≤ g+h+i+k+l)
    (h5 : j+n ≤ g+h+i+k+l+m+o)
    (h6 : f+g+h ≤ d+e+i+j)
    (h7 : f+g+h+l ≤ d+e+i+j+k+m+n)
    (h8 : f ≤ d+e)
    (h9 : d ≤ b+c+e+f+g)
    (h10 : d+j ≤ b+c+e+f+g+h+i+k+l)
    (h11 : d+j+n ≤ b+c+e+f+g+h+i+k+l+m+o)
    (h12 : b ≤ a+c+d)
    (h13 : b+f+g+h ≤ a+c+d+e+i+j)
    (h14 : b+f+g+h+l ≤ a+c+d+e+i+j+k+m+n)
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
  have s4 := step s3 (pk1 j) k
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have s5 := step s4 (pk1 l) m
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have s6 := step s5 (pk1 n) o
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))))
  have hs := finish s6
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout121111 (a b c d e f g h i j k l m n o : ℕ)
    (h0 : f ≤ g+h)
    (h1 : f+j ≤ g+h+i+k+l)
    (h2 : f+j+n ≤ g+h+i+k+l+m+o)
    (h3 : n ≤ l+m+o)
    (h4 : l ≤ j+k+m+n)
    (h5 : j ≤ h+i+k+l)
    (h6 : j+n ≤ h+i+k+l+m+o)
    (h7 : h ≤ e+f+g+i+j)
    (h8 : h+l ≤ e+f+g+i+j+k+m+n)
    (h9 : d+e+f ≤ b+c+g+h)
    (h10 : d+e+f+j ≤ b+c+g+h+i+k+l)
    (h11 : d+e+f+j+n ≤ b+c+g+h+i+k+l+m+o)
    (h12 : d ≤ b+c)
    (h13 : b ≤ a+c+d+e)
    (h14 : b+h ≤ a+c+d+e+f+g+i+j)
    (h15 : b+h+l ≤ a+c+d+e+f+g+i+j+k+m+n)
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
  have s5 := step s4 (pk1 l) m
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have s6 := step s5 (pk1 n) o
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))))
  have hs := finish s6
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout1321 (a b c d e f g h i j k l m n o : ℕ)
    (h0 : g+h ≤ i+j+k)
    (h1 : g+h+n ≤ i+j+k+l+m+o)
    (h2 : l ≤ m+n)
    (h3 : n ≤ k+l+m+o)
    (h4 : j+k+l ≤ f+g+h+i+m+n)
    (h5 : j ≤ f+g+h+i)
    (h6 : d+e+f+g+h ≤ b+c+i+j+k)
    (h7 : d+e+f+g+h+n ≤ b+c+i+j+k+l+m+o)
    (h8 : d+e ≤ b+c)
    (h9 : b ≤ a+c+d+e+f)
    (h10 : b+j+k+l ≤ a+c+d+e+f+g+h+i+m+n)
    (h11 : b+j ≤ a+c+d+e+f+g+h+i)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o]) := by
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
  have hs := finish s4
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout2113 (a b c d e f g h i j k l m n o : ℕ)
    (h0 : d ≤ e+f)
    (h1 : d+h ≤ e+f+g+i+j+k+l)
    (h2 : m+n ≤ o)
    (h3 : j+k+l+m+n ≤ h+i+o)
    (h4 : j+k ≤ h+i)
    (h5 : h ≤ f+g+i+j+k+l)
    (h6 : f ≤ c+d+e+g+h)
    (h7 : f+j+k+l+m+n ≤ c+d+e+g+h+i+o)
    (h8 : f+j+k ≤ c+d+e+g+h+i)
    (h9 : b+c+d ≤ a+e+f)
    (h10 : b+c+d+h ≤ a+e+f+g+i+j+k+l)
    (h11 : b ≤ a)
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
  have s4 := step s3 (pk3 j k l m n) o
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have hs := finish s4
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout223 (a b c d e f g h i j k l m n o : ℕ)
    (h0 : d ≤ e+f+g)
    (h1 : d+j+k+l+m+n ≤ e+f+g+h+i+o)
    (h2 : d+j+k ≤ e+f+g+h+i)
    (h3 : h ≤ i+j+k+l)
    (h4 : m+n ≤ o)
    (h5 : j+k+l+m+n ≤ g+h+i+o)
    (h6 : j+k ≤ g+h+i)
    (h7 : f+g+h ≤ c+d+e+i+j+k+l)
    (h8 : f ≤ c+d+e)
    (h9 : b+c+d ≤ a+e+f+g)
    (h10 : b+c+d+j+k+l+m+n ≤ a+e+f+g+h+i+o)
    (h11 : b+c+d+j+k ≤ a+e+f+g+h+i)
    (h12 : b ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o]) := by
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
  have hs := finish s3
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout313 (a b c d e f g h i j k l m n o : ℕ)
    (h0 : e+f ≤ g+h)
    (h1 : e+f+j+k+l+m+n ≤ g+h+i+o)
    (h2 : e+f+j+k ≤ g+h+i)
    (h3 : m+n ≤ o)
    (h4 : j+k+l+m+n ≤ h+i+o)
    (h5 : j+k ≤ h+i)
    (h6 : h ≤ d+e+f+g+i+j+k+l)
    (h7 : b+c+d+e+f ≤ a+g+h)
    (h8 : b+c+d+e+f+j+k+l+m+n ≤ a+g+h+i+o)
    (h9 : b+c+d+e+f+j+k ≤ a+g+h+i)
    (h10 : b+c ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o]) := by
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
  have hs := finish s3
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout61 (a b c d e f g h i j k l m n o : ℕ)
    (h0 : h+i+j+k+l ≤ m+n)
    (h1 : n ≤ g+h+i+j+k+l+m+o)
    (h2 : b+c+d+e+f+g+h+i+j+k+l ≤ a+m+n)
    (h3 : b+c+d+e+f ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk6 b c d e f g h i j k l) m
    (first_high (by omega))
    (first_low (by omega))
  have s2 := step s1 (pk1 n) o
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (by omega)))
  have hs := finish s2
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (by omega)))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout121112 (a b c d e f g h i j k l m n o p q : ℕ)
    (h0 : f ≤ g+h)
    (h1 : f+j ≤ g+h+i+k+l)
    (h2 : f+j+n+o+p ≤ g+h+i+k+l+m+q)
    (h3 : f+j+n ≤ g+h+i+k+l+m)
    (h4 : p ≤ q)
    (h5 : n+o+p ≤ l+m+q)
    (h6 : n ≤ l+m)
    (h7 : l ≤ j+k+m+n+o)
    (h8 : j ≤ h+i+k+l)
    (h9 : j+n+o+p ≤ h+i+k+l+m+q)
    (h10 : j+n ≤ h+i+k+l+m)
    (h11 : h ≤ e+f+g+i+j)
    (h12 : h+l ≤ e+f+g+i+j+k+m+n+o)
    (h13 : d+e+f ≤ b+c+g+h)
    (h14 : d+e+f+j ≤ b+c+g+h+i+k+l)
    (h15 : d+e+f+j+n+o+p ≤ b+c+g+h+i+k+l+m+q)
    (h16 : d+e+f+j+n ≤ b+c+g+h+i+k+l+m)
    (h17 : d ≤ b+c)
    (h18 : b ≤ a+c+d+e)
    (h19 : b+h ≤ a+c+d+e+f+g+i+j)
    (h20 : b+h+l ≤ a+c+d+e+f+g+i+j+k+m+n+o)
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
lemma layout13112 (a b c d e f g h i j k l m n o p q : ℕ)
    (h0 : g+h ≤ i+j)
    (h1 : g+h+l ≤ i+j+k+m+n+o)
    (h2 : p ≤ q)
    (h3 : n+o+p ≤ l+m+q)
    (h4 : n ≤ l+m)
    (h5 : l ≤ j+k+m+n+o)
    (h6 : j ≤ f+g+h+i+k+l)
    (h7 : j+n+o+p ≤ f+g+h+i+k+l+m+q)
    (h8 : j+n ≤ f+g+h+i+k+l+m)
    (h9 : d+e+f+g+h ≤ b+c+i+j)
    (h10 : d+e+f+g+h+l ≤ b+c+i+j+k+m+n+o)
    (h11 : d+e ≤ b+c)
    (h12 : b ≤ a+c+d+e+f)
    (h13 : b+j ≤ a+c+d+e+f+g+h+i+k+l)
    (h14 : b+j+n+o+p ≤ a+c+d+e+f+g+h+i+k+l+m+q)
    (h15 : b+j+n ≤ a+c+d+e+f+g+h+i+k+l+m)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q]) := by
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
  have s5 := step s4 (pk2 n o p) q
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have hs := finish s5
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout2114 (a b c d e f g h i j k l m n o p q : ℕ)
    (h0 : d ≤ e+f)
    (h1 : d+h ≤ e+f+g+i+j+k+l+m)
    (h2 : n+o+p ≤ q)
    (h3 : j+k+l+m+n+o+p ≤ h+i+q)
    (h4 : j+k+l ≤ h+i)
    (h5 : h ≤ f+g+i+j+k+l+m)
    (h6 : f ≤ c+d+e+g+h)
    (h7 : f+j+k+l+m+n+o+p ≤ c+d+e+g+h+i+q)
    (h8 : f+j+k+l ≤ c+d+e+g+h+i)
    (h9 : b+c+d ≤ a+e+f)
    (h10 : b+c+d+h ≤ a+e+f+g+i+j+k+l+m)
    (h11 : b ≤ a)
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
  have s4 := step s3 (pk4 j k l m n o p) q
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have hs := finish s4
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout2222 (a b c d e f g h i j k l m n o p q : ℕ)
    (h0 : d ≤ e+f+g)
    (h1 : d+j+k+l ≤ e+f+g+h+i+m+n+o)
    (h2 : d+j ≤ e+f+g+h+i)
    (h3 : h ≤ i+j+k)
    (h4 : h+n+o+p ≤ i+j+k+l+m+q)
    (h5 : h+n ≤ i+j+k+l+m)
    (h6 : l ≤ m+n+o)
    (h7 : p ≤ q)
    (h8 : n+o+p ≤ k+l+m+q)
    (h9 : n ≤ k+l+m)
    (h10 : j+k+l ≤ g+h+i+m+n+o)
    (h11 : j ≤ g+h+i)
    (h12 : f+g+h ≤ c+d+e+i+j+k)
    (h13 : f+g+h+n+o+p ≤ c+d+e+i+j+k+l+m+q)
    (h14 : f+g+h+n ≤ c+d+e+i+j+k+l+m)
    (h15 : f ≤ c+d+e)
    (h16 : b+c+d ≤ a+e+f+g)
    (h17 : b+c+d+j+k+l ≤ a+e+f+g+h+i+m+n+o)
    (h18 : b+c+d+j ≤ a+e+f+g+h+i)
    (h19 : b ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q]) := by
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
  have s4 := step s3 (pk2 n o p) q
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have hs := finish s4
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout4121 (a b c d e f g h i j k l m n o p q : ℕ)
    (h0 : f+g+h ≤ i+j)
    (h1 : f+g+h+l+m+n ≤ i+j+k+o+p)
    (h2 : f+g+h+l ≤ i+j+k)
    (h3 : n ≤ o+p)
    (h4 : p ≤ m+n+o+q)
    (h5 : l+m+n ≤ j+k+o+p)
    (h6 : l ≤ j+k)
    (h7 : j ≤ e+f+g+h+i+k+l+m)
    (h8 : j+p ≤ e+f+g+h+i+k+l+m+n+o+q)
    (h9 : b+c+d+e+f+g+h ≤ a+i+j)
    (h10 : b+c+d+e+f+g+h+l+m+n ≤ a+i+j+k+o+p)
    (h11 : b+c+d+e+f+g+h+l ≤ a+i+j+k)
    (h12 : b+c+d ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q]) := by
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
  have s4 := step s3 (pk1 p) q
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have hs := finish s4
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout8 (a b c d e f g h i j k l m n o p q : ℕ)
    (h0 : j+k+l+m+n+o+p ≤ q)
    (h1 : b+c+d+e+f+g+h+i+j+k+l+m+n+o+p ≤ a+q)
    (h2 : b+c+d+e+f+g+h ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk8 b c d e f g h i j k l m n o p) q
    (first_high (by omega))
    (first_low (by omega))
  have hs := finish s1
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (by omega))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout111114 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : p+q+r ≤ s)
    (h1 : l+m+n+o+p+q+r ≤ j+k+s)
    (h2 : l+m+n ≤ j+k)
    (h3 : j ≤ h+i+k+l+m+n+o)
    (h4 : h ≤ f+g+i+j)
    (h5 : h+l+m+n+o+p+q+r ≤ f+g+i+j+k+s)
    (h6 : h+l+m+n ≤ f+g+i+j+k)
    (h7 : f ≤ d+e+g+h)
    (h8 : f+j ≤ d+e+g+h+i+k+l+m+n+o)
    (h9 : d ≤ b+c+e+f)
    (h10 : d+h ≤ b+c+e+f+g+i+j)
    (h11 : d+h+l+m+n+o+p+q+r ≤ b+c+e+f+g+i+j+k+s)
    (h12 : d+h+l+m+n ≤ b+c+e+f+g+i+j+k)
    (h13 : b ≤ a+c+d)
    (h14 : b+f ≤ a+c+d+e+g+h)
    (h15 : b+f+j ≤ a+c+d+e+g+h+i+k+l+m+n+o)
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
  have s6 := step s5 (pk4 l m n o p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))))
  have hs := finish s6
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout11115 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : o+p+q+r ≤ s)
    (h1 : j+k+l+m+n+o+p+q+r ≤ h+i+s)
    (h2 : j+k+l+m ≤ h+i)
    (h3 : h ≤ f+g+i+j+k+l+m+n)
    (h4 : f ≤ d+e+g+h)
    (h5 : f+j+k+l+m+n+o+p+q+r ≤ d+e+g+h+i+s)
    (h6 : f+j+k+l+m ≤ d+e+g+h+i)
    (h7 : d ≤ b+c+e+f)
    (h8 : d+h ≤ b+c+e+f+g+i+j+k+l+m+n)
    (h9 : b ≤ a+c+d)
    (h10 : b+f ≤ a+c+d+e+g+h)
    (h11 : b+f+j+k+l+m+n+o+p+q+r ≤ a+c+d+e+g+h+i+s)
    (h12 : b+f+j+k+l+m ≤ a+c+d+e+g+h+i)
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
  have s5 := step s4 (pk5 j k l m n o p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have hs := finish s5
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout11124 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : j ≤ k+l+m+n+o)
    (h1 : p+q+r ≤ s)
    (h2 : l+m+n+o+p+q+r ≤ i+j+k+s)
    (h3 : l+m+n ≤ i+j+k)
    (h4 : h+i+j ≤ f+g+k+l+m+n+o)
    (h5 : h ≤ f+g)
    (h6 : f ≤ d+e+g+h+i)
    (h7 : f+l+m+n+o+p+q+r ≤ d+e+g+h+i+j+k+s)
    (h8 : f+l+m+n ≤ d+e+g+h+i+j+k)
    (h9 : d ≤ b+c+e+f)
    (h10 : d+h+i+j ≤ b+c+e+f+g+k+l+m+n+o)
    (h11 : d+h ≤ b+c+e+f+g)
    (h12 : b ≤ a+c+d)
    (h13 : b+f ≤ a+c+d+e+g+h+i)
    (h14 : b+f+l+m+n+o+p+q+r ≤ a+c+d+e+g+h+i+j+k+s)
    (h15 : b+f+l+m+n ≤ a+c+d+e+g+h+i+j+k)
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
  have s5 := step s4 (pk4 l m n o p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have hs := finish s5
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout1116 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : n+o+p+q+r ≤ s)
    (h1 : h+i+j+k+l+m+n+o+p+q+r ≤ f+g+s)
    (h2 : h+i+j+k+l ≤ f+g)
    (h3 : f ≤ d+e+g+h+i+j+k+l+m)
    (h4 : d ≤ b+c+e+f)
    (h5 : d+h+i+j+k+l+m+n+o+p+q+r ≤ b+c+e+f+g+s)
    (h6 : d+h+i+j+k+l ≤ b+c+e+f+g)
    (h7 : b ≤ a+c+d)
    (h8 : b+f ≤ a+c+d+e+g+h+i+j+k+l+m)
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
  have s4 := step s3 (pk6 h i j k l m n o p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have hs := finish s4
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout11214 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : h ≤ i+j)
    (h1 : h+l+m+n+o+p+q+r ≤ i+j+k+s)
    (h2 : h+l+m+n ≤ i+j+k)
    (h3 : p+q+r ≤ s)
    (h4 : l+m+n+o+p+q+r ≤ j+k+s)
    (h5 : l+m+n ≤ j+k)
    (h6 : j ≤ g+h+i+k+l+m+n+o)
    (h7 : f+g+h ≤ d+e+i+j)
    (h8 : f+g+h+l+m+n+o+p+q+r ≤ d+e+i+j+k+s)
    (h9 : f+g+h+l+m+n ≤ d+e+i+j+k)
    (h10 : f ≤ d+e)
    (h11 : d ≤ b+c+e+f+g)
    (h12 : d+j ≤ b+c+e+f+g+h+i+k+l+m+n+o)
    (h13 : b ≤ a+c+d)
    (h14 : b+f+g+h ≤ a+c+d+e+i+j)
    (h15 : b+f+g+h+l+m+n+o+p+q+r ≤ a+c+d+e+i+j+k+s)
    (h16 : b+f+g+h+l+m+n ≤ a+c+d+e+i+j+k)
    (h17 : b+f ≤ a+c+d+e)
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
  have s5 := step s4 (pk4 l m n o p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have hs := finish s5
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout1125 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : h ≤ i+j+k+l+m+n)
    (h1 : o+p+q+r ≤ s)
    (h2 : j+k+l+m+n+o+p+q+r ≤ g+h+i+s)
    (h3 : j+k+l+m ≤ g+h+i)
    (h4 : f+g+h ≤ d+e+i+j+k+l+m+n)
    (h5 : f ≤ d+e)
    (h6 : d ≤ b+c+e+f+g)
    (h7 : d+j+k+l+m+n+o+p+q+r ≤ b+c+e+f+g+h+i+s)
    (h8 : d+j+k+l+m ≤ b+c+e+f+g+h+i)
    (h9 : b ≤ a+c+d)
    (h10 : b+f+g+h ≤ a+c+d+e+i+j+k+l+m+n)
    (h11 : b+f ≤ a+c+d+e)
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
  have s4 := step s3 (pk5 j k l m n o p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have hs := finish s4
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout1134 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : i+j ≤ k+l+m+n+o)
    (h1 : p+q+r ≤ s)
    (h2 : l+m+n+o+p+q+r ≤ h+i+j+k+s)
    (h3 : l+m+n ≤ h+i+j+k)
    (h4 : f+g+h+i+j ≤ d+e+k+l+m+n+o)
    (h5 : f+g ≤ d+e)
    (h6 : d ≤ b+c+e+f+g+h)
    (h7 : d+l+m+n+o+p+q+r ≤ b+c+e+f+g+h+i+j+k+s)
    (h8 : d+l+m+n ≤ b+c+e+f+g+h+i+j+k)
    (h9 : b ≤ a+c+d)
    (h10 : b+f+g+h+i+j ≤ a+c+d+e+k+l+m+n+o)
    (h11 : b+f+g ≤ a+c+d+e)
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
  have s4 := step s3 (pk4 l m n o p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have hs := finish s4
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout117 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : m+n+o+p+q+r ≤ s)
    (h1 : f+g+h+i+j+k+l+m+n+o+p+q+r ≤ d+e+s)
    (h2 : f+g+h+i+j+k ≤ d+e)
    (h3 : d ≤ b+c+e+f+g+h+i+j+k+l)
    (h4 : b ≤ a+c+d)
    (h5 : b+f+g+h+i+j+k+l+m+n+o+p+q+r ≤ a+c+d+e+s)
    (h6 : b+f+g+h+i+j+k ≤ a+c+d+e)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk1 b) c
    (Nat.zero_le _)
    (first_low (by omega))
  have s2 := step s1 (pk1 d) e
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (by omega)))
  have s3 := step s2 (pk7 f g h i j k l m n o p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (by omega))))
    (first_low (low (by omega) (by omega) (high (by omega) (by omega))))
  have hs := finish s3
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout12114 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : f ≤ g+h)
    (h1 : f+j ≤ g+h+i+k+l+m+n+o)
    (h2 : p+q+r ≤ s)
    (h3 : l+m+n+o+p+q+r ≤ j+k+s)
    (h4 : l+m+n ≤ j+k)
    (h5 : j ≤ h+i+k+l+m+n+o)
    (h6 : h ≤ e+f+g+i+j)
    (h7 : h+l+m+n+o+p+q+r ≤ e+f+g+i+j+k+s)
    (h8 : h+l+m+n ≤ e+f+g+i+j+k)
    (h9 : d+e+f ≤ b+c+g+h)
    (h10 : d+e+f+j ≤ b+c+g+h+i+k+l+m+n+o)
    (h11 : d ≤ b+c)
    (h12 : b ≤ a+c+d+e)
    (h13 : b+h ≤ a+c+d+e+f+g+i+j)
    (h14 : b+h+l+m+n+o+p+q+r ≤ a+c+d+e+f+g+i+j+k+s)
    (h15 : b+h+l+m+n ≤ a+c+d+e+f+g+i+j+k)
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
  have s5 := step s4 (pk4 l m n o p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have hs := finish s5
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout1215 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : f ≤ g+h)
    (h1 : f+j+k+l+m+n+o+p+q+r ≤ g+h+i+s)
    (h2 : f+j+k+l+m ≤ g+h+i)
    (h3 : o+p+q+r ≤ s)
    (h4 : j+k+l+m+n+o+p+q+r ≤ h+i+s)
    (h5 : j+k+l+m ≤ h+i)
    (h6 : h ≤ e+f+g+i+j+k+l+m+n)
    (h7 : d+e+f ≤ b+c+g+h)
    (h8 : d+e+f+j+k+l+m+n+o+p+q+r ≤ b+c+g+h+i+s)
    (h9 : d+e+f+j+k+l+m ≤ b+c+g+h+i)
    (h10 : d ≤ b+c)
    (h11 : b ≤ a+c+d+e)
    (h12 : b+h ≤ a+c+d+e+f+g+i+j+k+l+m+n)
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
  have s4 := step s3 (pk5 j k l m n o p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have hs := finish s4
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout1224 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : f ≤ g+h+i)
    (h1 : f+l+m+n+o+p+q+r ≤ g+h+i+j+k+s)
    (h2 : f+l+m+n ≤ g+h+i+j+k)
    (h3 : j ≤ k+l+m+n+o)
    (h4 : p+q+r ≤ s)
    (h5 : l+m+n+o+p+q+r ≤ i+j+k+s)
    (h6 : l+m+n ≤ i+j+k)
    (h7 : h+i+j ≤ e+f+g+k+l+m+n+o)
    (h8 : h ≤ e+f+g)
    (h9 : d+e+f ≤ b+c+g+h+i)
    (h10 : d+e+f+l+m+n+o+p+q+r ≤ b+c+g+h+i+j+k+s)
    (h11 : d+e+f+l+m+n ≤ b+c+g+h+i+j+k)
    (h12 : d ≤ b+c)
    (h13 : b ≤ a+c+d+e)
    (h14 : b+h+i+j ≤ a+c+d+e+f+g+k+l+m+n+o)
    (h15 : b+h ≤ a+c+d+e+f+g)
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
  have s4 := step s3 (pk4 l m n o p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have hs := finish s4
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout126 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : f ≤ g+h+i+j+k+l+m)
    (h1 : n+o+p+q+r ≤ s)
    (h2 : h+i+j+k+l+m+n+o+p+q+r ≤ e+f+g+s)
    (h3 : h+i+j+k+l ≤ e+f+g)
    (h4 : d+e+f ≤ b+c+g+h+i+j+k+l+m)
    (h5 : d ≤ b+c)
    (h6 : b ≤ a+c+d+e)
    (h7 : b+h+i+j+k+l+m+n+o+p+q+r ≤ a+c+d+e+f+g+s)
    (h8 : b+h+i+j+k+l ≤ a+c+d+e+f+g)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk1 b) c
    (Nat.zero_le _)
    (first_low (by omega))
  have s2 := step s1 (pk2 d e f) g
    (first_high (high (by omega) (by omega)))
    (first_low (low (by omega) (by omega) (by omega)))
  have s3 := step s2 (pk6 h i j k l m n o p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (by omega))))
    (first_low (low (by omega) (by omega) (high (by omega) (by omega))))
  have hs := finish s3
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout1314 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : g+h ≤ i+j)
    (h1 : g+h+l+m+n+o+p+q+r ≤ i+j+k+s)
    (h2 : g+h+l+m+n ≤ i+j+k)
    (h3 : p+q+r ≤ s)
    (h4 : l+m+n+o+p+q+r ≤ j+k+s)
    (h5 : l+m+n ≤ j+k)
    (h6 : j ≤ f+g+h+i+k+l+m+n+o)
    (h7 : d+e+f+g+h ≤ b+c+i+j)
    (h8 : d+e+f+g+h+l+m+n+o+p+q+r ≤ b+c+i+j+k+s)
    (h9 : d+e+f+g+h+l+m+n ≤ b+c+i+j+k)
    (h10 : d+e ≤ b+c)
    (h11 : b ≤ a+c+d+e+f)
    (h12 : b+j ≤ a+c+d+e+f+g+h+i+k+l+m+n+o)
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
  have s4 := step s3 (pk4 l m n o p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have hs := finish s4
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout135 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : g+h ≤ i+j+k+l+m+n)
    (h1 : o+p+q+r ≤ s)
    (h2 : j+k+l+m+n+o+p+q+r ≤ f+g+h+i+s)
    (h3 : j+k+l+m ≤ f+g+h+i)
    (h4 : d+e+f+g+h ≤ b+c+i+j+k+l+m+n)
    (h5 : d+e ≤ b+c)
    (h6 : b ≤ a+c+d+e+f)
    (h7 : b+j+k+l+m+n+o+p+q+r ≤ a+c+d+e+f+g+h+i+s)
    (h8 : b+j+k+l+m ≤ a+c+d+e+f+g+h+i)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk1 b) c
    (Nat.zero_le _)
    (first_low (by omega))
  have s2 := step s1 (pk3 d e f g h) i
    (first_high (high (by omega) (by omega)))
    (first_low (low (by omega) (by omega) (by omega)))
  have s3 := step s2 (pk5 j k l m n o p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (by omega))))
    (first_low (low (by omega) (by omega) (high (by omega) (by omega))))
  have hs := finish s3
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout144 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : h+i+j ≤ k+l+m+n+o)
    (h1 : p+q+r ≤ s)
    (h2 : l+m+n+o+p+q+r ≤ g+h+i+j+k+s)
    (h3 : l+m+n ≤ g+h+i+j+k)
    (h4 : d+e+f+g+h+i+j ≤ b+c+k+l+m+n+o)
    (h5 : d+e+f ≤ b+c)
    (h6 : b ≤ a+c+d+e+f+g)
    (h7 : b+l+m+n+o+p+q+r ≤ a+c+d+e+f+g+h+i+j+k+s)
    (h8 : b+l+m+n ≤ a+c+d+e+f+g+h+i+j+k)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk1 b) c
    (Nat.zero_le _)
    (first_low (by omega))
  have s2 := step s1 (pk4 d e f g h i j) k
    (first_high (high (by omega) (by omega)))
    (first_low (low (by omega) (by omega) (by omega)))
  have s3 := step s2 (pk4 l m n o p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (by omega))))
    (first_low (low (by omega) (by omega) (high (by omega) (by omega))))
  have hs := finish s3
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout18 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : l+m+n+o+p+q+r ≤ s)
    (h1 : d+e+f+g+h+i+j+k+l+m+n+o+p+q+r ≤ b+c+s)
    (h2 : d+e+f+g+h+i+j ≤ b+c)
    (h3 : b ≤ a+c+d+e+f+g+h+i+j+k)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk1 b) c
    (Nat.zero_le _)
    (first_low (by omega))
  have s2 := step s1 (pk8 d e f g h i j k l m n o p q r) s
    (first_high (high (by omega) (by omega)))
    (first_low (low (by omega) (by omega) (by omega)))
  have hs := finish s2
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (by omega)))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout21114 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : d ≤ e+f)
    (h1 : d+h ≤ e+f+g+i+j)
    (h2 : d+h+l+m+n+o+p+q+r ≤ e+f+g+i+j+k+s)
    (h3 : d+h+l+m+n ≤ e+f+g+i+j+k)
    (h4 : p+q+r ≤ s)
    (h5 : l+m+n+o+p+q+r ≤ j+k+s)
    (h6 : l+m+n ≤ j+k)
    (h7 : j ≤ h+i+k+l+m+n+o)
    (h8 : h ≤ f+g+i+j)
    (h9 : h+l+m+n+o+p+q+r ≤ f+g+i+j+k+s)
    (h10 : h+l+m+n ≤ f+g+i+j+k)
    (h11 : f ≤ c+d+e+g+h)
    (h12 : f+j ≤ c+d+e+g+h+i+k+l+m+n+o)
    (h13 : b+c+d ≤ a+e+f)
    (h14 : b+c+d+h ≤ a+e+f+g+i+j)
    (h15 : b+c+d+h+l+m+n+o+p+q+r ≤ a+e+f+g+i+j+k+s)
    (h16 : b+c+d+h+l+m+n ≤ a+e+f+g+i+j+k)
    (h17 : b ≤ a)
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
  have s5 := step s4 (pk4 l m n o p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have hs := finish s5
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout2115 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : d ≤ e+f)
    (h1 : d+h ≤ e+f+g+i+j+k+l+m+n)
    (h2 : o+p+q+r ≤ s)
    (h3 : j+k+l+m+n+o+p+q+r ≤ h+i+s)
    (h4 : j+k+l+m ≤ h+i)
    (h5 : h ≤ f+g+i+j+k+l+m+n)
    (h6 : f ≤ c+d+e+g+h)
    (h7 : f+j+k+l+m+n+o+p+q+r ≤ c+d+e+g+h+i+s)
    (h8 : f+j+k+l+m ≤ c+d+e+g+h+i)
    (h9 : b+c+d ≤ a+e+f)
    (h10 : b+c+d+h ≤ a+e+f+g+i+j+k+l+m+n)
    (h11 : b ≤ a)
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
  have s4 := step s3 (pk5 j k l m n o p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have hs := finish s4
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout2124 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : d ≤ e+f)
    (h1 : d+h+i+j ≤ e+f+g+k+l+m+n+o)
    (h2 : d+h ≤ e+f+g)
    (h3 : j ≤ k+l+m+n+o)
    (h4 : p+q+r ≤ s)
    (h5 : l+m+n+o+p+q+r ≤ i+j+k+s)
    (h6 : l+m+n ≤ i+j+k)
    (h7 : h+i+j ≤ f+g+k+l+m+n+o)
    (h8 : h ≤ f+g)
    (h9 : f ≤ c+d+e+g+h+i)
    (h10 : f+l+m+n+o+p+q+r ≤ c+d+e+g+h+i+j+k+s)
    (h11 : f+l+m+n ≤ c+d+e+g+h+i+j+k)
    (h12 : b+c+d ≤ a+e+f)
    (h13 : b+c+d+h+i+j ≤ a+e+f+g+k+l+m+n+o)
    (h14 : b+c+d+h ≤ a+e+f+g)
    (h15 : b ≤ a)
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
  have s4 := step s3 (pk4 l m n o p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have hs := finish s4
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout216 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : d ≤ e+f)
    (h1 : d+h+i+j+k+l+m+n+o+p+q+r ≤ e+f+g+s)
    (h2 : d+h+i+j+k+l ≤ e+f+g)
    (h3 : n+o+p+q+r ≤ s)
    (h4 : h+i+j+k+l+m+n+o+p+q+r ≤ f+g+s)
    (h5 : h+i+j+k+l ≤ f+g)
    (h6 : f ≤ c+d+e+g+h+i+j+k+l+m)
    (h7 : b+c+d ≤ a+e+f)
    (h8 : b+c+d+h+i+j+k+l+m+n+o+p+q+r ≤ a+e+f+g+s)
    (h9 : b+c+d+h+i+j+k+l ≤ a+e+f+g)
    (h10 : b ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk2 b c d) e
    (first_high (by omega))
    (first_low (by omega))
  have s2 := step s1 (pk1 f) g
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (by omega)))
  have s3 := step s2 (pk6 h i j k l m n o p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (by omega))))
    (first_low (low (by omega) (by omega) (high (by omega) (by omega))))
  have hs := finish s3
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout2214 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : d ≤ e+f+g)
    (h1 : d+j ≤ e+f+g+h+i+k+l+m+n+o)
    (h2 : h ≤ i+j)
    (h3 : h+l+m+n+o+p+q+r ≤ i+j+k+s)
    (h4 : h+l+m+n ≤ i+j+k)
    (h5 : p+q+r ≤ s)
    (h6 : l+m+n+o+p+q+r ≤ j+k+s)
    (h7 : l+m+n ≤ j+k)
    (h8 : j ≤ g+h+i+k+l+m+n+o)
    (h9 : f+g+h ≤ c+d+e+i+j)
    (h10 : f+g+h+l+m+n+o+p+q+r ≤ c+d+e+i+j+k+s)
    (h11 : f+g+h+l+m+n ≤ c+d+e+i+j+k)
    (h12 : f ≤ c+d+e)
    (h13 : b+c+d ≤ a+e+f+g)
    (h14 : b+c+d+j ≤ a+e+f+g+h+i+k+l+m+n+o)
    (h15 : b ≤ a)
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
  have s4 := step s3 (pk4 l m n o p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have hs := finish s4
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout225 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : d ≤ e+f+g)
    (h1 : d+j+k+l+m+n+o+p+q+r ≤ e+f+g+h+i+s)
    (h2 : d+j+k+l+m ≤ e+f+g+h+i)
    (h3 : h ≤ i+j+k+l+m+n)
    (h4 : o+p+q+r ≤ s)
    (h5 : j+k+l+m+n+o+p+q+r ≤ g+h+i+s)
    (h6 : j+k+l+m ≤ g+h+i)
    (h7 : f+g+h ≤ c+d+e+i+j+k+l+m+n)
    (h8 : f ≤ c+d+e)
    (h9 : b+c+d ≤ a+e+f+g)
    (h10 : b+c+d+j+k+l+m+n+o+p+q+r ≤ a+e+f+g+h+i+s)
    (h11 : b+c+d+j+k+l+m ≤ a+e+f+g+h+i)
    (h12 : b ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk2 b c d) e
    (first_high (by omega))
    (first_low (by omega))
  have s2 := step s1 (pk2 f g h) i
    (first_high (high (by omega) (by omega)))
    (first_low (low (by omega) (by omega) (by omega)))
  have s3 := step s2 (pk5 j k l m n o p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (by omega))))
    (first_low (low (by omega) (by omega) (high (by omega) (by omega))))
  have hs := finish s3
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout234 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : d ≤ e+f+g+h)
    (h1 : d+l+m+n+o+p+q+r ≤ e+f+g+h+i+j+k+s)
    (h2 : d+l+m+n ≤ e+f+g+h+i+j+k)
    (h3 : i+j ≤ k+l+m+n+o)
    (h4 : p+q+r ≤ s)
    (h5 : l+m+n+o+p+q+r ≤ h+i+j+k+s)
    (h6 : l+m+n ≤ h+i+j+k)
    (h7 : f+g+h+i+j ≤ c+d+e+k+l+m+n+o)
    (h8 : f+g ≤ c+d+e)
    (h9 : b+c+d ≤ a+e+f+g+h)
    (h10 : b+c+d+l+m+n+o+p+q+r ≤ a+e+f+g+h+i+j+k+s)
    (h11 : b+c+d+l+m+n ≤ a+e+f+g+h+i+j+k)
    (h12 : b ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk2 b c d) e
    (first_high (by omega))
    (first_low (by omega))
  have s2 := step s1 (pk3 f g h i j) k
    (first_high (high (by omega) (by omega)))
    (first_low (low (by omega) (by omega) (by omega)))
  have s3 := step s2 (pk4 l m n o p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (by omega))))
    (first_low (low (by omega) (by omega) (high (by omega) (by omega))))
  have hs := finish s3
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout27 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : d ≤ e+f+g+h+i+j+k+l)
    (h1 : m+n+o+p+q+r ≤ s)
    (h2 : f+g+h+i+j+k+l+m+n+o+p+q+r ≤ c+d+e+s)
    (h3 : f+g+h+i+j+k ≤ c+d+e)
    (h4 : b+c+d ≤ a+e+f+g+h+i+j+k+l)
    (h5 : b ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk2 b c d) e
    (first_high (by omega))
    (first_low (by omega))
  have s2 := step s1 (pk7 f g h i j k l m n o p q r) s
    (first_high (high (by omega) (by omega)))
    (first_low (low (by omega) (by omega) (by omega)))
  have hs := finish s2
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (by omega)))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout3114 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : e+f ≤ g+h)
    (h1 : e+f+j ≤ g+h+i+k+l+m+n+o)
    (h2 : p+q+r ≤ s)
    (h3 : l+m+n+o+p+q+r ≤ j+k+s)
    (h4 : l+m+n ≤ j+k)
    (h5 : j ≤ h+i+k+l+m+n+o)
    (h6 : h ≤ d+e+f+g+i+j)
    (h7 : h+l+m+n+o+p+q+r ≤ d+e+f+g+i+j+k+s)
    (h8 : h+l+m+n ≤ d+e+f+g+i+j+k)
    (h9 : b+c+d+e+f ≤ a+g+h)
    (h10 : b+c+d+e+f+j ≤ a+g+h+i+k+l+m+n+o)
    (h11 : b+c ≤ a)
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
  have s4 := step s3 (pk4 l m n o p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have hs := finish s4
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout315 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : e+f ≤ g+h)
    (h1 : e+f+j+k+l+m+n+o+p+q+r ≤ g+h+i+s)
    (h2 : e+f+j+k+l+m ≤ g+h+i)
    (h3 : o+p+q+r ≤ s)
    (h4 : j+k+l+m+n+o+p+q+r ≤ h+i+s)
    (h5 : j+k+l+m ≤ h+i)
    (h6 : h ≤ d+e+f+g+i+j+k+l+m+n)
    (h7 : b+c+d+e+f ≤ a+g+h)
    (h8 : b+c+d+e+f+j+k+l+m+n+o+p+q+r ≤ a+g+h+i+s)
    (h9 : b+c+d+e+f+j+k+l+m ≤ a+g+h+i)
    (h10 : b+c ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk3 b c d e f) g
    (first_high (by omega))
    (first_low (by omega))
  have s2 := step s1 (pk1 h) i
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (by omega)))
  have s3 := step s2 (pk5 j k l m n o p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (by omega))))
    (first_low (low (by omega) (by omega) (high (by omega) (by omega))))
  have hs := finish s3
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout324 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : e+f ≤ g+h+i)
    (h1 : e+f+l+m+n+o+p+q+r ≤ g+h+i+j+k+s)
    (h2 : e+f+l+m+n ≤ g+h+i+j+k)
    (h3 : j ≤ k+l+m+n+o)
    (h4 : p+q+r ≤ s)
    (h5 : l+m+n+o+p+q+r ≤ i+j+k+s)
    (h6 : l+m+n ≤ i+j+k)
    (h7 : h+i+j ≤ d+e+f+g+k+l+m+n+o)
    (h8 : h ≤ d+e+f+g)
    (h9 : b+c+d+e+f ≤ a+g+h+i)
    (h10 : b+c+d+e+f+l+m+n+o+p+q+r ≤ a+g+h+i+j+k+s)
    (h11 : b+c+d+e+f+l+m+n ≤ a+g+h+i+j+k)
    (h12 : b+c ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk3 b c d e f) g
    (first_high (by omega))
    (first_low (by omega))
  have s2 := step s1 (pk2 h i j) k
    (first_high (high (by omega) (by omega)))
    (first_low (low (by omega) (by omega) (by omega)))
  have s3 := step s2 (pk4 l m n o p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (by omega))))
    (first_low (low (by omega) (by omega) (high (by omega) (by omega))))
  have hs := finish s3
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout36 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : e+f ≤ g+h+i+j+k+l+m)
    (h1 : n+o+p+q+r ≤ s)
    (h2 : h+i+j+k+l+m+n+o+p+q+r ≤ d+e+f+g+s)
    (h3 : h+i+j+k+l ≤ d+e+f+g)
    (h4 : b+c+d+e+f ≤ a+g+h+i+j+k+l+m)
    (h5 : b+c ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk3 b c d e f) g
    (first_high (by omega))
    (first_low (by omega))
  have s2 := step s1 (pk6 h i j k l m n o p q r) s
    (first_high (high (by omega) (by omega)))
    (first_low (low (by omega) (by omega) (by omega)))
  have hs := finish s2
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (by omega)))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout414 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : f+g+h ≤ i+j)
    (h1 : f+g+h+l+m+n+o+p+q+r ≤ i+j+k+s)
    (h2 : f+g+h+l+m+n ≤ i+j+k)
    (h3 : p+q+r ≤ s)
    (h4 : l+m+n+o+p+q+r ≤ j+k+s)
    (h5 : l+m+n ≤ j+k)
    (h6 : j ≤ e+f+g+h+i+k+l+m+n+o)
    (h7 : b+c+d+e+f+g+h ≤ a+i+j)
    (h8 : b+c+d+e+f+g+h+l+m+n+o+p+q+r ≤ a+i+j+k+s)
    (h9 : b+c+d+e+f+g+h+l+m+n ≤ a+i+j+k)
    (h10 : b+c+d ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk4 b c d e f g h) i
    (first_high (by omega))
    (first_low (by omega))
  have s2 := step s1 (pk1 j) k
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (by omega)))
  have s3 := step s2 (pk4 l m n o p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (by omega))))
    (first_low (low (by omega) (by omega) (high (by omega) (by omega))))
  have hs := finish s3
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout45 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : f+g+h ≤ i+j+k+l+m+n)
    (h1 : o+p+q+r ≤ s)
    (h2 : j+k+l+m+n+o+p+q+r ≤ e+f+g+h+i+s)
    (h3 : j+k+l+m ≤ e+f+g+h+i)
    (h4 : b+c+d+e+f+g+h ≤ a+i+j+k+l+m+n)
    (h5 : b+c+d ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk4 b c d e f g h) i
    (first_high (by omega))
    (first_low (by omega))
  have s2 := step s1 (pk5 j k l m n o p q r) s
    (first_high (high (by omega) (by omega)))
    (first_low (low (by omega) (by omega) (by omega)))
  have hs := finish s2
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (by omega)))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout54 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : g+h+i+j ≤ k+l+m+n+o)
    (h1 : p+q+r ≤ s)
    (h2 : l+m+n+o+p+q+r ≤ f+g+h+i+j+k+s)
    (h3 : l+m+n ≤ f+g+h+i+j+k)
    (h4 : b+c+d+e+f+g+h+i+j ≤ a+k+l+m+n+o)
    (h5 : b+c+d+e ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk5 b c d e f g h i j) k
    (first_high (by omega))
    (first_low (by omega))
  have s2 := step s1 (pk4 l m n o p q r) s
    (first_high (high (by omega) (by omega)))
    (first_low (low (by omega) (by omega) (by omega)))
  have hs := finish s2
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (by omega)))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout9 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : k+l+m+n+o+p+q+r ≤ s)
    (h1 : b+c+d+e+f+g+h+i+j+k+l+m+n+o+p+q+r ≤ a+s)
    (h2 : b+c+d+e+f+g+h+i ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk9 b c d e f g h i j k l m n o p q r) s
    (first_high (by omega))
    (first_low (by omega))
  have hs := finish s1
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (by omega))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

end HalfZero.Strips.Eighteen
