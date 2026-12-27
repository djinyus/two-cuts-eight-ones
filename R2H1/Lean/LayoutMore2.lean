import NewPackets

namespace HalfZero.Strips.Eighteen

set_option maxHeartbeats 6000000 in
lemma layout22 (a b c d e f g h i : ℕ)
    (h0 : d ≤ e+f+g)
    (h1 : h ≤ i)
    (h2 : f+g+h ≤ c+d+e+i)
    (h3 : f ≤ c+d+e)
    (h4 : b+c+d ≤ a+e+f+g)
    (h5 : b ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk2 b c d) e
    (first_high (by omega))
    (first_low (by omega))
  have s2 := step s1 (pk2 f g h) i
    (first_high (high (by omega) (by omega)))
    (first_low (low (by omega) (by omega) (by omega)))
  have hs := finish s2
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (by omega)))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout11112 (a b c d e f g h i j k l m : ℕ)
    (h0 : l ≤ m)
    (h1 : j+k+l ≤ h+i+m)
    (h2 : j ≤ h+i)
    (h3 : h ≤ f+g+i+j+k)
    (h4 : f ≤ d+e+g+h)
    (h5 : f+j+k+l ≤ d+e+g+h+i+m)
    (h6 : f+j ≤ d+e+g+h+i)
    (h7 : d ≤ b+c+e+f)
    (h8 : d+h ≤ b+c+e+f+g+i+j+k)
    (h9 : b ≤ a+c+d)
    (h10 : b+f ≤ a+c+d+e+g+h)
    (h11 : b+f+j+k+l ≤ a+c+d+e+g+h+i+m)
    (h12 : b+f+j ≤ a+c+d+e+g+h+i)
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
  have s4 := step s3 (pk1 h) i
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have s5 := step s4 (pk2 j k l) m
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have hs := finish s5
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout1212 (a b c d e f g h i j k l m : ℕ)
    (h0 : f ≤ g+h)
    (h1 : f+j+k+l ≤ g+h+i+m)
    (h2 : f+j ≤ g+h+i)
    (h3 : l ≤ m)
    (h4 : j+k+l ≤ h+i+m)
    (h5 : j ≤ h+i)
    (h6 : h ≤ e+f+g+i+j+k)
    (h7 : d+e+f ≤ b+c+g+h)
    (h8 : d+e+f+j+k+l ≤ b+c+g+h+i+m)
    (h9 : d+e+f+j ≤ b+c+g+h+i)
    (h10 : d ≤ b+c)
    (h11 : b ≤ a+c+d+e)
    (h12 : b+h ≤ a+c+d+e+f+g+i+j+k)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m]) := by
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
  have hs := finish s4
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout2112 (a b c d e f g h i j k l m : ℕ)
    (h0 : d ≤ e+f)
    (h1 : d+h ≤ e+f+g+i+j+k)
    (h2 : l ≤ m)
    (h3 : j+k+l ≤ h+i+m)
    (h4 : j ≤ h+i)
    (h5 : h ≤ f+g+i+j+k)
    (h6 : f ≤ c+d+e+g+h)
    (h7 : f+j+k+l ≤ c+d+e+g+h+i+m)
    (h8 : f+j ≤ c+d+e+g+h+i)
    (h9 : b+c+d ≤ a+e+f)
    (h10 : b+c+d+h ≤ a+e+f+g+i+j+k)
    (h11 : b ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m]) := by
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
  have hs := finish s4
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout312 (a b c d e f g h i j k l m : ℕ)
    (h0 : e+f ≤ g+h)
    (h1 : e+f+j+k+l ≤ g+h+i+m)
    (h2 : e+f+j ≤ g+h+i)
    (h3 : l ≤ m)
    (h4 : j+k+l ≤ h+i+m)
    (h5 : j ≤ h+i)
    (h6 : h ≤ d+e+f+g+i+j+k)
    (h7 : b+c+d+e+f ≤ a+g+h)
    (h8 : b+c+d+e+f+j+k+l ≤ a+g+h+i+m)
    (h9 : b+c+d+e+f+j ≤ a+g+h+i)
    (h10 : b+c ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m]) := by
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
  have hs := finish s3
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout111211 (a b c d e f g h i j k l m n o : ℕ)
    (h0 : j ≤ k+l)
    (h1 : j+n ≤ k+l+m+o)
    (h2 : n ≤ l+m+o)
    (h3 : l ≤ i+j+k+m+n)
    (h4 : h+i+j ≤ f+g+k+l)
    (h5 : h+i+j+n ≤ f+g+k+l+m+o)
    (h6 : h ≤ f+g)
    (h7 : f ≤ d+e+g+h+i)
    (h8 : f+l ≤ d+e+g+h+i+j+k+m+n)
    (h9 : d ≤ b+c+e+f)
    (h10 : d+h+i+j ≤ b+c+e+f+g+k+l)
    (h11 : d+h+i+j+n ≤ b+c+e+f+g+k+l+m+o)
    (h12 : d+h ≤ b+c+e+f+g)
    (h13 : b ≤ a+c+d)
    (h14 : b+f ≤ a+c+d+e+g+h+i)
    (h15 : b+f+l ≤ a+c+d+e+g+h+i+j+k+m+n)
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
lemma layout1132 (a b c d e f g h i j k l m n o : ℕ)
    (h0 : i+j ≤ k+l+m)
    (h1 : n ≤ o)
    (h2 : l+m+n ≤ h+i+j+k+o)
    (h3 : l ≤ h+i+j+k)
    (h4 : f+g+h+i+j ≤ d+e+k+l+m)
    (h5 : f+g ≤ d+e)
    (h6 : d ≤ b+c+e+f+g+h)
    (h7 : d+l+m+n ≤ b+c+e+f+g+h+i+j+k+o)
    (h8 : d+l ≤ b+c+e+f+g+h+i+j+k)
    (h9 : b ≤ a+c+d)
    (h10 : b+f+g+h+i+j ≤ a+c+d+e+k+l+m)
    (h11 : b+f+g ≤ a+c+d+e)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o]) := by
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
  have hs := finish s4
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout1222 (a b c d e f g h i j k l m n o : ℕ)
    (h0 : f ≤ g+h+i)
    (h1 : f+l+m+n ≤ g+h+i+j+k+o)
    (h2 : f+l ≤ g+h+i+j+k)
    (h3 : j ≤ k+l+m)
    (h4 : n ≤ o)
    (h5 : l+m+n ≤ i+j+k+o)
    (h6 : l ≤ i+j+k)
    (h7 : h+i+j ≤ e+f+g+k+l+m)
    (h8 : h ≤ e+f+g)
    (h9 : d+e+f ≤ b+c+g+h+i)
    (h10 : d+e+f+l+m+n ≤ b+c+g+h+i+j+k+o)
    (h11 : d+e+f+l ≤ b+c+g+h+i+j+k)
    (h12 : d ≤ b+c)
    (h13 : b ≤ a+c+d+e)
    (h14 : b+h+i+j ≤ a+c+d+e+f+g+k+l+m)
    (h15 : b+h ≤ a+c+d+e+f+g)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o]) := by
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
  have hs := finish s4
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout211111 (a b c d e f g h i j k l m n o : ℕ)
    (h0 : d ≤ e+f)
    (h1 : d+h ≤ e+f+g+i+j)
    (h2 : d+h+l ≤ e+f+g+i+j+k+m+n)
    (h3 : n ≤ l+m+o)
    (h4 : l ≤ j+k+m+n)
    (h5 : j ≤ h+i+k+l)
    (h6 : j+n ≤ h+i+k+l+m+o)
    (h7 : h ≤ f+g+i+j)
    (h8 : h+l ≤ f+g+i+j+k+m+n)
    (h9 : f ≤ c+d+e+g+h)
    (h10 : f+j ≤ c+d+e+g+h+i+k+l)
    (h11 : f+j+n ≤ c+d+e+g+h+i+k+l+m+o)
    (h12 : b+c+d ≤ a+e+f)
    (h13 : b+c+d+h ≤ a+e+f+g+i+j)
    (h14 : b+c+d+h+l ≤ a+e+f+g+i+j+k+m+n)
    (h15 : b ≤ a)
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
lemma layout22111 (a b c d e f g h i j k l m n o : ℕ)
    (h0 : d ≤ e+f+g)
    (h1 : d+j ≤ e+f+g+h+i+k+l)
    (h2 : d+j+n ≤ e+f+g+h+i+k+l+m+o)
    (h3 : h ≤ i+j)
    (h4 : h+l ≤ i+j+k+m+n)
    (h5 : n ≤ l+m+o)
    (h6 : l ≤ j+k+m+n)
    (h7 : j ≤ g+h+i+k+l)
    (h8 : j+n ≤ g+h+i+k+l+m+o)
    (h9 : f+g+h ≤ c+d+e+i+j)
    (h10 : f+g+h+l ≤ c+d+e+i+j+k+m+n)
    (h11 : f ≤ c+d+e)
    (h12 : b+c+d ≤ a+e+f+g)
    (h13 : b+c+d+j ≤ a+e+f+g+h+i+k+l)
    (h14 : b+c+d+j+n ≤ a+e+f+g+h+i+k+l+m+o)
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
lemma layout31111 (a b c d e f g h i j k l m n o : ℕ)
    (h0 : e+f ≤ g+h)
    (h1 : e+f+j ≤ g+h+i+k+l)
    (h2 : e+f+j+n ≤ g+h+i+k+l+m+o)
    (h3 : n ≤ l+m+o)
    (h4 : l ≤ j+k+m+n)
    (h5 : j ≤ h+i+k+l)
    (h6 : j+n ≤ h+i+k+l+m+o)
    (h7 : h ≤ d+e+f+g+i+j)
    (h8 : h+l ≤ d+e+f+g+i+j+k+m+n)
    (h9 : b+c+d+e+f ≤ a+g+h)
    (h10 : b+c+d+e+f+j ≤ a+g+h+i+k+l)
    (h11 : b+c+d+e+f+j+n ≤ a+g+h+i+k+l+m+o)
    (h12 : b+c ≤ a)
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
lemma layout421 (a b c d e f g h i j k l m n o : ℕ)
    (h0 : f+g+h ≤ i+j+k)
    (h1 : f+g+h+n ≤ i+j+k+l+m+o)
    (h2 : l ≤ m+n)
    (h3 : n ≤ k+l+m+o)
    (h4 : j+k+l ≤ e+f+g+h+i+m+n)
    (h5 : j ≤ e+f+g+h+i)
    (h6 : b+c+d+e+f+g+h ≤ a+i+j+k)
    (h7 : b+c+d+e+f+g+h+n ≤ a+i+j+k+l+m+o)
    (h8 : b+c+d ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o]) := by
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
  have hs := finish s3
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout112112 (a b c d e f g h i j k l m n o p q : ℕ)
    (h0 : h ≤ i+j)
    (h1 : h+l ≤ i+j+k+m+n+o)
    (h2 : p ≤ q)
    (h3 : n+o+p ≤ l+m+q)
    (h4 : n ≤ l+m)
    (h5 : l ≤ j+k+m+n+o)
    (h6 : j ≤ g+h+i+k+l)
    (h7 : j+n+o+p ≤ g+h+i+k+l+m+q)
    (h8 : j+n ≤ g+h+i+k+l+m)
    (h9 : f+g+h ≤ d+e+i+j)
    (h10 : f+g+h+l ≤ d+e+i+j+k+m+n+o)
    (h11 : f ≤ d+e)
    (h12 : d ≤ b+c+e+f+g)
    (h13 : d+j ≤ b+c+e+f+g+h+i+k+l)
    (h14 : d+j+n+o+p ≤ b+c+e+f+g+h+i+k+l+m+q)
    (h15 : d+j+n ≤ b+c+e+f+g+h+i+k+l+m)
    (h16 : b ≤ a+c+d)
    (h17 : b+f+g+h ≤ a+c+d+e+i+j)
    (h18 : b+f+g+h+l ≤ a+c+d+e+i+j+k+m+n+o)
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
lemma layout12212 (a b c d e f g h i j k l m n o p q : ℕ)
    (h0 : f ≤ g+h+i)
    (h1 : f+l ≤ g+h+i+j+k+m+n+o)
    (h2 : j ≤ k+l)
    (h3 : j+n+o+p ≤ k+l+m+q)
    (h4 : j+n ≤ k+l+m)
    (h5 : p ≤ q)
    (h6 : n+o+p ≤ l+m+q)
    (h7 : n ≤ l+m)
    (h8 : l ≤ i+j+k+m+n+o)
    (h9 : h+i+j ≤ e+f+g+k+l)
    (h10 : h+i+j+n+o+p ≤ e+f+g+k+l+m+q)
    (h11 : h+i+j+n ≤ e+f+g+k+l+m)
    (h12 : h ≤ e+f+g)
    (h13 : d+e+f ≤ b+c+g+h+i)
    (h14 : d+e+f+l ≤ b+c+g+h+i+j+k+m+n+o)
    (h15 : d ≤ b+c)
    (h16 : b ≤ a+c+d+e)
    (h17 : b+h+i+j ≤ a+c+d+e+f+g+k+l)
    (h18 : b+h+i+j+n+o+p ≤ a+c+d+e+f+g+k+l+m+q)
    (h19 : b+h+i+j+n ≤ a+c+d+e+f+g+k+l+m)
    (h20 : b+h ≤ a+c+d+e+f+g)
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
lemma layout211211 (a b c d e f g h i j k l m n o p q : ℕ)
    (h0 : d ≤ e+f)
    (h1 : d+h ≤ e+f+g+i+j+k)
    (h2 : d+h+n ≤ e+f+g+i+j+k+l+m+o+p)
    (h3 : l ≤ m+n)
    (h4 : l+p ≤ m+n+o+q)
    (h5 : p ≤ n+o+q)
    (h6 : n ≤ k+l+m+o+p)
    (h7 : j+k+l ≤ h+i+m+n)
    (h8 : j+k+l+p ≤ h+i+m+n+o+q)
    (h9 : j ≤ h+i)
    (h10 : h ≤ f+g+i+j+k)
    (h11 : h+n ≤ f+g+i+j+k+l+m+o+p)
    (h12 : f ≤ c+d+e+g+h)
    (h13 : f+j+k+l ≤ c+d+e+g+h+i+m+n)
    (h14 : f+j+k+l+p ≤ c+d+e+g+h+i+m+n+o+q)
    (h15 : f+j ≤ c+d+e+g+h+i)
    (h16 : b+c+d ≤ a+e+f)
    (h17 : b+c+d+h ≤ a+e+f+g+i+j+k)
    (h18 : b+c+d+h+n ≤ a+e+f+g+i+j+k+l+m+o+p)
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
lemma layout215 (a b c d e f g h i j k l m n o p q : ℕ)
    (h0 : d ≤ e+f)
    (h1 : d+h+i+j+k+l+m+n+o+p ≤ e+f+g+q)
    (h2 : d+h+i+j+k ≤ e+f+g)
    (h3 : m+n+o+p ≤ q)
    (h4 : h+i+j+k+l+m+n+o+p ≤ f+g+q)
    (h5 : h+i+j+k ≤ f+g)
    (h6 : f ≤ c+d+e+g+h+i+j+k+l)
    (h7 : b+c+d ≤ a+e+f)
    (h8 : b+c+d+h+i+j+k+l+m+n+o+p ≤ a+e+f+g+q)
    (h9 : b+c+d+h+i+j+k ≤ a+e+f+g)
    (h10 : b ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk2 b c d) e
    (first_high (by omega))
    (first_low (by omega))
  have s2 := step s1 (pk1 f) g
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (by omega)))
  have s3 := step s2 (pk5 h i j k l m n o p) q
    (first_high (high (by omega) (low (by omega) (by omega) (by omega))))
    (first_low (low (by omega) (by omega) (high (by omega) (by omega))))
  have hs := finish s3
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout3122 (a b c d e f g h i j k l m n o p q : ℕ)
    (h0 : e+f ≤ g+h)
    (h1 : e+f+j+k+l ≤ g+h+i+m+n+o)
    (h2 : e+f+j ≤ g+h+i)
    (h3 : l ≤ m+n+o)
    (h4 : p ≤ q)
    (h5 : n+o+p ≤ k+l+m+q)
    (h6 : n ≤ k+l+m)
    (h7 : j+k+l ≤ h+i+m+n+o)
    (h8 : j ≤ h+i)
    (h9 : h ≤ d+e+f+g+i+j+k)
    (h10 : h+n+o+p ≤ d+e+f+g+i+j+k+l+m+q)
    (h11 : h+n ≤ d+e+f+g+i+j+k+l+m)
    (h12 : b+c+d+e+f ≤ a+g+h)
    (h13 : b+c+d+e+f+j+k+l ≤ a+g+h+i+m+n+o)
    (h14 : b+c+d+e+f+j ≤ a+g+h+i)
    (h15 : b+c ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q]) := by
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
  have s4 := step s3 (pk2 n o p) q
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have hs := finish s4
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout611 (a b c d e f g h i j k l m n o p q : ℕ)
    (h0 : h+i+j+k+l ≤ m+n)
    (h1 : h+i+j+k+l+p ≤ m+n+o+q)
    (h2 : p ≤ n+o+q)
    (h3 : n ≤ g+h+i+j+k+l+m+o+p)
    (h4 : b+c+d+e+f+g+h+i+j+k+l ≤ a+m+n)
    (h5 : b+c+d+e+f+g+h+i+j+k+l+p ≤ a+m+n+o+q)
    (h6 : b+c+d+e+f ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q]) := by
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
  have hs := finish s3
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout11111211 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : n ≤ o+p)
    (h1 : n+r ≤ o+p+q+s)
    (h2 : r ≤ p+q+s)
    (h3 : p ≤ m+n+o+q+r)
    (h4 : l+m+n ≤ j+k+o+p)
    (h5 : l+m+n+r ≤ j+k+o+p+q+s)
    (h6 : l ≤ j+k)
    (h7 : j ≤ h+i+k+l+m)
    (h8 : j+p ≤ h+i+k+l+m+n+o+q+r)
    (h9 : h ≤ f+g+i+j)
    (h10 : h+l+m+n ≤ f+g+i+j+k+o+p)
    (h11 : h+l+m+n+r ≤ f+g+i+j+k+o+p+q+s)
    (h12 : h+l ≤ f+g+i+j+k)
    (h13 : f ≤ d+e+g+h)
    (h14 : f+j ≤ d+e+g+h+i+k+l+m)
    (h15 : f+j+p ≤ d+e+g+h+i+k+l+m+n+o+q+r)
    (h16 : d ≤ b+c+e+f)
    (h17 : d+h ≤ b+c+e+f+g+i+j)
    (h18 : d+h+l+m+n ≤ b+c+e+f+g+i+j+k+o+p)
    (h19 : d+h+l+m+n+r ≤ b+c+e+f+g+i+j+k+o+p+q+s)
    (h20 : d+h+l ≤ b+c+e+f+g+i+j+k)
    (h21 : b ≤ a+c+d)
    (h22 : b+f ≤ a+c+d+e+g+h)
    (h23 : b+f+j ≤ a+c+d+e+g+h+i+k+l+m)
    (h24 : b+f+j+p ≤ a+c+d+e+g+h+i+k+l+m+n+o+q+r)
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
lemma layout1111311 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : m+n ≤ o+p)
    (h1 : m+n+r ≤ o+p+q+s)
    (h2 : r ≤ p+q+s)
    (h3 : p ≤ l+m+n+o+q+r)
    (h4 : j+k+l+m+n ≤ h+i+o+p)
    (h5 : j+k+l+m+n+r ≤ h+i+o+p+q+s)
    (h6 : j+k ≤ h+i)
    (h7 : h ≤ f+g+i+j+k+l)
    (h8 : h+p ≤ f+g+i+j+k+l+m+n+o+q+r)
    (h9 : f ≤ d+e+g+h)
    (h10 : f+j+k+l+m+n ≤ d+e+g+h+i+o+p)
    (h11 : f+j+k+l+m+n+r ≤ d+e+g+h+i+o+p+q+s)
    (h12 : f+j+k ≤ d+e+g+h+i)
    (h13 : d ≤ b+c+e+f)
    (h14 : d+h ≤ b+c+e+f+g+i+j+k+l)
    (h15 : d+h+p ≤ b+c+e+f+g+i+j+k+l+m+n+o+q+r)
    (h16 : b ≤ a+c+d)
    (h17 : b+f ≤ a+c+d+e+g+h)
    (h18 : b+f+j+k+l+m+n ≤ a+c+d+e+g+h+i+o+p)
    (h19 : b+f+j+k+l+m+n+r ≤ a+c+d+e+g+h+i+o+p+q+s)
    (h20 : b+f+j+k ≤ a+c+d+e+g+h+i)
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
lemma layout1112211 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : j ≤ k+l+m)
    (h1 : j+p ≤ k+l+m+n+o+q+r)
    (h2 : n ≤ o+p)
    (h3 : n+r ≤ o+p+q+s)
    (h4 : r ≤ p+q+s)
    (h5 : p ≤ m+n+o+q+r)
    (h6 : l+m+n ≤ i+j+k+o+p)
    (h7 : l+m+n+r ≤ i+j+k+o+p+q+s)
    (h8 : l ≤ i+j+k)
    (h9 : h+i+j ≤ f+g+k+l+m)
    (h10 : h+i+j+p ≤ f+g+k+l+m+n+o+q+r)
    (h11 : h ≤ f+g)
    (h12 : f ≤ d+e+g+h+i)
    (h13 : f+l+m+n ≤ d+e+g+h+i+j+k+o+p)
    (h14 : f+l+m+n+r ≤ d+e+g+h+i+j+k+o+p+q+s)
    (h15 : f+l ≤ d+e+g+h+i+j+k)
    (h16 : d ≤ b+c+e+f)
    (h17 : d+h+i+j ≤ b+c+e+f+g+k+l+m)
    (h18 : d+h+i+j+p ≤ b+c+e+f+g+k+l+m+n+o+q+r)
    (h19 : d+h ≤ b+c+e+f+g)
    (h20 : b ≤ a+c+d)
    (h21 : b+f ≤ a+c+d+e+g+h+i)
    (h22 : b+f+l+m+n ≤ a+c+d+e+g+h+i+j+k+o+p)
    (h23 : b+f+l+m+n+r ≤ a+c+d+e+g+h+i+j+k+o+p+q+s)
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
lemma layout111411 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : l+m+n ≤ o+p)
    (h1 : l+m+n+r ≤ o+p+q+s)
    (h2 : r ≤ p+q+s)
    (h3 : p ≤ k+l+m+n+o+q+r)
    (h4 : h+i+j+k+l+m+n ≤ f+g+o+p)
    (h5 : h+i+j+k+l+m+n+r ≤ f+g+o+p+q+s)
    (h6 : h+i+j ≤ f+g)
    (h7 : f ≤ d+e+g+h+i+j+k)
    (h8 : f+p ≤ d+e+g+h+i+j+k+l+m+n+o+q+r)
    (h9 : d ≤ b+c+e+f)
    (h10 : d+h+i+j+k+l+m+n ≤ b+c+e+f+g+o+p)
    (h11 : d+h+i+j+k+l+m+n+r ≤ b+c+e+f+g+o+p+q+s)
    (h12 : d+h+i+j ≤ b+c+e+f+g)
    (h13 : b ≤ a+c+d)
    (h14 : b+f ≤ a+c+d+e+g+h+i+j+k)
    (h15 : b+f+p ≤ a+c+d+e+g+h+i+j+k+l+m+n+o+q+r)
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
lemma layout1121211 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : h ≤ i+j)
    (h1 : h+l+m+n ≤ i+j+k+o+p)
    (h2 : h+l+m+n+r ≤ i+j+k+o+p+q+s)
    (h3 : h+l ≤ i+j+k)
    (h4 : n ≤ o+p)
    (h5 : n+r ≤ o+p+q+s)
    (h6 : r ≤ p+q+s)
    (h7 : p ≤ m+n+o+q+r)
    (h8 : l+m+n ≤ j+k+o+p)
    (h9 : l+m+n+r ≤ j+k+o+p+q+s)
    (h10 : l ≤ j+k)
    (h11 : j ≤ g+h+i+k+l+m)
    (h12 : j+p ≤ g+h+i+k+l+m+n+o+q+r)
    (h13 : f+g+h ≤ d+e+i+j)
    (h14 : f+g+h+l+m+n ≤ d+e+i+j+k+o+p)
    (h15 : f+g+h+l+m+n+r ≤ d+e+i+j+k+o+p+q+s)
    (h16 : f+g+h+l ≤ d+e+i+j+k)
    (h17 : f ≤ d+e)
    (h18 : d ≤ b+c+e+f+g)
    (h19 : d+j ≤ b+c+e+f+g+h+i+k+l+m)
    (h20 : d+j+p ≤ b+c+e+f+g+h+i+k+l+m+n+o+q+r)
    (h21 : b ≤ a+c+d)
    (h22 : b+f+g+h ≤ a+c+d+e+i+j)
    (h23 : b+f+g+h+l+m+n ≤ a+c+d+e+i+j+k+o+p)
    (h24 : b+f+g+h+l+m+n+r ≤ a+c+d+e+i+j+k+o+p+q+s)
    (h25 : b+f+g+h+l ≤ a+c+d+e+i+j+k)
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
  have s5 := step s4 (pk2 l m n) o
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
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
lemma layout112311 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : h ≤ i+j+k+l)
    (h1 : h+p ≤ i+j+k+l+m+n+o+q+r)
    (h2 : m+n ≤ o+p)
    (h3 : m+n+r ≤ o+p+q+s)
    (h4 : r ≤ p+q+s)
    (h5 : p ≤ l+m+n+o+q+r)
    (h6 : j+k+l+m+n ≤ g+h+i+o+p)
    (h7 : j+k+l+m+n+r ≤ g+h+i+o+p+q+s)
    (h8 : j+k ≤ g+h+i)
    (h9 : f+g+h ≤ d+e+i+j+k+l)
    (h10 : f+g+h+p ≤ d+e+i+j+k+l+m+n+o+q+r)
    (h11 : f ≤ d+e)
    (h12 : d ≤ b+c+e+f+g)
    (h13 : d+j+k+l+m+n ≤ b+c+e+f+g+h+i+o+p)
    (h14 : d+j+k+l+m+n+r ≤ b+c+e+f+g+h+i+o+p+q+s)
    (h15 : d+j+k ≤ b+c+e+f+g+h+i)
    (h16 : b ≤ a+c+d)
    (h17 : b+f+g+h ≤ a+c+d+e+i+j+k+l)
    (h18 : b+f+g+h+p ≤ a+c+d+e+i+j+k+l+m+n+o+q+r)
    (h19 : b+f ≤ a+c+d+e)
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
lemma layout113211 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : i+j ≤ k+l+m)
    (h1 : i+j+p ≤ k+l+m+n+o+q+r)
    (h2 : n ≤ o+p)
    (h3 : n+r ≤ o+p+q+s)
    (h4 : r ≤ p+q+s)
    (h5 : p ≤ m+n+o+q+r)
    (h6 : l+m+n ≤ h+i+j+k+o+p)
    (h7 : l+m+n+r ≤ h+i+j+k+o+p+q+s)
    (h8 : l ≤ h+i+j+k)
    (h9 : f+g+h+i+j ≤ d+e+k+l+m)
    (h10 : f+g+h+i+j+p ≤ d+e+k+l+m+n+o+q+r)
    (h11 : f+g ≤ d+e)
    (h12 : d ≤ b+c+e+f+g+h)
    (h13 : d+l+m+n ≤ b+c+e+f+g+h+i+j+k+o+p)
    (h14 : d+l+m+n+r ≤ b+c+e+f+g+h+i+j+k+o+p+q+s)
    (h15 : d+l ≤ b+c+e+f+g+h+i+j+k)
    (h16 : b ≤ a+c+d)
    (h17 : b+f+g+h+i+j ≤ a+c+d+e+k+l+m)
    (h18 : b+f+g+h+i+j+p ≤ a+c+d+e+k+l+m+n+o+q+r)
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
  have s4 := step s3 (pk2 l m n) o
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))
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
lemma layout11511 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : k+l+m+n ≤ o+p)
    (h1 : k+l+m+n+r ≤ o+p+q+s)
    (h2 : r ≤ p+q+s)
    (h3 : p ≤ j+k+l+m+n+o+q+r)
    (h4 : f+g+h+i+j+k+l+m+n ≤ d+e+o+p)
    (h5 : f+g+h+i+j+k+l+m+n+r ≤ d+e+o+p+q+s)
    (h6 : f+g+h+i ≤ d+e)
    (h7 : d ≤ b+c+e+f+g+h+i+j)
    (h8 : d+p ≤ b+c+e+f+g+h+i+j+k+l+m+n+o+q+r)
    (h9 : b ≤ a+c+d)
    (h10 : b+f+g+h+i+j+k+l+m+n ≤ a+c+d+e+o+p)
    (h11 : b+f+g+h+i+j+k+l+m+n+r ≤ a+c+d+e+o+p+q+s)
    (h12 : b+f+g+h+i ≤ a+c+d+e)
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
lemma layout1211211 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : f ≤ g+h)
    (h1 : f+j ≤ g+h+i+k+l+m)
    (h2 : f+j+p ≤ g+h+i+k+l+m+n+o+q+r)
    (h3 : n ≤ o+p)
    (h4 : n+r ≤ o+p+q+s)
    (h5 : r ≤ p+q+s)
    (h6 : p ≤ m+n+o+q+r)
    (h7 : l+m+n ≤ j+k+o+p)
    (h8 : l+m+n+r ≤ j+k+o+p+q+s)
    (h9 : l ≤ j+k)
    (h10 : j ≤ h+i+k+l+m)
    (h11 : j+p ≤ h+i+k+l+m+n+o+q+r)
    (h12 : h ≤ e+f+g+i+j)
    (h13 : h+l+m+n ≤ e+f+g+i+j+k+o+p)
    (h14 : h+l+m+n+r ≤ e+f+g+i+j+k+o+p+q+s)
    (h15 : h+l ≤ e+f+g+i+j+k)
    (h16 : d+e+f ≤ b+c+g+h)
    (h17 : d+e+f+j ≤ b+c+g+h+i+k+l+m)
    (h18 : d+e+f+j+p ≤ b+c+g+h+i+k+l+m+n+o+q+r)
    (h19 : d ≤ b+c)
    (h20 : b ≤ a+c+d+e)
    (h21 : b+h ≤ a+c+d+e+f+g+i+j)
    (h22 : b+h+l+m+n ≤ a+c+d+e+f+g+i+j+k+o+p)
    (h23 : b+h+l+m+n+r ≤ a+c+d+e+f+g+i+j+k+o+p+q+s)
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
lemma layout121311 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : f ≤ g+h)
    (h1 : f+j+k+l+m+n ≤ g+h+i+o+p)
    (h2 : f+j+k+l+m+n+r ≤ g+h+i+o+p+q+s)
    (h3 : f+j+k ≤ g+h+i)
    (h4 : m+n ≤ o+p)
    (h5 : m+n+r ≤ o+p+q+s)
    (h6 : r ≤ p+q+s)
    (h7 : p ≤ l+m+n+o+q+r)
    (h8 : j+k+l+m+n ≤ h+i+o+p)
    (h9 : j+k+l+m+n+r ≤ h+i+o+p+q+s)
    (h10 : j+k ≤ h+i)
    (h11 : h ≤ e+f+g+i+j+k+l)
    (h12 : h+p ≤ e+f+g+i+j+k+l+m+n+o+q+r)
    (h13 : d+e+f ≤ b+c+g+h)
    (h14 : d+e+f+j+k+l+m+n ≤ b+c+g+h+i+o+p)
    (h15 : d+e+f+j+k+l+m+n+r ≤ b+c+g+h+i+o+p+q+s)
    (h16 : d+e+f+j+k ≤ b+c+g+h+i)
    (h17 : d ≤ b+c)
    (h18 : b ≤ a+c+d+e)
    (h19 : b+h ≤ a+c+d+e+f+g+i+j+k+l)
    (h20 : b+h+p ≤ a+c+d+e+f+g+i+j+k+l+m+n+o+q+r)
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
lemma layout122211 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : f ≤ g+h+i)
    (h1 : f+l+m+n ≤ g+h+i+j+k+o+p)
    (h2 : f+l+m+n+r ≤ g+h+i+j+k+o+p+q+s)
    (h3 : f+l ≤ g+h+i+j+k)
    (h4 : j ≤ k+l+m)
    (h5 : j+p ≤ k+l+m+n+o+q+r)
    (h6 : n ≤ o+p)
    (h7 : n+r ≤ o+p+q+s)
    (h8 : r ≤ p+q+s)
    (h9 : p ≤ m+n+o+q+r)
    (h10 : l+m+n ≤ i+j+k+o+p)
    (h11 : l+m+n+r ≤ i+j+k+o+p+q+s)
    (h12 : l ≤ i+j+k)
    (h13 : h+i+j ≤ e+f+g+k+l+m)
    (h14 : h+i+j+p ≤ e+f+g+k+l+m+n+o+q+r)
    (h15 : h ≤ e+f+g)
    (h16 : d+e+f ≤ b+c+g+h+i)
    (h17 : d+e+f+l+m+n ≤ b+c+g+h+i+j+k+o+p)
    (h18 : d+e+f+l+m+n+r ≤ b+c+g+h+i+j+k+o+p+q+s)
    (h19 : d+e+f+l ≤ b+c+g+h+i+j+k)
    (h20 : d ≤ b+c)
    (h21 : b ≤ a+c+d+e)
    (h22 : b+h+i+j ≤ a+c+d+e+f+g+k+l+m)
    (h23 : b+h+i+j+p ≤ a+c+d+e+f+g+k+l+m+n+o+q+r)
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
lemma layout12411 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : f ≤ g+h+i+j+k)
    (h1 : f+p ≤ g+h+i+j+k+l+m+n+o+q+r)
    (h2 : l+m+n ≤ o+p)
    (h3 : l+m+n+r ≤ o+p+q+s)
    (h4 : r ≤ p+q+s)
    (h5 : p ≤ k+l+m+n+o+q+r)
    (h6 : h+i+j+k+l+m+n ≤ e+f+g+o+p)
    (h7 : h+i+j+k+l+m+n+r ≤ e+f+g+o+p+q+s)
    (h8 : h+i+j ≤ e+f+g)
    (h9 : d+e+f ≤ b+c+g+h+i+j+k)
    (h10 : d+e+f+p ≤ b+c+g+h+i+j+k+l+m+n+o+q+r)
    (h11 : d ≤ b+c)
    (h12 : b ≤ a+c+d+e)
    (h13 : b+h+i+j+k+l+m+n ≤ a+c+d+e+f+g+o+p)
    (h14 : b+h+i+j+k+l+m+n+r ≤ a+c+d+e+f+g+o+p+q+s)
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
lemma layout131211 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : g+h ≤ i+j)
    (h1 : g+h+l+m+n ≤ i+j+k+o+p)
    (h2 : g+h+l+m+n+r ≤ i+j+k+o+p+q+s)
    (h3 : g+h+l ≤ i+j+k)
    (h4 : n ≤ o+p)
    (h5 : n+r ≤ o+p+q+s)
    (h6 : r ≤ p+q+s)
    (h7 : p ≤ m+n+o+q+r)
    (h8 : l+m+n ≤ j+k+o+p)
    (h9 : l+m+n+r ≤ j+k+o+p+q+s)
    (h10 : l ≤ j+k)
    (h11 : j ≤ f+g+h+i+k+l+m)
    (h12 : j+p ≤ f+g+h+i+k+l+m+n+o+q+r)
    (h13 : d+e+f+g+h ≤ b+c+i+j)
    (h14 : d+e+f+g+h+l+m+n ≤ b+c+i+j+k+o+p)
    (h15 : d+e+f+g+h+l+m+n+r ≤ b+c+i+j+k+o+p+q+s)
    (h16 : d+e+f+g+h+l ≤ b+c+i+j+k)
    (h17 : d+e ≤ b+c)
    (h18 : b ≤ a+c+d+e+f)
    (h19 : b+j ≤ a+c+d+e+f+g+h+i+k+l+m)
    (h20 : b+j+p ≤ a+c+d+e+f+g+h+i+k+l+m+n+o+q+r)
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
lemma layout13311 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : g+h ≤ i+j+k+l)
    (h1 : g+h+p ≤ i+j+k+l+m+n+o+q+r)
    (h2 : m+n ≤ o+p)
    (h3 : m+n+r ≤ o+p+q+s)
    (h4 : r ≤ p+q+s)
    (h5 : p ≤ l+m+n+o+q+r)
    (h6 : j+k+l+m+n ≤ f+g+h+i+o+p)
    (h7 : j+k+l+m+n+r ≤ f+g+h+i+o+p+q+s)
    (h8 : j+k ≤ f+g+h+i)
    (h9 : d+e+f+g+h ≤ b+c+i+j+k+l)
    (h10 : d+e+f+g+h+p ≤ b+c+i+j+k+l+m+n+o+q+r)
    (h11 : d+e ≤ b+c)
    (h12 : b ≤ a+c+d+e+f)
    (h13 : b+j+k+l+m+n ≤ a+c+d+e+f+g+h+i+o+p)
    (h14 : b+j+k+l+m+n+r ≤ a+c+d+e+f+g+h+i+o+p+q+s)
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
lemma layout14211 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : h+i+j ≤ k+l+m)
    (h1 : h+i+j+p ≤ k+l+m+n+o+q+r)
    (h2 : n ≤ o+p)
    (h3 : n+r ≤ o+p+q+s)
    (h4 : r ≤ p+q+s)
    (h5 : p ≤ m+n+o+q+r)
    (h6 : l+m+n ≤ g+h+i+j+k+o+p)
    (h7 : l+m+n+r ≤ g+h+i+j+k+o+p+q+s)
    (h8 : l ≤ g+h+i+j+k)
    (h9 : d+e+f+g+h+i+j ≤ b+c+k+l+m)
    (h10 : d+e+f+g+h+i+j+p ≤ b+c+k+l+m+n+o+q+r)
    (h11 : d+e+f ≤ b+c)
    (h12 : b ≤ a+c+d+e+f+g)
    (h13 : b+l+m+n ≤ a+c+d+e+f+g+h+i+j+k+o+p)
    (h14 : b+l+m+n+r ≤ a+c+d+e+f+g+h+i+j+k+o+p+q+s)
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
lemma layout1611 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : j+k+l+m+n ≤ o+p)
    (h1 : j+k+l+m+n+r ≤ o+p+q+s)
    (h2 : r ≤ p+q+s)
    (h3 : p ≤ i+j+k+l+m+n+o+q+r)
    (h4 : d+e+f+g+h+i+j+k+l+m+n ≤ b+c+o+p)
    (h5 : d+e+f+g+h+i+j+k+l+m+n+r ≤ b+c+o+p+q+s)
    (h6 : d+e+f+g+h ≤ b+c)
    (h7 : b ≤ a+c+d+e+f+g+h+i)
    (h8 : b+p ≤ a+c+d+e+f+g+h+i+j+k+l+m+n+o+q+r)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk1 b) c
    (Nat.zero_le _)
    (first_low (by omega))
  have s2 := step s1 (pk6 d e f g h i j k l m n) o
    (first_high (high (by omega) (by omega)))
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

set_option maxHeartbeats 6000000 in
lemma layout2111211 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : d ≤ e+f)
    (h1 : d+h ≤ e+f+g+i+j)
    (h2 : d+h+l+m+n ≤ e+f+g+i+j+k+o+p)
    (h3 : d+h+l+m+n+r ≤ e+f+g+i+j+k+o+p+q+s)
    (h4 : d+h+l ≤ e+f+g+i+j+k)
    (h5 : n ≤ o+p)
    (h6 : n+r ≤ o+p+q+s)
    (h7 : r ≤ p+q+s)
    (h8 : p ≤ m+n+o+q+r)
    (h9 : l+m+n ≤ j+k+o+p)
    (h10 : l+m+n+r ≤ j+k+o+p+q+s)
    (h11 : l ≤ j+k)
    (h12 : j ≤ h+i+k+l+m)
    (h13 : j+p ≤ h+i+k+l+m+n+o+q+r)
    (h14 : h ≤ f+g+i+j)
    (h15 : h+l+m+n ≤ f+g+i+j+k+o+p)
    (h16 : h+l+m+n+r ≤ f+g+i+j+k+o+p+q+s)
    (h17 : h+l ≤ f+g+i+j+k)
    (h18 : f ≤ c+d+e+g+h)
    (h19 : f+j ≤ c+d+e+g+h+i+k+l+m)
    (h20 : f+j+p ≤ c+d+e+g+h+i+k+l+m+n+o+q+r)
    (h21 : b+c+d ≤ a+e+f)
    (h22 : b+c+d+h ≤ a+e+f+g+i+j)
    (h23 : b+c+d+h+l+m+n ≤ a+e+f+g+i+j+k+o+p)
    (h24 : b+c+d+h+l+m+n+r ≤ a+e+f+g+i+j+k+o+p+q+s)
    (h25 : b+c+d+h+l ≤ a+e+f+g+i+j+k)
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
  have s5 := step s4 (pk2 l m n) o
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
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
lemma layout211311 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : d ≤ e+f)
    (h1 : d+h ≤ e+f+g+i+j+k+l)
    (h2 : d+h+p ≤ e+f+g+i+j+k+l+m+n+o+q+r)
    (h3 : m+n ≤ o+p)
    (h4 : m+n+r ≤ o+p+q+s)
    (h5 : r ≤ p+q+s)
    (h6 : p ≤ l+m+n+o+q+r)
    (h7 : j+k+l+m+n ≤ h+i+o+p)
    (h8 : j+k+l+m+n+r ≤ h+i+o+p+q+s)
    (h9 : j+k ≤ h+i)
    (h10 : h ≤ f+g+i+j+k+l)
    (h11 : h+p ≤ f+g+i+j+k+l+m+n+o+q+r)
    (h12 : f ≤ c+d+e+g+h)
    (h13 : f+j+k+l+m+n ≤ c+d+e+g+h+i+o+p)
    (h14 : f+j+k+l+m+n+r ≤ c+d+e+g+h+i+o+p+q+s)
    (h15 : f+j+k ≤ c+d+e+g+h+i)
    (h16 : b+c+d ≤ a+e+f)
    (h17 : b+c+d+h ≤ a+e+f+g+i+j+k+l)
    (h18 : b+c+d+h+p ≤ a+e+f+g+i+j+k+l+m+n+o+q+r)
    (h19 : b ≤ a)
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
lemma layout212211 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : d ≤ e+f)
    (h1 : d+h+i+j ≤ e+f+g+k+l+m)
    (h2 : d+h+i+j+p ≤ e+f+g+k+l+m+n+o+q+r)
    (h3 : d+h ≤ e+f+g)
    (h4 : j ≤ k+l+m)
    (h5 : j+p ≤ k+l+m+n+o+q+r)
    (h6 : n ≤ o+p)
    (h7 : n+r ≤ o+p+q+s)
    (h8 : r ≤ p+q+s)
    (h9 : p ≤ m+n+o+q+r)
    (h10 : l+m+n ≤ i+j+k+o+p)
    (h11 : l+m+n+r ≤ i+j+k+o+p+q+s)
    (h12 : l ≤ i+j+k)
    (h13 : h+i+j ≤ f+g+k+l+m)
    (h14 : h+i+j+p ≤ f+g+k+l+m+n+o+q+r)
    (h15 : h ≤ f+g)
    (h16 : f ≤ c+d+e+g+h+i)
    (h17 : f+l+m+n ≤ c+d+e+g+h+i+j+k+o+p)
    (h18 : f+l+m+n+r ≤ c+d+e+g+h+i+j+k+o+p+q+s)
    (h19 : f+l ≤ c+d+e+g+h+i+j+k)
    (h20 : b+c+d ≤ a+e+f)
    (h21 : b+c+d+h+i+j ≤ a+e+f+g+k+l+m)
    (h22 : b+c+d+h+i+j+p ≤ a+e+f+g+k+l+m+n+o+q+r)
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
  have s4 := step s3 (pk2 l m n) o
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))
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
lemma layout21411 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : d ≤ e+f)
    (h1 : d+h+i+j+k+l+m+n ≤ e+f+g+o+p)
    (h2 : d+h+i+j+k+l+m+n+r ≤ e+f+g+o+p+q+s)
    (h3 : d+h+i+j ≤ e+f+g)
    (h4 : l+m+n ≤ o+p)
    (h5 : l+m+n+r ≤ o+p+q+s)
    (h6 : r ≤ p+q+s)
    (h7 : p ≤ k+l+m+n+o+q+r)
    (h8 : h+i+j+k+l+m+n ≤ f+g+o+p)
    (h9 : h+i+j+k+l+m+n+r ≤ f+g+o+p+q+s)
    (h10 : h+i+j ≤ f+g)
    (h11 : f ≤ c+d+e+g+h+i+j+k)
    (h12 : f+p ≤ c+d+e+g+h+i+j+k+l+m+n+o+q+r)
    (h13 : b+c+d ≤ a+e+f)
    (h14 : b+c+d+h+i+j+k+l+m+n ≤ a+e+f+g+o+p)
    (h15 : b+c+d+h+i+j+k+l+m+n+r ≤ a+e+f+g+o+p+q+s)
    (h16 : b+c+d+h+i+j ≤ a+e+f+g)
    (h17 : b ≤ a)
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
lemma layout221211 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : d ≤ e+f+g)
    (h1 : d+j ≤ e+f+g+h+i+k+l+m)
    (h2 : d+j+p ≤ e+f+g+h+i+k+l+m+n+o+q+r)
    (h3 : h ≤ i+j)
    (h4 : h+l+m+n ≤ i+j+k+o+p)
    (h5 : h+l+m+n+r ≤ i+j+k+o+p+q+s)
    (h6 : h+l ≤ i+j+k)
    (h7 : n ≤ o+p)
    (h8 : n+r ≤ o+p+q+s)
    (h9 : r ≤ p+q+s)
    (h10 : p ≤ m+n+o+q+r)
    (h11 : l+m+n ≤ j+k+o+p)
    (h12 : l+m+n+r ≤ j+k+o+p+q+s)
    (h13 : l ≤ j+k)
    (h14 : j ≤ g+h+i+k+l+m)
    (h15 : j+p ≤ g+h+i+k+l+m+n+o+q+r)
    (h16 : f+g+h ≤ c+d+e+i+j)
    (h17 : f+g+h+l+m+n ≤ c+d+e+i+j+k+o+p)
    (h18 : f+g+h+l+m+n+r ≤ c+d+e+i+j+k+o+p+q+s)
    (h19 : f+g+h+l ≤ c+d+e+i+j+k)
    (h20 : f ≤ c+d+e)
    (h21 : b+c+d ≤ a+e+f+g)
    (h22 : b+c+d+j ≤ a+e+f+g+h+i+k+l+m)
    (h23 : b+c+d+j+p ≤ a+e+f+g+h+i+k+l+m+n+o+q+r)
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
lemma layout22311 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : d ≤ e+f+g)
    (h1 : d+j+k+l+m+n ≤ e+f+g+h+i+o+p)
    (h2 : d+j+k+l+m+n+r ≤ e+f+g+h+i+o+p+q+s)
    (h3 : d+j+k ≤ e+f+g+h+i)
    (h4 : h ≤ i+j+k+l)
    (h5 : h+p ≤ i+j+k+l+m+n+o+q+r)
    (h6 : m+n ≤ o+p)
    (h7 : m+n+r ≤ o+p+q+s)
    (h8 : r ≤ p+q+s)
    (h9 : p ≤ l+m+n+o+q+r)
    (h10 : j+k+l+m+n ≤ g+h+i+o+p)
    (h11 : j+k+l+m+n+r ≤ g+h+i+o+p+q+s)
    (h12 : j+k ≤ g+h+i)
    (h13 : f+g+h ≤ c+d+e+i+j+k+l)
    (h14 : f+g+h+p ≤ c+d+e+i+j+k+l+m+n+o+q+r)
    (h15 : f ≤ c+d+e)
    (h16 : b+c+d ≤ a+e+f+g)
    (h17 : b+c+d+j+k+l+m+n ≤ a+e+f+g+h+i+o+p)
    (h18 : b+c+d+j+k+l+m+n+r ≤ a+e+f+g+h+i+o+p+q+s)
    (h19 : b+c+d+j+k ≤ a+e+f+g+h+i)
    (h20 : b ≤ a)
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
lemma layout23211 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : d ≤ e+f+g+h)
    (h1 : d+l+m+n ≤ e+f+g+h+i+j+k+o+p)
    (h2 : d+l+m+n+r ≤ e+f+g+h+i+j+k+o+p+q+s)
    (h3 : d+l ≤ e+f+g+h+i+j+k)
    (h4 : i+j ≤ k+l+m)
    (h5 : i+j+p ≤ k+l+m+n+o+q+r)
    (h6 : n ≤ o+p)
    (h7 : n+r ≤ o+p+q+s)
    (h8 : r ≤ p+q+s)
    (h9 : p ≤ m+n+o+q+r)
    (h10 : l+m+n ≤ h+i+j+k+o+p)
    (h11 : l+m+n+r ≤ h+i+j+k+o+p+q+s)
    (h12 : l ≤ h+i+j+k)
    (h13 : f+g+h+i+j ≤ c+d+e+k+l+m)
    (h14 : f+g+h+i+j+p ≤ c+d+e+k+l+m+n+o+q+r)
    (h15 : f+g ≤ c+d+e)
    (h16 : b+c+d ≤ a+e+f+g+h)
    (h17 : b+c+d+l+m+n ≤ a+e+f+g+h+i+j+k+o+p)
    (h18 : b+c+d+l+m+n+r ≤ a+e+f+g+h+i+j+k+o+p+q+s)
    (h19 : b+c+d+l ≤ a+e+f+g+h+i+j+k)
    (h20 : b ≤ a)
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
lemma layout2511 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : d ≤ e+f+g+h+i+j)
    (h1 : d+p ≤ e+f+g+h+i+j+k+l+m+n+o+q+r)
    (h2 : k+l+m+n ≤ o+p)
    (h3 : k+l+m+n+r ≤ o+p+q+s)
    (h4 : r ≤ p+q+s)
    (h5 : p ≤ j+k+l+m+n+o+q+r)
    (h6 : f+g+h+i+j+k+l+m+n ≤ c+d+e+o+p)
    (h7 : f+g+h+i+j+k+l+m+n+r ≤ c+d+e+o+p+q+s)
    (h8 : f+g+h+i ≤ c+d+e)
    (h9 : b+c+d ≤ a+e+f+g+h+i+j)
    (h10 : b+c+d+p ≤ a+e+f+g+h+i+j+k+l+m+n+o+q+r)
    (h11 : b ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk2 b c d) e
    (first_high (by omega))
    (first_low (by omega))
  have s2 := step s1 (pk5 f g h i j k l m n) o
    (first_high (high (by omega) (by omega)))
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

set_option maxHeartbeats 6000000 in
lemma layout311211 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : e+f ≤ g+h)
    (h1 : e+f+j ≤ g+h+i+k+l+m)
    (h2 : e+f+j+p ≤ g+h+i+k+l+m+n+o+q+r)
    (h3 : n ≤ o+p)
    (h4 : n+r ≤ o+p+q+s)
    (h5 : r ≤ p+q+s)
    (h6 : p ≤ m+n+o+q+r)
    (h7 : l+m+n ≤ j+k+o+p)
    (h8 : l+m+n+r ≤ j+k+o+p+q+s)
    (h9 : l ≤ j+k)
    (h10 : j ≤ h+i+k+l+m)
    (h11 : j+p ≤ h+i+k+l+m+n+o+q+r)
    (h12 : h ≤ d+e+f+g+i+j)
    (h13 : h+l+m+n ≤ d+e+f+g+i+j+k+o+p)
    (h14 : h+l+m+n+r ≤ d+e+f+g+i+j+k+o+p+q+s)
    (h15 : h+l ≤ d+e+f+g+i+j+k)
    (h16 : b+c+d+e+f ≤ a+g+h)
    (h17 : b+c+d+e+f+j ≤ a+g+h+i+k+l+m)
    (h18 : b+c+d+e+f+j+p ≤ a+g+h+i+k+l+m+n+o+q+r)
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
  have s4 := step s3 (pk2 l m n) o
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))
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
lemma layout31311 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : e+f ≤ g+h)
    (h1 : e+f+j+k+l+m+n ≤ g+h+i+o+p)
    (h2 : e+f+j+k+l+m+n+r ≤ g+h+i+o+p+q+s)
    (h3 : e+f+j+k ≤ g+h+i)
    (h4 : m+n ≤ o+p)
    (h5 : m+n+r ≤ o+p+q+s)
    (h6 : r ≤ p+q+s)
    (h7 : p ≤ l+m+n+o+q+r)
    (h8 : j+k+l+m+n ≤ h+i+o+p)
    (h9 : j+k+l+m+n+r ≤ h+i+o+p+q+s)
    (h10 : j+k ≤ h+i)
    (h11 : h ≤ d+e+f+g+i+j+k+l)
    (h12 : h+p ≤ d+e+f+g+i+j+k+l+m+n+o+q+r)
    (h13 : b+c+d+e+f ≤ a+g+h)
    (h14 : b+c+d+e+f+j+k+l+m+n ≤ a+g+h+i+o+p)
    (h15 : b+c+d+e+f+j+k+l+m+n+r ≤ a+g+h+i+o+p+q+s)
    (h16 : b+c+d+e+f+j+k ≤ a+g+h+i)
    (h17 : b+c ≤ a)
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
lemma layout32211 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : e+f ≤ g+h+i)
    (h1 : e+f+l+m+n ≤ g+h+i+j+k+o+p)
    (h2 : e+f+l+m+n+r ≤ g+h+i+j+k+o+p+q+s)
    (h3 : e+f+l ≤ g+h+i+j+k)
    (h4 : j ≤ k+l+m)
    (h5 : j+p ≤ k+l+m+n+o+q+r)
    (h6 : n ≤ o+p)
    (h7 : n+r ≤ o+p+q+s)
    (h8 : r ≤ p+q+s)
    (h9 : p ≤ m+n+o+q+r)
    (h10 : l+m+n ≤ i+j+k+o+p)
    (h11 : l+m+n+r ≤ i+j+k+o+p+q+s)
    (h12 : l ≤ i+j+k)
    (h13 : h+i+j ≤ d+e+f+g+k+l+m)
    (h14 : h+i+j+p ≤ d+e+f+g+k+l+m+n+o+q+r)
    (h15 : h ≤ d+e+f+g)
    (h16 : b+c+d+e+f ≤ a+g+h+i)
    (h17 : b+c+d+e+f+l+m+n ≤ a+g+h+i+j+k+o+p)
    (h18 : b+c+d+e+f+l+m+n+r ≤ a+g+h+i+j+k+o+p+q+s)
    (h19 : b+c+d+e+f+l ≤ a+g+h+i+j+k)
    (h20 : b+c ≤ a)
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
lemma layout3411 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : e+f ≤ g+h+i+j+k)
    (h1 : e+f+p ≤ g+h+i+j+k+l+m+n+o+q+r)
    (h2 : l+m+n ≤ o+p)
    (h3 : l+m+n+r ≤ o+p+q+s)
    (h4 : r ≤ p+q+s)
    (h5 : p ≤ k+l+m+n+o+q+r)
    (h6 : h+i+j+k+l+m+n ≤ d+e+f+g+o+p)
    (h7 : h+i+j+k+l+m+n+r ≤ d+e+f+g+o+p+q+s)
    (h8 : h+i+j ≤ d+e+f+g)
    (h9 : b+c+d+e+f ≤ a+g+h+i+j+k)
    (h10 : b+c+d+e+f+p ≤ a+g+h+i+j+k+l+m+n+o+q+r)
    (h11 : b+c ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk3 b c d e f) g
    (first_high (by omega))
    (first_low (by omega))
  have s2 := step s1 (pk4 h i j k l m n) o
    (first_high (high (by omega) (by omega)))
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

set_option maxHeartbeats 6000000 in
lemma layout41211 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : f+g+h ≤ i+j)
    (h1 : f+g+h+l+m+n ≤ i+j+k+o+p)
    (h2 : f+g+h+l+m+n+r ≤ i+j+k+o+p+q+s)
    (h3 : f+g+h+l ≤ i+j+k)
    (h4 : n ≤ o+p)
    (h5 : n+r ≤ o+p+q+s)
    (h6 : r ≤ p+q+s)
    (h7 : p ≤ m+n+o+q+r)
    (h8 : l+m+n ≤ j+k+o+p)
    (h9 : l+m+n+r ≤ j+k+o+p+q+s)
    (h10 : l ≤ j+k)
    (h11 : j ≤ e+f+g+h+i+k+l+m)
    (h12 : j+p ≤ e+f+g+h+i+k+l+m+n+o+q+r)
    (h13 : b+c+d+e+f+g+h ≤ a+i+j)
    (h14 : b+c+d+e+f+g+h+l+m+n ≤ a+i+j+k+o+p)
    (h15 : b+c+d+e+f+g+h+l+m+n+r ≤ a+i+j+k+o+p+q+s)
    (h16 : b+c+d+e+f+g+h+l ≤ a+i+j+k)
    (h17 : b+c+d ≤ a)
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
lemma layout4311 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : f+g+h ≤ i+j+k+l)
    (h1 : f+g+h+p ≤ i+j+k+l+m+n+o+q+r)
    (h2 : m+n ≤ o+p)
    (h3 : m+n+r ≤ o+p+q+s)
    (h4 : r ≤ p+q+s)
    (h5 : p ≤ l+m+n+o+q+r)
    (h6 : j+k+l+m+n ≤ e+f+g+h+i+o+p)
    (h7 : j+k+l+m+n+r ≤ e+f+g+h+i+o+p+q+s)
    (h8 : j+k ≤ e+f+g+h+i)
    (h9 : b+c+d+e+f+g+h ≤ a+i+j+k+l)
    (h10 : b+c+d+e+f+g+h+p ≤ a+i+j+k+l+m+n+o+q+r)
    (h11 : b+c+d ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk4 b c d e f g h) i
    (first_high (by omega))
    (first_low (by omega))
  have s2 := step s1 (pk3 j k l m n) o
    (first_high (high (by omega) (by omega)))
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

set_option maxHeartbeats 6000000 in
lemma layout5211 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : g+h+i+j ≤ k+l+m)
    (h1 : g+h+i+j+p ≤ k+l+m+n+o+q+r)
    (h2 : n ≤ o+p)
    (h3 : n+r ≤ o+p+q+s)
    (h4 : r ≤ p+q+s)
    (h5 : p ≤ m+n+o+q+r)
    (h6 : l+m+n ≤ f+g+h+i+j+k+o+p)
    (h7 : l+m+n+r ≤ f+g+h+i+j+k+o+p+q+s)
    (h8 : l ≤ f+g+h+i+j+k)
    (h9 : b+c+d+e+f+g+h+i+j ≤ a+k+l+m)
    (h10 : b+c+d+e+f+g+h+i+j+p ≤ a+k+l+m+n+o+q+r)
    (h11 : b+c+d+e ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk5 b c d e f g h i j) k
    (first_high (by omega))
    (first_low (by omega))
  have s2 := step s1 (pk2 l m n) o
    (first_high (high (by omega) (by omega)))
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

set_option maxHeartbeats 6000000 in
lemma layout711 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : i+j+k+l+m+n ≤ o+p)
    (h1 : i+j+k+l+m+n+r ≤ o+p+q+s)
    (h2 : r ≤ p+q+s)
    (h3 : p ≤ h+i+j+k+l+m+n+o+q+r)
    (h4 : b+c+d+e+f+g+h+i+j+k+l+m+n ≤ a+o+p)
    (h5 : b+c+d+e+f+g+h+i+j+k+l+m+n+r ≤ a+o+p+q+s)
    (h6 : b+c+d+e+f+g ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk7 b c d e f g h i j k l m n) o
    (first_high (by omega))
    (first_low (by omega))
  have s2 := step s1 (pk1 p) q
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (by omega)))
  have s3 := step s2 (pk1 r) s
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (by omega))))
  have hs := finish s3
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

end HalfZero.Strips.Eighteen
