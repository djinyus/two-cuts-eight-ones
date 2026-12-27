import NewPackets

namespace HalfZero.Strips.Eighteen

set_option maxHeartbeats 6000000 in
lemma layout3 (a b c d e f g : ℕ)
    (h0 : e+f ≤ g)
    (h1 : b+c+d+e+f ≤ a+g)
    (h2 : b+c ≤ a)
    : Feasible (line [a,b,c,d,e,f,g]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk3 b c d e f) g
    (first_high (by omega))
    (first_low (by omega))
  have hs := finish s1
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (by omega))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout111111 (a b c d e f g h i j k l m : ℕ)
    (h0 : l ≤ j+k+m)
    (h1 : j ≤ h+i+k+l)
    (h2 : h ≤ f+g+i+j)
    (h3 : h+l ≤ f+g+i+j+k+m)
    (h4 : f ≤ d+e+g+h)
    (h5 : f+j ≤ d+e+g+h+i+k+l)
    (h6 : d ≤ b+c+e+f)
    (h7 : d+h ≤ b+c+e+f+g+i+j)
    (h8 : d+h+l ≤ b+c+e+f+g+i+j+k+m)
    (h9 : b ≤ a+c+d)
    (h10 : b+f ≤ a+c+d+e+g+h)
    (h11 : b+f+j ≤ a+c+d+e+g+h+i+k+l)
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
  have s5 := step s4 (pk1 j) k
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have s6 := step s5 (pk1 l) m
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))))
  have hs := finish s6
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout12111 (a b c d e f g h i j k l m : ℕ)
    (h0 : f ≤ g+h)
    (h1 : f+j ≤ g+h+i+k+l)
    (h2 : l ≤ j+k+m)
    (h3 : j ≤ h+i+k+l)
    (h4 : h ≤ e+f+g+i+j)
    (h5 : h+l ≤ e+f+g+i+j+k+m)
    (h6 : d+e+f ≤ b+c+g+h)
    (h7 : d+e+f+j ≤ b+c+g+h+i+k+l)
    (h8 : d ≤ b+c)
    (h9 : b ≤ a+c+d+e)
    (h10 : b+h ≤ a+c+d+e+f+g+i+j)
    (h11 : b+h+l ≤ a+c+d+e+f+g+i+j+k+m)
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
lemma layout21111 (a b c d e f g h i j k l m : ℕ)
    (h0 : d ≤ e+f)
    (h1 : d+h ≤ e+f+g+i+j)
    (h2 : d+h+l ≤ e+f+g+i+j+k+m)
    (h3 : l ≤ j+k+m)
    (h4 : j ≤ h+i+k+l)
    (h5 : h ≤ f+g+i+j)
    (h6 : h+l ≤ f+g+i+j+k+m)
    (h7 : f ≤ c+d+e+g+h)
    (h8 : f+j ≤ c+d+e+g+h+i+k+l)
    (h9 : b+c+d ≤ a+e+f)
    (h10 : b+c+d+h ≤ a+e+f+g+i+j)
    (h11 : b+c+d+h+l ≤ a+e+f+g+i+j+k+m)
    (h12 : b ≤ a)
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
lemma layout3111 (a b c d e f g h i j k l m : ℕ)
    (h0 : e+f ≤ g+h)
    (h1 : e+f+j ≤ g+h+i+k+l)
    (h2 : l ≤ j+k+m)
    (h3 : j ≤ h+i+k+l)
    (h4 : h ≤ d+e+f+g+i+j)
    (h5 : h+l ≤ d+e+f+g+i+j+k+m)
    (h6 : b+c+d+e+f ≤ a+g+h)
    (h7 : b+c+d+e+f+j ≤ a+g+h+i+k+l)
    (h8 : b+c ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m]) := by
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
  have hs := finish s4
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout11113 (a b c d e f g h i j k l m n o : ℕ)
    (h0 : m+n ≤ o)
    (h1 : j+k+l+m+n ≤ h+i+o)
    (h2 : j+k ≤ h+i)
    (h3 : h ≤ f+g+i+j+k+l)
    (h4 : f ≤ d+e+g+h)
    (h5 : f+j+k+l+m+n ≤ d+e+g+h+i+o)
    (h6 : f+j+k ≤ d+e+g+h+i)
    (h7 : d ≤ b+c+e+f)
    (h8 : d+h ≤ b+c+e+f+g+i+j+k+l)
    (h9 : b ≤ a+c+d)
    (h10 : b+f ≤ a+c+d+e+g+h)
    (h11 : b+f+j+k+l+m+n ≤ a+c+d+e+g+h+i+o)
    (h12 : b+f+j+k ≤ a+c+d+e+g+h+i)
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
  have s4 := step s3 (pk1 h) i
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have s5 := step s4 (pk3 j k l m n) o
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have hs := finish s5
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout11311 (a b c d e f g h i j k l m n o : ℕ)
    (h0 : i+j ≤ k+l)
    (h1 : i+j+n ≤ k+l+m+o)
    (h2 : n ≤ l+m+o)
    (h3 : l ≤ h+i+j+k+m+n)
    (h4 : f+g+h+i+j ≤ d+e+k+l)
    (h5 : f+g+h+i+j+n ≤ d+e+k+l+m+o)
    (h6 : f+g ≤ d+e)
    (h7 : d ≤ b+c+e+f+g+h)
    (h8 : d+l ≤ b+c+e+f+g+h+i+j+k+m+n)
    (h9 : b ≤ a+c+d)
    (h10 : b+f+g+h+i+j ≤ a+c+d+e+k+l)
    (h11 : b+f+g+h+i+j+n ≤ a+c+d+e+k+l+m+o)
    (h12 : b+f+g ≤ a+c+d+e)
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
lemma layout12211 (a b c d e f g h i j k l m n o : ℕ)
    (h0 : f ≤ g+h+i)
    (h1 : f+l ≤ g+h+i+j+k+m+n)
    (h2 : j ≤ k+l)
    (h3 : j+n ≤ k+l+m+o)
    (h4 : n ≤ l+m+o)
    (h5 : l ≤ i+j+k+m+n)
    (h6 : h+i+j ≤ e+f+g+k+l)
    (h7 : h+i+j+n ≤ e+f+g+k+l+m+o)
    (h8 : h ≤ e+f+g)
    (h9 : d+e+f ≤ b+c+g+h+i)
    (h10 : d+e+f+l ≤ b+c+g+h+i+j+k+m+n)
    (h11 : d ≤ b+c)
    (h12 : b ≤ a+c+d+e)
    (h13 : b+h+i+j ≤ a+c+d+e+f+g+k+l)
    (h14 : b+h+i+j+n ≤ a+c+d+e+f+g+k+l+m+o)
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
lemma layout16 (a b c d e f g h i j k l m n o : ℕ)
    (h0 : j+k+l+m+n ≤ o)
    (h1 : d+e+f+g+h+i+j+k+l+m+n ≤ b+c+o)
    (h2 : d+e+f+g+h ≤ b+c)
    (h3 : b ≤ a+c+d+e+f+g+h+i)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk1 b) c
    (Nat.zero_le _)
    (first_low (by omega))
  have s2 := step s1 (pk6 d e f g h i j k l m n) o
    (first_high (high (by omega) (by omega)))
    (first_low (low (by omega) (by omega) (by omega)))
  have hs := finish s2
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (by omega)))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout214 (a b c d e f g h i j k l m n o : ℕ)
    (h0 : d ≤ e+f)
    (h1 : d+h+i+j+k+l+m+n ≤ e+f+g+o)
    (h2 : d+h+i+j ≤ e+f+g)
    (h3 : l+m+n ≤ o)
    (h4 : h+i+j+k+l+m+n ≤ f+g+o)
    (h5 : h+i+j ≤ f+g)
    (h6 : f ≤ c+d+e+g+h+i+j+k)
    (h7 : b+c+d ≤ a+e+f)
    (h8 : b+c+d+h+i+j+k+l+m+n ≤ a+e+f+g+o)
    (h9 : b+c+d+h+i+j ≤ a+e+f+g)
    (h10 : b ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o]) := by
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
  have hs := finish s3
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout25 (a b c d e f g h i j k l m n o : ℕ)
    (h0 : d ≤ e+f+g+h+i+j)
    (h1 : k+l+m+n ≤ o)
    (h2 : f+g+h+i+j+k+l+m+n ≤ c+d+e+o)
    (h3 : f+g+h+i ≤ c+d+e)
    (h4 : b+c+d ≤ a+e+f+g+h+i+j)
    (h5 : b ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk2 b c d) e
    (first_high (by omega))
    (first_low (by omega))
  have s2 := step s1 (pk5 f g h i j k l m n) o
    (first_high (high (by omega) (by omega)))
    (first_low (low (by omega) (by omega) (by omega)))
  have hs := finish s2
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (by omega)))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout412 (a b c d e f g h i j k l m n o : ℕ)
    (h0 : f+g+h ≤ i+j)
    (h1 : f+g+h+l+m+n ≤ i+j+k+o)
    (h2 : f+g+h+l ≤ i+j+k)
    (h3 : n ≤ o)
    (h4 : l+m+n ≤ j+k+o)
    (h5 : l ≤ j+k)
    (h6 : j ≤ e+f+g+h+i+k+l+m)
    (h7 : b+c+d+e+f+g+h ≤ a+i+j)
    (h8 : b+c+d+e+f+g+h+l+m+n ≤ a+i+j+k+o)
    (h9 : b+c+d+e+f+g+h+l ≤ a+i+j+k)
    (h10 : b+c+d ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o]) := by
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
  have hs := finish s3
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout11114 (a b c d e f g h i j k l m n o p q : ℕ)
    (h0 : n+o+p ≤ q)
    (h1 : j+k+l+m+n+o+p ≤ h+i+q)
    (h2 : j+k+l ≤ h+i)
    (h3 : h ≤ f+g+i+j+k+l+m)
    (h4 : f ≤ d+e+g+h)
    (h5 : f+j+k+l+m+n+o+p ≤ d+e+g+h+i+q)
    (h6 : f+j+k+l ≤ d+e+g+h+i)
    (h7 : d ≤ b+c+e+f)
    (h8 : d+h ≤ b+c+e+f+g+i+j+k+l+m)
    (h9 : b ≤ a+c+d)
    (h10 : b+f ≤ a+c+d+e+g+h)
    (h11 : b+f+j+k+l+m+n+o+p ≤ a+c+d+e+g+h+i+q)
    (h12 : b+f+j+k+l ≤ a+c+d+e+g+h+i)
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
  have s5 := step s4 (pk4 j k l m n o p) q
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have hs := finish s5
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout122111 (a b c d e f g h i j k l m n o p q : ℕ)
    (h0 : f ≤ g+h+i)
    (h1 : f+l ≤ g+h+i+j+k+m+n)
    (h2 : f+l+p ≤ g+h+i+j+k+m+n+o+q)
    (h3 : j ≤ k+l)
    (h4 : j+n ≤ k+l+m+o+p)
    (h5 : p ≤ n+o+q)
    (h6 : n ≤ l+m+o+p)
    (h7 : l ≤ i+j+k+m+n)
    (h8 : l+p ≤ i+j+k+m+n+o+q)
    (h9 : h+i+j ≤ e+f+g+k+l)
    (h10 : h+i+j+n ≤ e+f+g+k+l+m+o+p)
    (h11 : h ≤ e+f+g)
    (h12 : d+e+f ≤ b+c+g+h+i)
    (h13 : d+e+f+l ≤ b+c+g+h+i+j+k+m+n)
    (h14 : d+e+f+l+p ≤ b+c+g+h+i+j+k+m+n+o+q)
    (h15 : d ≤ b+c)
    (h16 : b ≤ a+c+d+e)
    (h17 : b+h+i+j ≤ a+c+d+e+f+g+k+l)
    (h18 : b+h+i+j+n ≤ a+c+d+e+f+g+k+l+m+o+p)
    (h19 : b+h ≤ a+c+d+e+f+g)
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
lemma layout21113 (a b c d e f g h i j k l m n o p q : ℕ)
    (h0 : d ≤ e+f)
    (h1 : d+h ≤ e+f+g+i+j)
    (h2 : d+h+l+m+n+o+p ≤ e+f+g+i+j+k+q)
    (h3 : d+h+l+m ≤ e+f+g+i+j+k)
    (h4 : o+p ≤ q)
    (h5 : l+m+n+o+p ≤ j+k+q)
    (h6 : l+m ≤ j+k)
    (h7 : j ≤ h+i+k+l+m+n)
    (h8 : h ≤ f+g+i+j)
    (h9 : h+l+m+n+o+p ≤ f+g+i+j+k+q)
    (h10 : h+l+m ≤ f+g+i+j+k)
    (h11 : f ≤ c+d+e+g+h)
    (h12 : f+j ≤ c+d+e+g+h+i+k+l+m+n)
    (h13 : b+c+d ≤ a+e+f)
    (h14 : b+c+d+h ≤ a+e+f+g+i+j)
    (h15 : b+c+d+h+l+m+n+o+p ≤ a+e+f+g+i+j+k+q)
    (h16 : b+c+d+h+l+m ≤ a+e+f+g+i+j+k)
    (h17 : b ≤ a)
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
  have s5 := step s4 (pk3 l m n o p) q
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have hs := finish s5
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout2141 (a b c d e f g h i j k l m n o p q : ℕ)
    (h0 : d ≤ e+f)
    (h1 : d+h+i+j+k+l+m+n ≤ e+f+g+o+p)
    (h2 : d+h+i+j ≤ e+f+g)
    (h3 : l+m+n ≤ o+p)
    (h4 : p ≤ k+l+m+n+o+q)
    (h5 : h+i+j+k+l+m+n ≤ f+g+o+p)
    (h6 : h+i+j ≤ f+g)
    (h7 : f ≤ c+d+e+g+h+i+j+k)
    (h8 : f+p ≤ c+d+e+g+h+i+j+k+l+m+n+o+q)
    (h9 : b+c+d ≤ a+e+f)
    (h10 : b+c+d+h+i+j+k+l+m+n ≤ a+e+f+g+o+p)
    (h11 : b+c+d+h+i+j ≤ a+e+f+g)
    (h12 : b ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q]) := by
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
  have hs := finish s4
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout3113 (a b c d e f g h i j k l m n o p q : ℕ)
    (h0 : e+f ≤ g+h)
    (h1 : e+f+j ≤ g+h+i+k+l+m+n)
    (h2 : o+p ≤ q)
    (h3 : l+m+n+o+p ≤ j+k+q)
    (h4 : l+m ≤ j+k)
    (h5 : j ≤ h+i+k+l+m+n)
    (h6 : h ≤ d+e+f+g+i+j)
    (h7 : h+l+m+n+o+p ≤ d+e+f+g+i+j+k+q)
    (h8 : h+l+m ≤ d+e+f+g+i+j+k)
    (h9 : b+c+d+e+f ≤ a+g+h)
    (h10 : b+c+d+e+f+j ≤ a+g+h+i+k+l+m+n)
    (h11 : b+c ≤ a)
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
  have s4 := step s3 (pk3 l m n o p) q
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have hs := finish s4
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout512 (a b c d e f g h i j k l m n o p q : ℕ)
    (h0 : g+h+i+j ≤ k+l)
    (h1 : g+h+i+j+n+o+p ≤ k+l+m+q)
    (h2 : g+h+i+j+n ≤ k+l+m)
    (h3 : p ≤ q)
    (h4 : n+o+p ≤ l+m+q)
    (h5 : n ≤ l+m)
    (h6 : l ≤ f+g+h+i+j+k+m+n+o)
    (h7 : b+c+d+e+f+g+h+i+j ≤ a+k+l)
    (h8 : b+c+d+e+f+g+h+i+j+n+o+p ≤ a+k+l+m+q)
    (h9 : b+c+d+e+f+g+h+i+j+n ≤ a+k+l+m)
    (h10 : b+c+d+e ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk5 b c d e f g h i j) k
    (first_high (by omega))
    (first_low (by omega))
  have s2 := step s1 (pk1 l) m
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (by omega)))
  have s3 := step s2 (pk2 n o p) q
    (first_high (high (by omega) (low (by omega) (by omega) (by omega))))
    (first_low (low (by omega) (by omega) (high (by omega) (by omega))))
  have hs := finish s3
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout1111113 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : q+r ≤ s)
    (h1 : n+o+p+q+r ≤ l+m+s)
    (h2 : n+o ≤ l+m)
    (h3 : l ≤ j+k+m+n+o+p)
    (h4 : j ≤ h+i+k+l)
    (h5 : j+n+o+p+q+r ≤ h+i+k+l+m+s)
    (h6 : j+n+o ≤ h+i+k+l+m)
    (h7 : h ≤ f+g+i+j)
    (h8 : h+l ≤ f+g+i+j+k+m+n+o+p)
    (h9 : f ≤ d+e+g+h)
    (h10 : f+j ≤ d+e+g+h+i+k+l)
    (h11 : f+j+n+o+p+q+r ≤ d+e+g+h+i+k+l+m+s)
    (h12 : f+j+n+o ≤ d+e+g+h+i+k+l+m)
    (h13 : d ≤ b+c+e+f)
    (h14 : d+h ≤ b+c+e+f+g+i+j)
    (h15 : d+h+l ≤ b+c+e+f+g+i+j+k+m+n+o+p)
    (h16 : b ≤ a+c+d)
    (h17 : b+f ≤ a+c+d+e+g+h)
    (h18 : b+f+j ≤ a+c+d+e+g+h+i+k+l)
    (h19 : b+f+j+n+o+p+q+r ≤ a+c+d+e+g+h+i+k+l+m+s)
    (h20 : b+f+j+n+o ≤ a+c+d+e+g+h+i+k+l+m)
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
  have s7 := step s6 (pk3 n o p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))))
  have hs := finish s7
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout111123 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : l ≤ m+n+o+p)
    (h1 : q+r ≤ s)
    (h2 : n+o+p+q+r ≤ k+l+m+s)
    (h3 : n+o ≤ k+l+m)
    (h4 : j+k+l ≤ h+i+m+n+o+p)
    (h5 : j ≤ h+i)
    (h6 : h ≤ f+g+i+j+k)
    (h7 : h+n+o+p+q+r ≤ f+g+i+j+k+l+m+s)
    (h8 : h+n+o ≤ f+g+i+j+k+l+m)
    (h9 : f ≤ d+e+g+h)
    (h10 : f+j+k+l ≤ d+e+g+h+i+m+n+o+p)
    (h11 : f+j ≤ d+e+g+h+i)
    (h12 : d ≤ b+c+e+f)
    (h13 : d+h ≤ b+c+e+f+g+i+j+k)
    (h14 : d+h+n+o+p+q+r ≤ b+c+e+f+g+i+j+k+l+m+s)
    (h15 : d+h+n+o ≤ b+c+e+f+g+i+j+k+l+m)
    (h16 : b ≤ a+c+d)
    (h17 : b+f ≤ a+c+d+e+g+h)
    (h18 : b+f+j+k+l ≤ a+c+d+e+g+h+i+m+n+o+p)
    (h19 : b+f+j ≤ a+c+d+e+g+h+i)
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
  have s6 := step s5 (pk3 n o p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))))
  have hs := finish s6
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout111213 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : j ≤ k+l)
    (h1 : j+n+o+p+q+r ≤ k+l+m+s)
    (h2 : j+n+o ≤ k+l+m)
    (h3 : q+r ≤ s)
    (h4 : n+o+p+q+r ≤ l+m+s)
    (h5 : n+o ≤ l+m)
    (h6 : l ≤ i+j+k+m+n+o+p)
    (h7 : h+i+j ≤ f+g+k+l)
    (h8 : h+i+j+n+o+p+q+r ≤ f+g+k+l+m+s)
    (h9 : h+i+j+n+o ≤ f+g+k+l+m)
    (h10 : h ≤ f+g)
    (h11 : f ≤ d+e+g+h+i)
    (h12 : f+l ≤ d+e+g+h+i+j+k+m+n+o+p)
    (h13 : d ≤ b+c+e+f)
    (h14 : d+h+i+j ≤ b+c+e+f+g+k+l)
    (h15 : d+h+i+j+n+o+p+q+r ≤ b+c+e+f+g+k+l+m+s)
    (h16 : d+h+i+j+n+o ≤ b+c+e+f+g+k+l+m)
    (h17 : d+h ≤ b+c+e+f+g)
    (h18 : b ≤ a+c+d)
    (h19 : b+f ≤ a+c+d+e+g+h+i)
    (h20 : b+f+l ≤ a+c+d+e+g+h+i+j+k+m+n+o+p)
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
  have s6 := step s5 (pk3 n o p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))))
  have hs := finish s6
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout11133 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : k+l ≤ m+n+o+p)
    (h1 : q+r ≤ s)
    (h2 : n+o+p+q+r ≤ j+k+l+m+s)
    (h3 : n+o ≤ j+k+l+m)
    (h4 : h+i+j+k+l ≤ f+g+m+n+o+p)
    (h5 : h+i ≤ f+g)
    (h6 : f ≤ d+e+g+h+i+j)
    (h7 : f+n+o+p+q+r ≤ d+e+g+h+i+j+k+l+m+s)
    (h8 : f+n+o ≤ d+e+g+h+i+j+k+l+m)
    (h9 : d ≤ b+c+e+f)
    (h10 : d+h+i+j+k+l ≤ b+c+e+f+g+m+n+o+p)
    (h11 : d+h+i ≤ b+c+e+f+g)
    (h12 : b ≤ a+c+d)
    (h13 : b+f ≤ a+c+d+e+g+h+i+j)
    (h14 : b+f+n+o+p+q+r ≤ a+c+d+e+g+h+i+j+k+l+m+s)
    (h15 : b+f+n+o ≤ a+c+d+e+g+h+i+j+k+l+m)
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
  have s5 := step s4 (pk3 n o p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have hs := finish s5
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout112113 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : h ≤ i+j)
    (h1 : h+l ≤ i+j+k+m+n+o+p)
    (h2 : q+r ≤ s)
    (h3 : n+o+p+q+r ≤ l+m+s)
    (h4 : n+o ≤ l+m)
    (h5 : l ≤ j+k+m+n+o+p)
    (h6 : j ≤ g+h+i+k+l)
    (h7 : j+n+o+p+q+r ≤ g+h+i+k+l+m+s)
    (h8 : j+n+o ≤ g+h+i+k+l+m)
    (h9 : f+g+h ≤ d+e+i+j)
    (h10 : f+g+h+l ≤ d+e+i+j+k+m+n+o+p)
    (h11 : f ≤ d+e)
    (h12 : d ≤ b+c+e+f+g)
    (h13 : d+j ≤ b+c+e+f+g+h+i+k+l)
    (h14 : d+j+n+o+p+q+r ≤ b+c+e+f+g+h+i+k+l+m+s)
    (h15 : d+j+n+o ≤ b+c+e+f+g+h+i+k+l+m)
    (h16 : b ≤ a+c+d)
    (h17 : b+f+g+h ≤ a+c+d+e+i+j)
    (h18 : b+f+g+h+l ≤ a+c+d+e+i+j+k+m+n+o+p)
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
  have s4 := step s3 (pk1 j) k
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have s5 := step s4 (pk1 l) m
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have s6 := step s5 (pk3 n o p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))))
  have hs := finish s6
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout11223 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : h ≤ i+j+k)
    (h1 : h+n+o+p+q+r ≤ i+j+k+l+m+s)
    (h2 : h+n+o ≤ i+j+k+l+m)
    (h3 : l ≤ m+n+o+p)
    (h4 : q+r ≤ s)
    (h5 : n+o+p+q+r ≤ k+l+m+s)
    (h6 : n+o ≤ k+l+m)
    (h7 : j+k+l ≤ g+h+i+m+n+o+p)
    (h8 : j ≤ g+h+i)
    (h9 : f+g+h ≤ d+e+i+j+k)
    (h10 : f+g+h+n+o+p+q+r ≤ d+e+i+j+k+l+m+s)
    (h11 : f+g+h+n+o ≤ d+e+i+j+k+l+m)
    (h12 : f ≤ d+e)
    (h13 : d ≤ b+c+e+f+g)
    (h14 : d+j+k+l ≤ b+c+e+f+g+h+i+m+n+o+p)
    (h15 : d+j ≤ b+c+e+f+g+h+i)
    (h16 : b ≤ a+c+d)
    (h17 : b+f+g+h ≤ a+c+d+e+i+j+k)
    (h18 : b+f+g+h+n+o+p+q+r ≤ a+c+d+e+i+j+k+l+m+s)
    (h19 : b+f+g+h+n+o ≤ a+c+d+e+i+j+k+l+m)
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
  have s4 := step s3 (pk2 j k l) m
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have s5 := step s4 (pk3 n o p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have hs := finish s5
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout11313 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : i+j ≤ k+l)
    (h1 : i+j+n+o+p+q+r ≤ k+l+m+s)
    (h2 : i+j+n+o ≤ k+l+m)
    (h3 : q+r ≤ s)
    (h4 : n+o+p+q+r ≤ l+m+s)
    (h5 : n+o ≤ l+m)
    (h6 : l ≤ h+i+j+k+m+n+o+p)
    (h7 : f+g+h+i+j ≤ d+e+k+l)
    (h8 : f+g+h+i+j+n+o+p+q+r ≤ d+e+k+l+m+s)
    (h9 : f+g+h+i+j+n+o ≤ d+e+k+l+m)
    (h10 : f+g ≤ d+e)
    (h11 : d ≤ b+c+e+f+g+h)
    (h12 : d+l ≤ b+c+e+f+g+h+i+j+k+m+n+o+p)
    (h13 : b ≤ a+c+d)
    (h14 : b+f+g+h+i+j ≤ a+c+d+e+k+l)
    (h15 : b+f+g+h+i+j+n+o+p+q+r ≤ a+c+d+e+k+l+m+s)
    (h16 : b+f+g+h+i+j+n+o ≤ a+c+d+e+k+l+m)
    (h17 : b+f+g ≤ a+c+d+e)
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
  have s5 := step s4 (pk3 n o p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have hs := finish s5
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout1143 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : j+k+l ≤ m+n+o+p)
    (h1 : q+r ≤ s)
    (h2 : n+o+p+q+r ≤ i+j+k+l+m+s)
    (h3 : n+o ≤ i+j+k+l+m)
    (h4 : f+g+h+i+j+k+l ≤ d+e+m+n+o+p)
    (h5 : f+g+h ≤ d+e)
    (h6 : d ≤ b+c+e+f+g+h+i)
    (h7 : d+n+o+p+q+r ≤ b+c+e+f+g+h+i+j+k+l+m+s)
    (h8 : d+n+o ≤ b+c+e+f+g+h+i+j+k+l+m)
    (h9 : b ≤ a+c+d)
    (h10 : b+f+g+h+i+j+k+l ≤ a+c+d+e+m+n+o+p)
    (h11 : b+f+g+h ≤ a+c+d+e)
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
  have s4 := step s3 (pk3 n o p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have hs := finish s4
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout121113 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : f ≤ g+h)
    (h1 : f+j ≤ g+h+i+k+l)
    (h2 : f+j+n+o+p+q+r ≤ g+h+i+k+l+m+s)
    (h3 : f+j+n+o ≤ g+h+i+k+l+m)
    (h4 : q+r ≤ s)
    (h5 : n+o+p+q+r ≤ l+m+s)
    (h6 : n+o ≤ l+m)
    (h7 : l ≤ j+k+m+n+o+p)
    (h8 : j ≤ h+i+k+l)
    (h9 : j+n+o+p+q+r ≤ h+i+k+l+m+s)
    (h10 : j+n+o ≤ h+i+k+l+m)
    (h11 : h ≤ e+f+g+i+j)
    (h12 : h+l ≤ e+f+g+i+j+k+m+n+o+p)
    (h13 : d+e+f ≤ b+c+g+h)
    (h14 : d+e+f+j ≤ b+c+g+h+i+k+l)
    (h15 : d+e+f+j+n+o+p+q+r ≤ b+c+g+h+i+k+l+m+s)
    (h16 : d+e+f+j+n+o ≤ b+c+g+h+i+k+l+m)
    (h17 : d ≤ b+c)
    (h18 : b ≤ a+c+d+e)
    (h19 : b+h ≤ a+c+d+e+f+g+i+j)
    (h20 : b+h+l ≤ a+c+d+e+f+g+i+j+k+m+n+o+p)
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
  have s6 := step s5 (pk3 n o p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))))
  have hs := finish s6
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout12123 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : f ≤ g+h)
    (h1 : f+j+k+l ≤ g+h+i+m+n+o+p)
    (h2 : f+j ≤ g+h+i)
    (h3 : l ≤ m+n+o+p)
    (h4 : q+r ≤ s)
    (h5 : n+o+p+q+r ≤ k+l+m+s)
    (h6 : n+o ≤ k+l+m)
    (h7 : j+k+l ≤ h+i+m+n+o+p)
    (h8 : j ≤ h+i)
    (h9 : h ≤ e+f+g+i+j+k)
    (h10 : h+n+o+p+q+r ≤ e+f+g+i+j+k+l+m+s)
    (h11 : h+n+o ≤ e+f+g+i+j+k+l+m)
    (h12 : d+e+f ≤ b+c+g+h)
    (h13 : d+e+f+j+k+l ≤ b+c+g+h+i+m+n+o+p)
    (h14 : d+e+f+j ≤ b+c+g+h+i)
    (h15 : d ≤ b+c)
    (h16 : b ≤ a+c+d+e)
    (h17 : b+h ≤ a+c+d+e+f+g+i+j+k)
    (h18 : b+h+n+o+p+q+r ≤ a+c+d+e+f+g+i+j+k+l+m+s)
    (h19 : b+h+n+o ≤ a+c+d+e+f+g+i+j+k+l+m)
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
  have s5 := step s4 (pk3 n o p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have hs := finish s5
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout12213 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : f ≤ g+h+i)
    (h1 : f+l ≤ g+h+i+j+k+m+n+o+p)
    (h2 : j ≤ k+l)
    (h3 : j+n+o+p+q+r ≤ k+l+m+s)
    (h4 : j+n+o ≤ k+l+m)
    (h5 : q+r ≤ s)
    (h6 : n+o+p+q+r ≤ l+m+s)
    (h7 : n+o ≤ l+m)
    (h8 : l ≤ i+j+k+m+n+o+p)
    (h9 : h+i+j ≤ e+f+g+k+l)
    (h10 : h+i+j+n+o+p+q+r ≤ e+f+g+k+l+m+s)
    (h11 : h+i+j+n+o ≤ e+f+g+k+l+m)
    (h12 : h ≤ e+f+g)
    (h13 : d+e+f ≤ b+c+g+h+i)
    (h14 : d+e+f+l ≤ b+c+g+h+i+j+k+m+n+o+p)
    (h15 : d ≤ b+c)
    (h16 : b ≤ a+c+d+e)
    (h17 : b+h+i+j ≤ a+c+d+e+f+g+k+l)
    (h18 : b+h+i+j+n+o+p+q+r ≤ a+c+d+e+f+g+k+l+m+s)
    (h19 : b+h+i+j+n+o ≤ a+c+d+e+f+g+k+l+m)
    (h20 : b+h ≤ a+c+d+e+f+g)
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
  have s5 := step s4 (pk3 n o p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have hs := finish s5
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout1233 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : f ≤ g+h+i+j)
    (h1 : f+n+o+p+q+r ≤ g+h+i+j+k+l+m+s)
    (h2 : f+n+o ≤ g+h+i+j+k+l+m)
    (h3 : k+l ≤ m+n+o+p)
    (h4 : q+r ≤ s)
    (h5 : n+o+p+q+r ≤ j+k+l+m+s)
    (h6 : n+o ≤ j+k+l+m)
    (h7 : h+i+j+k+l ≤ e+f+g+m+n+o+p)
    (h8 : h+i ≤ e+f+g)
    (h9 : d+e+f ≤ b+c+g+h+i+j)
    (h10 : d+e+f+n+o+p+q+r ≤ b+c+g+h+i+j+k+l+m+s)
    (h11 : d+e+f+n+o ≤ b+c+g+h+i+j+k+l+m)
    (h12 : d ≤ b+c)
    (h13 : b ≤ a+c+d+e)
    (h14 : b+h+i+j+k+l ≤ a+c+d+e+f+g+m+n+o+p)
    (h15 : b+h+i ≤ a+c+d+e+f+g)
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
  have s4 := step s3 (pk3 n o p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have hs := finish s4
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout13113 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : g+h ≤ i+j)
    (h1 : g+h+l ≤ i+j+k+m+n+o+p)
    (h2 : q+r ≤ s)
    (h3 : n+o+p+q+r ≤ l+m+s)
    (h4 : n+o ≤ l+m)
    (h5 : l ≤ j+k+m+n+o+p)
    (h6 : j ≤ f+g+h+i+k+l)
    (h7 : j+n+o+p+q+r ≤ f+g+h+i+k+l+m+s)
    (h8 : j+n+o ≤ f+g+h+i+k+l+m)
    (h9 : d+e+f+g+h ≤ b+c+i+j)
    (h10 : d+e+f+g+h+l ≤ b+c+i+j+k+m+n+o+p)
    (h11 : d+e ≤ b+c)
    (h12 : b ≤ a+c+d+e+f)
    (h13 : b+j ≤ a+c+d+e+f+g+h+i+k+l)
    (h14 : b+j+n+o+p+q+r ≤ a+c+d+e+f+g+h+i+k+l+m+s)
    (h15 : b+j+n+o ≤ a+c+d+e+f+g+h+i+k+l+m)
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
  have s5 := step s4 (pk3 n o p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have hs := finish s5
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout1323 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : g+h ≤ i+j+k)
    (h1 : g+h+n+o+p+q+r ≤ i+j+k+l+m+s)
    (h2 : g+h+n+o ≤ i+j+k+l+m)
    (h3 : l ≤ m+n+o+p)
    (h4 : q+r ≤ s)
    (h5 : n+o+p+q+r ≤ k+l+m+s)
    (h6 : n+o ≤ k+l+m)
    (h7 : j+k+l ≤ f+g+h+i+m+n+o+p)
    (h8 : j ≤ f+g+h+i)
    (h9 : d+e+f+g+h ≤ b+c+i+j+k)
    (h10 : d+e+f+g+h+n+o+p+q+r ≤ b+c+i+j+k+l+m+s)
    (h11 : d+e+f+g+h+n+o ≤ b+c+i+j+k+l+m)
    (h12 : d+e ≤ b+c)
    (h13 : b ≤ a+c+d+e+f)
    (h14 : b+j+k+l ≤ a+c+d+e+f+g+h+i+m+n+o+p)
    (h15 : b+j ≤ a+c+d+e+f+g+h+i)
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
  have s4 := step s3 (pk3 n o p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have hs := finish s4
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout1413 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : h+i+j ≤ k+l)
    (h1 : h+i+j+n+o+p+q+r ≤ k+l+m+s)
    (h2 : h+i+j+n+o ≤ k+l+m)
    (h3 : q+r ≤ s)
    (h4 : n+o+p+q+r ≤ l+m+s)
    (h5 : n+o ≤ l+m)
    (h6 : l ≤ g+h+i+j+k+m+n+o+p)
    (h7 : d+e+f+g+h+i+j ≤ b+c+k+l)
    (h8 : d+e+f+g+h+i+j+n+o+p+q+r ≤ b+c+k+l+m+s)
    (h9 : d+e+f+g+h+i+j+n+o ≤ b+c+k+l+m)
    (h10 : d+e+f ≤ b+c)
    (h11 : b ≤ a+c+d+e+f+g)
    (h12 : b+l ≤ a+c+d+e+f+g+h+i+j+k+m+n+o+p)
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
  have s4 := step s3 (pk3 n o p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have hs := finish s4
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout153 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : i+j+k+l ≤ m+n+o+p)
    (h1 : q+r ≤ s)
    (h2 : n+o+p+q+r ≤ h+i+j+k+l+m+s)
    (h3 : n+o ≤ h+i+j+k+l+m)
    (h4 : d+e+f+g+h+i+j+k+l ≤ b+c+m+n+o+p)
    (h5 : d+e+f+g ≤ b+c)
    (h6 : b ≤ a+c+d+e+f+g+h)
    (h7 : b+n+o+p+q+r ≤ a+c+d+e+f+g+h+i+j+k+l+m+s)
    (h8 : b+n+o ≤ a+c+d+e+f+g+h+i+j+k+l+m)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk1 b) c
    (Nat.zero_le _)
    (first_low (by omega))
  have s2 := step s1 (pk5 d e f g h i j k l) m
    (first_high (high (by omega) (by omega)))
    (first_low (low (by omega) (by omega) (by omega)))
  have s3 := step s2 (pk3 n o p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (by omega))))
    (first_low (low (by omega) (by omega) (high (by omega) (by omega))))
  have hs := finish s3
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout211113 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : d ≤ e+f)
    (h1 : d+h ≤ e+f+g+i+j)
    (h2 : d+h+l ≤ e+f+g+i+j+k+m+n+o+p)
    (h3 : q+r ≤ s)
    (h4 : n+o+p+q+r ≤ l+m+s)
    (h5 : n+o ≤ l+m)
    (h6 : l ≤ j+k+m+n+o+p)
    (h7 : j ≤ h+i+k+l)
    (h8 : j+n+o+p+q+r ≤ h+i+k+l+m+s)
    (h9 : j+n+o ≤ h+i+k+l+m)
    (h10 : h ≤ f+g+i+j)
    (h11 : h+l ≤ f+g+i+j+k+m+n+o+p)
    (h12 : f ≤ c+d+e+g+h)
    (h13 : f+j ≤ c+d+e+g+h+i+k+l)
    (h14 : f+j+n+o+p+q+r ≤ c+d+e+g+h+i+k+l+m+s)
    (h15 : f+j+n+o ≤ c+d+e+g+h+i+k+l+m)
    (h16 : b+c+d ≤ a+e+f)
    (h17 : b+c+d+h ≤ a+e+f+g+i+j)
    (h18 : b+c+d+h+l ≤ a+e+f+g+i+j+k+m+n+o+p)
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
  have s4 := step s3 (pk1 j) k
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have s5 := step s4 (pk1 l) m
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have s6 := step s5 (pk3 n o p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))))
  have hs := finish s6
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout21123 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : d ≤ e+f)
    (h1 : d+h ≤ e+f+g+i+j+k)
    (h2 : d+h+n+o+p+q+r ≤ e+f+g+i+j+k+l+m+s)
    (h3 : d+h+n+o ≤ e+f+g+i+j+k+l+m)
    (h4 : l ≤ m+n+o+p)
    (h5 : q+r ≤ s)
    (h6 : n+o+p+q+r ≤ k+l+m+s)
    (h7 : n+o ≤ k+l+m)
    (h8 : j+k+l ≤ h+i+m+n+o+p)
    (h9 : j ≤ h+i)
    (h10 : h ≤ f+g+i+j+k)
    (h11 : h+n+o+p+q+r ≤ f+g+i+j+k+l+m+s)
    (h12 : h+n+o ≤ f+g+i+j+k+l+m)
    (h13 : f ≤ c+d+e+g+h)
    (h14 : f+j+k+l ≤ c+d+e+g+h+i+m+n+o+p)
    (h15 : f+j ≤ c+d+e+g+h+i)
    (h16 : b+c+d ≤ a+e+f)
    (h17 : b+c+d+h ≤ a+e+f+g+i+j+k)
    (h18 : b+c+d+h+n+o+p+q+r ≤ a+e+f+g+i+j+k+l+m+s)
    (h19 : b+c+d+h+n+o ≤ a+e+f+g+i+j+k+l+m)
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
  have s4 := step s3 (pk2 j k l) m
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have s5 := step s4 (pk3 n o p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have hs := finish s5
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout21213 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : d ≤ e+f)
    (h1 : d+h+i+j ≤ e+f+g+k+l)
    (h2 : d+h+i+j+n+o+p+q+r ≤ e+f+g+k+l+m+s)
    (h3 : d+h+i+j+n+o ≤ e+f+g+k+l+m)
    (h4 : d+h ≤ e+f+g)
    (h5 : j ≤ k+l)
    (h6 : j+n+o+p+q+r ≤ k+l+m+s)
    (h7 : j+n+o ≤ k+l+m)
    (h8 : q+r ≤ s)
    (h9 : n+o+p+q+r ≤ l+m+s)
    (h10 : n+o ≤ l+m)
    (h11 : l ≤ i+j+k+m+n+o+p)
    (h12 : h+i+j ≤ f+g+k+l)
    (h13 : h+i+j+n+o+p+q+r ≤ f+g+k+l+m+s)
    (h14 : h+i+j+n+o ≤ f+g+k+l+m)
    (h15 : h ≤ f+g)
    (h16 : f ≤ c+d+e+g+h+i)
    (h17 : f+l ≤ c+d+e+g+h+i+j+k+m+n+o+p)
    (h18 : b+c+d ≤ a+e+f)
    (h19 : b+c+d+h+i+j ≤ a+e+f+g+k+l)
    (h20 : b+c+d+h+i+j+n+o+p+q+r ≤ a+e+f+g+k+l+m+s)
    (h21 : b+c+d+h+i+j+n+o ≤ a+e+f+g+k+l+m)
    (h22 : b+c+d+h ≤ a+e+f+g)
    (h23 : b ≤ a)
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
  have s5 := step s4 (pk3 n o p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have hs := finish s5
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout2133 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : d ≤ e+f)
    (h1 : d+h+i+j+k+l ≤ e+f+g+m+n+o+p)
    (h2 : d+h+i ≤ e+f+g)
    (h3 : k+l ≤ m+n+o+p)
    (h4 : q+r ≤ s)
    (h5 : n+o+p+q+r ≤ j+k+l+m+s)
    (h6 : n+o ≤ j+k+l+m)
    (h7 : h+i+j+k+l ≤ f+g+m+n+o+p)
    (h8 : h+i ≤ f+g)
    (h9 : f ≤ c+d+e+g+h+i+j)
    (h10 : f+n+o+p+q+r ≤ c+d+e+g+h+i+j+k+l+m+s)
    (h11 : f+n+o ≤ c+d+e+g+h+i+j+k+l+m)
    (h12 : b+c+d ≤ a+e+f)
    (h13 : b+c+d+h+i+j+k+l ≤ a+e+f+g+m+n+o+p)
    (h14 : b+c+d+h+i ≤ a+e+f+g)
    (h15 : b ≤ a)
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
  have s4 := step s3 (pk3 n o p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have hs := finish s4
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout22113 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : d ≤ e+f+g)
    (h1 : d+j ≤ e+f+g+h+i+k+l)
    (h2 : d+j+n+o+p+q+r ≤ e+f+g+h+i+k+l+m+s)
    (h3 : d+j+n+o ≤ e+f+g+h+i+k+l+m)
    (h4 : h ≤ i+j)
    (h5 : h+l ≤ i+j+k+m+n+o+p)
    (h6 : q+r ≤ s)
    (h7 : n+o+p+q+r ≤ l+m+s)
    (h8 : n+o ≤ l+m)
    (h9 : l ≤ j+k+m+n+o+p)
    (h10 : j ≤ g+h+i+k+l)
    (h11 : j+n+o+p+q+r ≤ g+h+i+k+l+m+s)
    (h12 : j+n+o ≤ g+h+i+k+l+m)
    (h13 : f+g+h ≤ c+d+e+i+j)
    (h14 : f+g+h+l ≤ c+d+e+i+j+k+m+n+o+p)
    (h15 : f ≤ c+d+e)
    (h16 : b+c+d ≤ a+e+f+g)
    (h17 : b+c+d+j ≤ a+e+f+g+h+i+k+l)
    (h18 : b+c+d+j+n+o+p+q+r ≤ a+e+f+g+h+i+k+l+m+s)
    (h19 : b+c+d+j+n+o ≤ a+e+f+g+h+i+k+l+m)
    (h20 : b ≤ a)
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
  have s5 := step s4 (pk3 n o p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have hs := finish s5
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout2223 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : d ≤ e+f+g)
    (h1 : d+j+k+l ≤ e+f+g+h+i+m+n+o+p)
    (h2 : d+j ≤ e+f+g+h+i)
    (h3 : h ≤ i+j+k)
    (h4 : h+n+o+p+q+r ≤ i+j+k+l+m+s)
    (h5 : h+n+o ≤ i+j+k+l+m)
    (h6 : l ≤ m+n+o+p)
    (h7 : q+r ≤ s)
    (h8 : n+o+p+q+r ≤ k+l+m+s)
    (h9 : n+o ≤ k+l+m)
    (h10 : j+k+l ≤ g+h+i+m+n+o+p)
    (h11 : j ≤ g+h+i)
    (h12 : f+g+h ≤ c+d+e+i+j+k)
    (h13 : f+g+h+n+o+p+q+r ≤ c+d+e+i+j+k+l+m+s)
    (h14 : f+g+h+n+o ≤ c+d+e+i+j+k+l+m)
    (h15 : f ≤ c+d+e)
    (h16 : b+c+d ≤ a+e+f+g)
    (h17 : b+c+d+j+k+l ≤ a+e+f+g+h+i+m+n+o+p)
    (h18 : b+c+d+j ≤ a+e+f+g+h+i)
    (h19 : b ≤ a)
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
  have s4 := step s3 (pk3 n o p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have hs := finish s4
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout2313 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : d ≤ e+f+g+h)
    (h1 : d+l ≤ e+f+g+h+i+j+k+m+n+o+p)
    (h2 : i+j ≤ k+l)
    (h3 : i+j+n+o+p+q+r ≤ k+l+m+s)
    (h4 : i+j+n+o ≤ k+l+m)
    (h5 : q+r ≤ s)
    (h6 : n+o+p+q+r ≤ l+m+s)
    (h7 : n+o ≤ l+m)
    (h8 : l ≤ h+i+j+k+m+n+o+p)
    (h9 : f+g+h+i+j ≤ c+d+e+k+l)
    (h10 : f+g+h+i+j+n+o+p+q+r ≤ c+d+e+k+l+m+s)
    (h11 : f+g+h+i+j+n+o ≤ c+d+e+k+l+m)
    (h12 : f+g ≤ c+d+e)
    (h13 : b+c+d ≤ a+e+f+g+h)
    (h14 : b+c+d+l ≤ a+e+f+g+h+i+j+k+m+n+o+p)
    (h15 : b ≤ a)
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
  have s4 := step s3 (pk3 n o p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have hs := finish s4
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout243 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : d ≤ e+f+g+h+i)
    (h1 : d+n+o+p+q+r ≤ e+f+g+h+i+j+k+l+m+s)
    (h2 : d+n+o ≤ e+f+g+h+i+j+k+l+m)
    (h3 : j+k+l ≤ m+n+o+p)
    (h4 : q+r ≤ s)
    (h5 : n+o+p+q+r ≤ i+j+k+l+m+s)
    (h6 : n+o ≤ i+j+k+l+m)
    (h7 : f+g+h+i+j+k+l ≤ c+d+e+m+n+o+p)
    (h8 : f+g+h ≤ c+d+e)
    (h9 : b+c+d ≤ a+e+f+g+h+i)
    (h10 : b+c+d+n+o+p+q+r ≤ a+e+f+g+h+i+j+k+l+m+s)
    (h11 : b+c+d+n+o ≤ a+e+f+g+h+i+j+k+l+m)
    (h12 : b ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk2 b c d) e
    (first_high (by omega))
    (first_low (by omega))
  have s2 := step s1 (pk4 f g h i j k l) m
    (first_high (high (by omega) (by omega)))
    (first_low (low (by omega) (by omega) (by omega)))
  have s3 := step s2 (pk3 n o p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (by omega))))
    (first_low (low (by omega) (by omega) (high (by omega) (by omega))))
  have hs := finish s3
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout31113 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : e+f ≤ g+h)
    (h1 : e+f+j ≤ g+h+i+k+l)
    (h2 : e+f+j+n+o+p+q+r ≤ g+h+i+k+l+m+s)
    (h3 : e+f+j+n+o ≤ g+h+i+k+l+m)
    (h4 : q+r ≤ s)
    (h5 : n+o+p+q+r ≤ l+m+s)
    (h6 : n+o ≤ l+m)
    (h7 : l ≤ j+k+m+n+o+p)
    (h8 : j ≤ h+i+k+l)
    (h9 : j+n+o+p+q+r ≤ h+i+k+l+m+s)
    (h10 : j+n+o ≤ h+i+k+l+m)
    (h11 : h ≤ d+e+f+g+i+j)
    (h12 : h+l ≤ d+e+f+g+i+j+k+m+n+o+p)
    (h13 : b+c+d+e+f ≤ a+g+h)
    (h14 : b+c+d+e+f+j ≤ a+g+h+i+k+l)
    (h15 : b+c+d+e+f+j+n+o+p+q+r ≤ a+g+h+i+k+l+m+s)
    (h16 : b+c+d+e+f+j+n+o ≤ a+g+h+i+k+l+m)
    (h17 : b+c ≤ a)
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
  have s5 := step s4 (pk3 n o p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have hs := finish s5
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout3123 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : e+f ≤ g+h)
    (h1 : e+f+j+k+l ≤ g+h+i+m+n+o+p)
    (h2 : e+f+j ≤ g+h+i)
    (h3 : l ≤ m+n+o+p)
    (h4 : q+r ≤ s)
    (h5 : n+o+p+q+r ≤ k+l+m+s)
    (h6 : n+o ≤ k+l+m)
    (h7 : j+k+l ≤ h+i+m+n+o+p)
    (h8 : j ≤ h+i)
    (h9 : h ≤ d+e+f+g+i+j+k)
    (h10 : h+n+o+p+q+r ≤ d+e+f+g+i+j+k+l+m+s)
    (h11 : h+n+o ≤ d+e+f+g+i+j+k+l+m)
    (h12 : b+c+d+e+f ≤ a+g+h)
    (h13 : b+c+d+e+f+j+k+l ≤ a+g+h+i+m+n+o+p)
    (h14 : b+c+d+e+f+j ≤ a+g+h+i)
    (h15 : b+c ≤ a)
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
  have s4 := step s3 (pk3 n o p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have hs := finish s4
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout3213 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : e+f ≤ g+h+i)
    (h1 : e+f+l ≤ g+h+i+j+k+m+n+o+p)
    (h2 : j ≤ k+l)
    (h3 : j+n+o+p+q+r ≤ k+l+m+s)
    (h4 : j+n+o ≤ k+l+m)
    (h5 : q+r ≤ s)
    (h6 : n+o+p+q+r ≤ l+m+s)
    (h7 : n+o ≤ l+m)
    (h8 : l ≤ i+j+k+m+n+o+p)
    (h9 : h+i+j ≤ d+e+f+g+k+l)
    (h10 : h+i+j+n+o+p+q+r ≤ d+e+f+g+k+l+m+s)
    (h11 : h+i+j+n+o ≤ d+e+f+g+k+l+m)
    (h12 : h ≤ d+e+f+g)
    (h13 : b+c+d+e+f ≤ a+g+h+i)
    (h14 : b+c+d+e+f+l ≤ a+g+h+i+j+k+m+n+o+p)
    (h15 : b+c ≤ a)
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
  have s4 := step s3 (pk3 n o p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have hs := finish s4
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout333 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : e+f ≤ g+h+i+j)
    (h1 : e+f+n+o+p+q+r ≤ g+h+i+j+k+l+m+s)
    (h2 : e+f+n+o ≤ g+h+i+j+k+l+m)
    (h3 : k+l ≤ m+n+o+p)
    (h4 : q+r ≤ s)
    (h5 : n+o+p+q+r ≤ j+k+l+m+s)
    (h6 : n+o ≤ j+k+l+m)
    (h7 : h+i+j+k+l ≤ d+e+f+g+m+n+o+p)
    (h8 : h+i ≤ d+e+f+g)
    (h9 : b+c+d+e+f ≤ a+g+h+i+j)
    (h10 : b+c+d+e+f+n+o+p+q+r ≤ a+g+h+i+j+k+l+m+s)
    (h11 : b+c+d+e+f+n+o ≤ a+g+h+i+j+k+l+m)
    (h12 : b+c ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk3 b c d e f) g
    (first_high (by omega))
    (first_low (by omega))
  have s2 := step s1 (pk3 h i j k l) m
    (first_high (high (by omega) (by omega)))
    (first_low (low (by omega) (by omega) (by omega)))
  have s3 := step s2 (pk3 n o p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (by omega))))
    (first_low (low (by omega) (by omega) (high (by omega) (by omega))))
  have hs := finish s3
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout4113 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : f+g+h ≤ i+j)
    (h1 : f+g+h+l ≤ i+j+k+m+n+o+p)
    (h2 : q+r ≤ s)
    (h3 : n+o+p+q+r ≤ l+m+s)
    (h4 : n+o ≤ l+m)
    (h5 : l ≤ j+k+m+n+o+p)
    (h6 : j ≤ e+f+g+h+i+k+l)
    (h7 : j+n+o+p+q+r ≤ e+f+g+h+i+k+l+m+s)
    (h8 : j+n+o ≤ e+f+g+h+i+k+l+m)
    (h9 : b+c+d+e+f+g+h ≤ a+i+j)
    (h10 : b+c+d+e+f+g+h+l ≤ a+i+j+k+m+n+o+p)
    (h11 : b+c+d ≤ a)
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
  have s4 := step s3 (pk3 n o p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have hs := finish s4
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout423 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : f+g+h ≤ i+j+k)
    (h1 : f+g+h+n+o+p+q+r ≤ i+j+k+l+m+s)
    (h2 : f+g+h+n+o ≤ i+j+k+l+m)
    (h3 : l ≤ m+n+o+p)
    (h4 : q+r ≤ s)
    (h5 : n+o+p+q+r ≤ k+l+m+s)
    (h6 : n+o ≤ k+l+m)
    (h7 : j+k+l ≤ e+f+g+h+i+m+n+o+p)
    (h8 : j ≤ e+f+g+h+i)
    (h9 : b+c+d+e+f+g+h ≤ a+i+j+k)
    (h10 : b+c+d+e+f+g+h+n+o+p+q+r ≤ a+i+j+k+l+m+s)
    (h11 : b+c+d+e+f+g+h+n+o ≤ a+i+j+k+l+m)
    (h12 : b+c+d ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk4 b c d e f g h) i
    (first_high (by omega))
    (first_low (by omega))
  have s2 := step s1 (pk2 j k l) m
    (first_high (high (by omega) (by omega)))
    (first_low (low (by omega) (by omega) (by omega)))
  have s3 := step s2 (pk3 n o p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (by omega))))
    (first_low (low (by omega) (by omega) (high (by omega) (by omega))))
  have hs := finish s3
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout513 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : g+h+i+j ≤ k+l)
    (h1 : g+h+i+j+n+o+p+q+r ≤ k+l+m+s)
    (h2 : g+h+i+j+n+o ≤ k+l+m)
    (h3 : q+r ≤ s)
    (h4 : n+o+p+q+r ≤ l+m+s)
    (h5 : n+o ≤ l+m)
    (h6 : l ≤ f+g+h+i+j+k+m+n+o+p)
    (h7 : b+c+d+e+f+g+h+i+j ≤ a+k+l)
    (h8 : b+c+d+e+f+g+h+i+j+n+o+p+q+r ≤ a+k+l+m+s)
    (h9 : b+c+d+e+f+g+h+i+j+n+o ≤ a+k+l+m)
    (h10 : b+c+d+e ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk5 b c d e f g h i j) k
    (first_high (by omega))
    (first_low (by omega))
  have s2 := step s1 (pk1 l) m
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (by omega)))
  have s3 := step s2 (pk3 n o p q r) s
    (first_high (high (by omega) (low (by omega) (by omega) (by omega))))
    (first_low (low (by omega) (by omega) (high (by omega) (by omega))))
  have hs := finish s3
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout63 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : h+i+j+k+l ≤ m+n+o+p)
    (h1 : q+r ≤ s)
    (h2 : n+o+p+q+r ≤ g+h+i+j+k+l+m+s)
    (h3 : n+o ≤ g+h+i+j+k+l+m)
    (h4 : b+c+d+e+f+g+h+i+j+k+l ≤ a+m+n+o+p)
    (h5 : b+c+d+e+f ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk6 b c d e f g h i j k l) m
    (first_high (by omega))
    (first_low (by omega))
  have s2 := step s1 (pk3 n o p q r) s
    (first_high (high (by omega) (by omega)))
    (first_low (low (by omega) (by omega) (by omega)))
  have hs := finish s2
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (by omega)))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

end HalfZero.Strips.Eighteen
