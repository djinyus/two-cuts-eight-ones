import NewPackets

namespace HalfZero.Strips.Eighteen

set_option maxHeartbeats 6000000 in
lemma layout2 (a b c d e : ℕ)
    (h0 : d ≤ e)
    (h1 : b+c+d ≤ a+e)
    (h2 : b ≤ a)
    : Feasible (line [a,b,c,d,e]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk2 b c d) e
    (first_high (by omega))
    (first_low (by omega))
  have hs := finish s1
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (by omega))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout5 (a b c d e f g h i j k : ℕ)
    (h0 : g+h+i+j ≤ k)
    (h1 : b+c+d+e+f+g+h+i+j ≤ a+k)
    (h2 : b+c+d+e ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk5 b c d e f g h i j) k
    (first_high (by omega))
    (first_low (by omega))
  have hs := finish s1
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (by omega))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout114 (a b c d e f g h i j k l m : ℕ)
    (h0 : j+k+l ≤ m)
    (h1 : f+g+h+i+j+k+l ≤ d+e+m)
    (h2 : f+g+h ≤ d+e)
    (h3 : d ≤ b+c+e+f+g+h+i)
    (h4 : b ≤ a+c+d)
    (h5 : b+f+g+h+i+j+k+l ≤ a+c+d+e+m)
    (h6 : b+f+g+h ≤ a+c+d+e)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m]) := by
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
  have hs := finish s3
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout15 (a b c d e f g h i j k l m : ℕ)
    (h0 : i+j+k+l ≤ m)
    (h1 : d+e+f+g+h+i+j+k+l ≤ b+c+m)
    (h2 : d+e+f+g ≤ b+c)
    (h3 : b ≤ a+c+d+e+f+g+h)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk1 b) c
    (Nat.zero_le _)
    (first_low (by omega))
  have s2 := step s1 (pk5 d e f g h i j k l) m
    (first_high (high (by omega) (by omega)))
    (first_low (low (by omega) (by omega) (by omega)))
  have hs := finish s2
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (by omega)))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout24 (a b c d e f g h i j k l m : ℕ)
    (h0 : d ≤ e+f+g+h+i)
    (h1 : j+k+l ≤ m)
    (h2 : f+g+h+i+j+k+l ≤ c+d+e+m)
    (h3 : f+g+h ≤ c+d+e)
    (h4 : b+c+d ≤ a+e+f+g+h+i)
    (h5 : b ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk2 b c d) e
    (first_high (by omega))
    (first_low (by omega))
  have s2 := step s1 (pk4 f g h i j k l) m
    (first_high (high (by omega) (by omega)))
    (first_low (low (by omega) (by omega) (by omega)))
  have hs := finish s2
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (by omega)))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout111112 (a b c d e f g h i j k l m n o : ℕ)
    (h0 : n ≤ o)
    (h1 : l+m+n ≤ j+k+o)
    (h2 : l ≤ j+k)
    (h3 : j ≤ h+i+k+l+m)
    (h4 : h ≤ f+g+i+j)
    (h5 : h+l+m+n ≤ f+g+i+j+k+o)
    (h6 : h+l ≤ f+g+i+j+k)
    (h7 : f ≤ d+e+g+h)
    (h8 : f+j ≤ d+e+g+h+i+k+l+m)
    (h9 : d ≤ b+c+e+f)
    (h10 : d+h ≤ b+c+e+f+g+i+j)
    (h11 : d+h+l+m+n ≤ b+c+e+f+g+i+j+k+o)
    (h12 : d+h+l ≤ b+c+e+f+g+i+j+k)
    (h13 : b ≤ a+c+d)
    (h14 : b+f ≤ a+c+d+e+g+h)
    (h15 : b+f+j ≤ a+c+d+e+g+h+i+k+l+m)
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
  have s5 := step s4 (pk1 j) k
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have s6 := step s5 (pk2 l m n) o
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))))
  have hs := finish s6
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout1123 (a b c d e f g h i j k l m n o : ℕ)
    (h0 : h ≤ i+j+k+l)
    (h1 : m+n ≤ o)
    (h2 : j+k+l+m+n ≤ g+h+i+o)
    (h3 : j+k ≤ g+h+i)
    (h4 : f+g+h ≤ d+e+i+j+k+l)
    (h5 : f ≤ d+e)
    (h6 : d ≤ b+c+e+f+g)
    (h7 : d+j+k+l+m+n ≤ b+c+e+f+g+h+i+o)
    (h8 : d+j+k ≤ b+c+e+f+g+h+i)
    (h9 : b ≤ a+c+d)
    (h10 : b+f+g+h ≤ a+c+d+e+i+j+k+l)
    (h11 : b+f ≤ a+c+d+e)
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
  have s4 := step s3 (pk3 j k l m n) o
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have hs := finish s4
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout1213 (a b c d e f g h i j k l m n o : ℕ)
    (h0 : f ≤ g+h)
    (h1 : f+j+k+l+m+n ≤ g+h+i+o)
    (h2 : f+j+k ≤ g+h+i)
    (h3 : m+n ≤ o)
    (h4 : j+k+l+m+n ≤ h+i+o)
    (h5 : j+k ≤ h+i)
    (h6 : h ≤ e+f+g+i+j+k+l)
    (h7 : d+e+f ≤ b+c+g+h)
    (h8 : d+e+f+j+k+l+m+n ≤ b+c+g+h+i+o)
    (h9 : d+e+f+j+k ≤ b+c+g+h+i)
    (h10 : d ≤ b+c)
    (h11 : b ≤ a+c+d+e)
    (h12 : b+h ≤ a+c+d+e+f+g+i+j+k+l)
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
  have s4 := step s3 (pk3 j k l m n) o
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have hs := finish s4
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout151 (a b c d e f g h i j k l m n o : ℕ)
    (h0 : i+j+k+l ≤ m+n)
    (h1 : n ≤ h+i+j+k+l+m+o)
    (h2 : d+e+f+g+h+i+j+k+l ≤ b+c+m+n)
    (h3 : d+e+f+g ≤ b+c)
    (h4 : b ≤ a+c+d+e+f+g+h)
    (h5 : b+n ≤ a+c+d+e+f+g+h+i+j+k+l+m+o)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o]) := by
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
  have hs := finish s3
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout2131 (a b c d e f g h i j k l m n o : ℕ)
    (h0 : d ≤ e+f)
    (h1 : d+h+i+j+k+l ≤ e+f+g+m+n)
    (h2 : d+h+i ≤ e+f+g)
    (h3 : k+l ≤ m+n)
    (h4 : n ≤ j+k+l+m+o)
    (h5 : h+i+j+k+l ≤ f+g+m+n)
    (h6 : h+i ≤ f+g)
    (h7 : f ≤ c+d+e+g+h+i+j)
    (h8 : f+n ≤ c+d+e+g+h+i+j+k+l+m+o)
    (h9 : b+c+d ≤ a+e+f)
    (h10 : b+c+d+h+i+j+k+l ≤ a+e+f+g+m+n)
    (h11 : b+c+d+h+i ≤ a+e+f+g)
    (h12 : b ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o]) := by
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
  have hs := finish s4
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout241 (a b c d e f g h i j k l m n o : ℕ)
    (h0 : d ≤ e+f+g+h+i)
    (h1 : d+n ≤ e+f+g+h+i+j+k+l+m+o)
    (h2 : j+k+l ≤ m+n)
    (h3 : n ≤ i+j+k+l+m+o)
    (h4 : f+g+h+i+j+k+l ≤ c+d+e+m+n)
    (h5 : f+g+h ≤ c+d+e)
    (h6 : b+c+d ≤ a+e+f+g+h+i)
    (h7 : b+c+d+n ≤ a+e+f+g+h+i+j+k+l+m+o)
    (h8 : b ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o]) := by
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
  have hs := finish s3
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout4111 (a b c d e f g h i j k l m n o : ℕ)
    (h0 : f+g+h ≤ i+j)
    (h1 : f+g+h+l ≤ i+j+k+m+n)
    (h2 : n ≤ l+m+o)
    (h3 : l ≤ j+k+m+n)
    (h4 : j ≤ e+f+g+h+i+k+l)
    (h5 : j+n ≤ e+f+g+h+i+k+l+m+o)
    (h6 : b+c+d+e+f+g+h ≤ a+i+j)
    (h7 : b+c+d+e+f+g+h+l ≤ a+i+j+k+m+n)
    (h8 : b+c+d ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o]) := by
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
  have hs := finish s4
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout111122 (a b c d e f g h i j k l m n o p q : ℕ)
    (h0 : l ≤ m+n+o)
    (h1 : p ≤ q)
    (h2 : n+o+p ≤ k+l+m+q)
    (h3 : n ≤ k+l+m)
    (h4 : j+k+l ≤ h+i+m+n+o)
    (h5 : j ≤ h+i)
    (h6 : h ≤ f+g+i+j+k)
    (h7 : h+n+o+p ≤ f+g+i+j+k+l+m+q)
    (h8 : h+n ≤ f+g+i+j+k+l+m)
    (h9 : f ≤ d+e+g+h)
    (h10 : f+j+k+l ≤ d+e+g+h+i+m+n+o)
    (h11 : f+j ≤ d+e+g+h+i)
    (h12 : d ≤ b+c+e+f)
    (h13 : d+h ≤ b+c+e+f+g+i+j+k)
    (h14 : d+h+n+o+p ≤ b+c+e+f+g+i+j+k+l+m+q)
    (h15 : d+h+n ≤ b+c+e+f+g+i+j+k+l+m)
    (h16 : b ≤ a+c+d)
    (h17 : b+f ≤ a+c+d+e+g+h)
    (h18 : b+f+j+k+l ≤ a+c+d+e+g+h+i+m+n+o)
    (h19 : b+f+j ≤ a+c+d+e+g+h+i)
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
  have s5 := step s4 (pk2 j k l) m
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have s6 := step s5 (pk2 n o p) q
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))))
  have hs := finish s6
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout12131 (a b c d e f g h i j k l m n o p q : ℕ)
    (h0 : f ≤ g+h)
    (h1 : f+j+k+l+m+n ≤ g+h+i+o+p)
    (h2 : f+j+k ≤ g+h+i)
    (h3 : m+n ≤ o+p)
    (h4 : p ≤ l+m+n+o+q)
    (h5 : j+k+l+m+n ≤ h+i+o+p)
    (h6 : j+k ≤ h+i)
    (h7 : h ≤ e+f+g+i+j+k+l)
    (h8 : h+p ≤ e+f+g+i+j+k+l+m+n+o+q)
    (h9 : d+e+f ≤ b+c+g+h)
    (h10 : d+e+f+j+k+l+m+n ≤ b+c+g+h+i+o+p)
    (h11 : d+e+f+j+k ≤ b+c+g+h+i)
    (h12 : d ≤ b+c)
    (h13 : b ≤ a+c+d+e)
    (h14 : b+h ≤ a+c+d+e+f+g+i+j+k+l)
    (h15 : b+h+p ≤ a+c+d+e+f+g+i+j+k+l+m+n+o+q)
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
  have s4 := step s3 (pk3 j k l m n) o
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
lemma layout211121 (a b c d e f g h i j k l m n o p q : ℕ)
    (h0 : d ≤ e+f)
    (h1 : d+h ≤ e+f+g+i+j)
    (h2 : d+h+l+m+n ≤ e+f+g+i+j+k+o+p)
    (h3 : d+h+l ≤ e+f+g+i+j+k)
    (h4 : n ≤ o+p)
    (h5 : p ≤ m+n+o+q)
    (h6 : l+m+n ≤ j+k+o+p)
    (h7 : l ≤ j+k)
    (h8 : j ≤ h+i+k+l+m)
    (h9 : j+p ≤ h+i+k+l+m+n+o+q)
    (h10 : h ≤ f+g+i+j)
    (h11 : h+l+m+n ≤ f+g+i+j+k+o+p)
    (h12 : h+l ≤ f+g+i+j+k)
    (h13 : f ≤ c+d+e+g+h)
    (h14 : f+j ≤ c+d+e+g+h+i+k+l+m)
    (h15 : f+j+p ≤ c+d+e+g+h+i+k+l+m+n+o+q)
    (h16 : b+c+d ≤ a+e+f)
    (h17 : b+c+d+h ≤ a+e+f+g+i+j)
    (h18 : b+c+d+h+l+m+n ≤ a+e+f+g+i+j+k+o+p)
    (h19 : b+c+d+h+l ≤ a+e+f+g+i+j+k)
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
  have s4 := step s3 (pk1 j) k
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have s5 := step s4 (pk2 l m n) o
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have s6 := step s5 (pk1 p) q
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))))
  have hs := finish s6
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout2132 (a b c d e f g h i j k l m n o p q : ℕ)
    (h0 : d ≤ e+f)
    (h1 : d+h+i+j+k+l ≤ e+f+g+m+n+o)
    (h2 : d+h+i ≤ e+f+g)
    (h3 : k+l ≤ m+n+o)
    (h4 : p ≤ q)
    (h5 : n+o+p ≤ j+k+l+m+q)
    (h6 : n ≤ j+k+l+m)
    (h7 : h+i+j+k+l ≤ f+g+m+n+o)
    (h8 : h+i ≤ f+g)
    (h9 : f ≤ c+d+e+g+h+i+j)
    (h10 : f+n+o+p ≤ c+d+e+g+h+i+j+k+l+m+q)
    (h11 : f+n ≤ c+d+e+g+h+i+j+k+l+m)
    (h12 : b+c+d ≤ a+e+f)
    (h13 : b+c+d+h+i+j+k+l ≤ a+e+f+g+m+n+o)
    (h14 : b+c+d+h+i ≤ a+e+f+g)
    (h15 : b ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q]) := by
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
  have s4 := step s3 (pk2 n o p) q
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have hs := finish s4
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout31121 (a b c d e f g h i j k l m n o p q : ℕ)
    (h0 : e+f ≤ g+h)
    (h1 : e+f+j ≤ g+h+i+k+l+m)
    (h2 : e+f+j+p ≤ g+h+i+k+l+m+n+o+q)
    (h3 : n ≤ o+p)
    (h4 : p ≤ m+n+o+q)
    (h5 : l+m+n ≤ j+k+o+p)
    (h6 : l ≤ j+k)
    (h7 : j ≤ h+i+k+l+m)
    (h8 : j+p ≤ h+i+k+l+m+n+o+q)
    (h9 : h ≤ d+e+f+g+i+j)
    (h10 : h+l+m+n ≤ d+e+f+g+i+j+k+o+p)
    (h11 : h+l ≤ d+e+f+g+i+j+k)
    (h12 : b+c+d+e+f ≤ a+g+h)
    (h13 : b+c+d+e+f+j ≤ a+g+h+i+k+l+m)
    (h14 : b+c+d+e+f+j+p ≤ a+g+h+i+k+l+m+n+o+q)
    (h15 : b+c ≤ a)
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
lemma layout5111 (a b c d e f g h i j k l m n o p q : ℕ)
    (h0 : g+h+i+j ≤ k+l)
    (h1 : g+h+i+j+n ≤ k+l+m+o+p)
    (h2 : p ≤ n+o+q)
    (h3 : n ≤ l+m+o+p)
    (h4 : l ≤ f+g+h+i+j+k+m+n)
    (h5 : l+p ≤ f+g+h+i+j+k+m+n+o+q)
    (h6 : b+c+d+e+f+g+h+i+j ≤ a+k+l)
    (h7 : b+c+d+e+f+g+h+i+j+n ≤ a+k+l+m+o+p)
    (h8 : b+c+d+e ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q]) := by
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
  have hs := finish s4
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout11111121 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : p ≤ q+r)
    (h1 : r ≤ o+p+q+s)
    (h2 : n+o+p ≤ l+m+q+r)
    (h3 : n ≤ l+m)
    (h4 : l ≤ j+k+m+n+o)
    (h5 : l+r ≤ j+k+m+n+o+p+q+s)
    (h6 : j ≤ h+i+k+l)
    (h7 : j+n+o+p ≤ h+i+k+l+m+q+r)
    (h8 : j+n ≤ h+i+k+l+m)
    (h9 : h ≤ f+g+i+j)
    (h10 : h+l ≤ f+g+i+j+k+m+n+o)
    (h11 : h+l+r ≤ f+g+i+j+k+m+n+o+p+q+s)
    (h12 : f ≤ d+e+g+h)
    (h13 : f+j ≤ d+e+g+h+i+k+l)
    (h14 : f+j+n+o+p ≤ d+e+g+h+i+k+l+m+q+r)
    (h15 : f+j+n ≤ d+e+g+h+i+k+l+m)
    (h16 : d ≤ b+c+e+f)
    (h17 : d+h ≤ b+c+e+f+g+i+j)
    (h18 : d+h+l ≤ b+c+e+f+g+i+j+k+m+n+o)
    (h19 : d+h+l+r ≤ b+c+e+f+g+i+j+k+m+n+o+p+q+s)
    (h20 : b ≤ a+c+d)
    (h21 : b+f ≤ a+c+d+e+g+h)
    (h22 : b+f+j ≤ a+c+d+e+g+h+i+k+l)
    (h23 : b+f+j+n+o+p ≤ a+c+d+e+g+h+i+k+l+m+q+r)
    (h24 : b+f+j+n ≤ a+c+d+e+g+h+i+k+l+m)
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
  have s7 := step s6 (pk2 n o p) q
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))))
  have s8 := step s7 (pk1 r) s
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))))))
  have hs := finish s8
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout1111221 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : l ≤ m+n+o)
    (h1 : l+r ≤ m+n+o+p+q+s)
    (h2 : p ≤ q+r)
    (h3 : r ≤ o+p+q+s)
    (h4 : n+o+p ≤ k+l+m+q+r)
    (h5 : n ≤ k+l+m)
    (h6 : j+k+l ≤ h+i+m+n+o)
    (h7 : j+k+l+r ≤ h+i+m+n+o+p+q+s)
    (h8 : j ≤ h+i)
    (h9 : h ≤ f+g+i+j+k)
    (h10 : h+n+o+p ≤ f+g+i+j+k+l+m+q+r)
    (h11 : h+n ≤ f+g+i+j+k+l+m)
    (h12 : f ≤ d+e+g+h)
    (h13 : f+j+k+l ≤ d+e+g+h+i+m+n+o)
    (h14 : f+j+k+l+r ≤ d+e+g+h+i+m+n+o+p+q+s)
    (h15 : f+j ≤ d+e+g+h+i)
    (h16 : d ≤ b+c+e+f)
    (h17 : d+h ≤ b+c+e+f+g+i+j+k)
    (h18 : d+h+n+o+p ≤ b+c+e+f+g+i+j+k+l+m+q+r)
    (h19 : d+h+n ≤ b+c+e+f+g+i+j+k+l+m)
    (h20 : b ≤ a+c+d)
    (h21 : b+f ≤ a+c+d+e+g+h)
    (h22 : b+f+j+k+l ≤ a+c+d+e+g+h+i+m+n+o)
    (h23 : b+f+j+k+l+r ≤ a+c+d+e+g+h+i+m+n+o+p+q+s)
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
  have s6 := step s5 (pk2 n o p) q
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))))
  have s7 := step s6 (pk1 r) s
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))))
  have hs := finish s7
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout1112121 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : j ≤ k+l)
    (h1 : j+n+o+p ≤ k+l+m+q+r)
    (h2 : j+n ≤ k+l+m)
    (h3 : p ≤ q+r)
    (h4 : r ≤ o+p+q+s)
    (h5 : n+o+p ≤ l+m+q+r)
    (h6 : n ≤ l+m)
    (h7 : l ≤ i+j+k+m+n+o)
    (h8 : l+r ≤ i+j+k+m+n+o+p+q+s)
    (h9 : h+i+j ≤ f+g+k+l)
    (h10 : h+i+j+n+o+p ≤ f+g+k+l+m+q+r)
    (h11 : h+i+j+n ≤ f+g+k+l+m)
    (h12 : h ≤ f+g)
    (h13 : f ≤ d+e+g+h+i)
    (h14 : f+l ≤ d+e+g+h+i+j+k+m+n+o)
    (h15 : f+l+r ≤ d+e+g+h+i+j+k+m+n+o+p+q+s)
    (h16 : d ≤ b+c+e+f)
    (h17 : d+h+i+j ≤ b+c+e+f+g+k+l)
    (h18 : d+h+i+j+n+o+p ≤ b+c+e+f+g+k+l+m+q+r)
    (h19 : d+h+i+j+n ≤ b+c+e+f+g+k+l+m)
    (h20 : d+h ≤ b+c+e+f+g)
    (h21 : b ≤ a+c+d)
    (h22 : b+f ≤ a+c+d+e+g+h+i)
    (h23 : b+f+l ≤ a+c+d+e+g+h+i+j+k+m+n+o)
    (h24 : b+f+l+r ≤ a+c+d+e+g+h+i+j+k+m+n+o+p+q+s)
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
  have s6 := step s5 (pk2 n o p) q
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))))
  have s7 := step s6 (pk1 r) s
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))))
  have hs := finish s7
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout111321 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : k+l ≤ m+n+o)
    (h1 : k+l+r ≤ m+n+o+p+q+s)
    (h2 : p ≤ q+r)
    (h3 : r ≤ o+p+q+s)
    (h4 : n+o+p ≤ j+k+l+m+q+r)
    (h5 : n ≤ j+k+l+m)
    (h6 : h+i+j+k+l ≤ f+g+m+n+o)
    (h7 : h+i+j+k+l+r ≤ f+g+m+n+o+p+q+s)
    (h8 : h+i ≤ f+g)
    (h9 : f ≤ d+e+g+h+i+j)
    (h10 : f+n+o+p ≤ d+e+g+h+i+j+k+l+m+q+r)
    (h11 : f+n ≤ d+e+g+h+i+j+k+l+m)
    (h12 : d ≤ b+c+e+f)
    (h13 : d+h+i+j+k+l ≤ b+c+e+f+g+m+n+o)
    (h14 : d+h+i+j+k+l+r ≤ b+c+e+f+g+m+n+o+p+q+s)
    (h15 : d+h+i ≤ b+c+e+f+g)
    (h16 : b ≤ a+c+d)
    (h17 : b+f ≤ a+c+d+e+g+h+i+j)
    (h18 : b+f+n+o+p ≤ a+c+d+e+g+h+i+j+k+l+m+q+r)
    (h19 : b+f+n ≤ a+c+d+e+g+h+i+j+k+l+m)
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
  have s5 := step s4 (pk2 n o p) q
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have s6 := step s5 (pk1 r) s
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))))
  have hs := finish s6
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout1121121 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : h ≤ i+j)
    (h1 : h+l ≤ i+j+k+m+n+o)
    (h2 : h+l+r ≤ i+j+k+m+n+o+p+q+s)
    (h3 : p ≤ q+r)
    (h4 : r ≤ o+p+q+s)
    (h5 : n+o+p ≤ l+m+q+r)
    (h6 : n ≤ l+m)
    (h7 : l ≤ j+k+m+n+o)
    (h8 : l+r ≤ j+k+m+n+o+p+q+s)
    (h9 : j ≤ g+h+i+k+l)
    (h10 : j+n+o+p ≤ g+h+i+k+l+m+q+r)
    (h11 : j+n ≤ g+h+i+k+l+m)
    (h12 : f+g+h ≤ d+e+i+j)
    (h13 : f+g+h+l ≤ d+e+i+j+k+m+n+o)
    (h14 : f+g+h+l+r ≤ d+e+i+j+k+m+n+o+p+q+s)
    (h15 : f ≤ d+e)
    (h16 : d ≤ b+c+e+f+g)
    (h17 : d+j ≤ b+c+e+f+g+h+i+k+l)
    (h18 : d+j+n+o+p ≤ b+c+e+f+g+h+i+k+l+m+q+r)
    (h19 : d+j+n ≤ b+c+e+f+g+h+i+k+l+m)
    (h20 : b ≤ a+c+d)
    (h21 : b+f+g+h ≤ a+c+d+e+i+j)
    (h22 : b+f+g+h+l ≤ a+c+d+e+i+j+k+m+n+o)
    (h23 : b+f+g+h+l+r ≤ a+c+d+e+i+j+k+m+n+o+p+q+s)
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
  have s6 := step s5 (pk2 n o p) q
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))))
  have s7 := step s6 (pk1 r) s
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))))
  have hs := finish s7
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout112221 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : h ≤ i+j+k)
    (h1 : h+n+o+p ≤ i+j+k+l+m+q+r)
    (h2 : h+n ≤ i+j+k+l+m)
    (h3 : l ≤ m+n+o)
    (h4 : l+r ≤ m+n+o+p+q+s)
    (h5 : p ≤ q+r)
    (h6 : r ≤ o+p+q+s)
    (h7 : n+o+p ≤ k+l+m+q+r)
    (h8 : n ≤ k+l+m)
    (h9 : j+k+l ≤ g+h+i+m+n+o)
    (h10 : j+k+l+r ≤ g+h+i+m+n+o+p+q+s)
    (h11 : j ≤ g+h+i)
    (h12 : f+g+h ≤ d+e+i+j+k)
    (h13 : f+g+h+n+o+p ≤ d+e+i+j+k+l+m+q+r)
    (h14 : f+g+h+n ≤ d+e+i+j+k+l+m)
    (h15 : f ≤ d+e)
    (h16 : d ≤ b+c+e+f+g)
    (h17 : d+j+k+l ≤ b+c+e+f+g+h+i+m+n+o)
    (h18 : d+j+k+l+r ≤ b+c+e+f+g+h+i+m+n+o+p+q+s)
    (h19 : d+j ≤ b+c+e+f+g+h+i)
    (h20 : b ≤ a+c+d)
    (h21 : b+f+g+h ≤ a+c+d+e+i+j+k)
    (h22 : b+f+g+h+n+o+p ≤ a+c+d+e+i+j+k+l+m+q+r)
    (h23 : b+f+g+h+n ≤ a+c+d+e+i+j+k+l+m)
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
  have s5 := step s4 (pk2 n o p) q
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have s6 := step s5 (pk1 r) s
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))))
  have hs := finish s6
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout113121 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : i+j ≤ k+l)
    (h1 : i+j+n+o+p ≤ k+l+m+q+r)
    (h2 : i+j+n ≤ k+l+m)
    (h3 : p ≤ q+r)
    (h4 : r ≤ o+p+q+s)
    (h5 : n+o+p ≤ l+m+q+r)
    (h6 : n ≤ l+m)
    (h7 : l ≤ h+i+j+k+m+n+o)
    (h8 : l+r ≤ h+i+j+k+m+n+o+p+q+s)
    (h9 : f+g+h+i+j ≤ d+e+k+l)
    (h10 : f+g+h+i+j+n+o+p ≤ d+e+k+l+m+q+r)
    (h11 : f+g+h+i+j+n ≤ d+e+k+l+m)
    (h12 : f+g ≤ d+e)
    (h13 : d ≤ b+c+e+f+g+h)
    (h14 : d+l ≤ b+c+e+f+g+h+i+j+k+m+n+o)
    (h15 : d+l+r ≤ b+c+e+f+g+h+i+j+k+m+n+o+p+q+s)
    (h16 : b ≤ a+c+d)
    (h17 : b+f+g+h+i+j ≤ a+c+d+e+k+l)
    (h18 : b+f+g+h+i+j+n+o+p ≤ a+c+d+e+k+l+m+q+r)
    (h19 : b+f+g+h+i+j+n ≤ a+c+d+e+k+l+m)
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
  have s5 := step s4 (pk2 n o p) q
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have s6 := step s5 (pk1 r) s
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))))
  have hs := finish s6
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout11421 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : j+k+l ≤ m+n+o)
    (h1 : j+k+l+r ≤ m+n+o+p+q+s)
    (h2 : p ≤ q+r)
    (h3 : r ≤ o+p+q+s)
    (h4 : n+o+p ≤ i+j+k+l+m+q+r)
    (h5 : n ≤ i+j+k+l+m)
    (h6 : f+g+h+i+j+k+l ≤ d+e+m+n+o)
    (h7 : f+g+h+i+j+k+l+r ≤ d+e+m+n+o+p+q+s)
    (h8 : f+g+h ≤ d+e)
    (h9 : d ≤ b+c+e+f+g+h+i)
    (h10 : d+n+o+p ≤ b+c+e+f+g+h+i+j+k+l+m+q+r)
    (h11 : d+n ≤ b+c+e+f+g+h+i+j+k+l+m)
    (h12 : b ≤ a+c+d)
    (h13 : b+f+g+h+i+j+k+l ≤ a+c+d+e+m+n+o)
    (h14 : b+f+g+h+i+j+k+l+r ≤ a+c+d+e+m+n+o+p+q+s)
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
  have s4 := step s3 (pk2 n o p) q
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have s5 := step s4 (pk1 r) s
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have hs := finish s5
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout1211121 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : f ≤ g+h)
    (h1 : f+j ≤ g+h+i+k+l)
    (h2 : f+j+n+o+p ≤ g+h+i+k+l+m+q+r)
    (h3 : f+j+n ≤ g+h+i+k+l+m)
    (h4 : p ≤ q+r)
    (h5 : r ≤ o+p+q+s)
    (h6 : n+o+p ≤ l+m+q+r)
    (h7 : n ≤ l+m)
    (h8 : l ≤ j+k+m+n+o)
    (h9 : l+r ≤ j+k+m+n+o+p+q+s)
    (h10 : j ≤ h+i+k+l)
    (h11 : j+n+o+p ≤ h+i+k+l+m+q+r)
    (h12 : j+n ≤ h+i+k+l+m)
    (h13 : h ≤ e+f+g+i+j)
    (h14 : h+l ≤ e+f+g+i+j+k+m+n+o)
    (h15 : h+l+r ≤ e+f+g+i+j+k+m+n+o+p+q+s)
    (h16 : d+e+f ≤ b+c+g+h)
    (h17 : d+e+f+j ≤ b+c+g+h+i+k+l)
    (h18 : d+e+f+j+n+o+p ≤ b+c+g+h+i+k+l+m+q+r)
    (h19 : d+e+f+j+n ≤ b+c+g+h+i+k+l+m)
    (h20 : d ≤ b+c)
    (h21 : b ≤ a+c+d+e)
    (h22 : b+h ≤ a+c+d+e+f+g+i+j)
    (h23 : b+h+l ≤ a+c+d+e+f+g+i+j+k+m+n+o)
    (h24 : b+h+l+r ≤ a+c+d+e+f+g+i+j+k+m+n+o+p+q+s)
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
  have s6 := step s5 (pk2 n o p) q
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))))
  have s7 := step s6 (pk1 r) s
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))))
  have hs := finish s7
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout121221 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : f ≤ g+h)
    (h1 : f+j+k+l ≤ g+h+i+m+n+o)
    (h2 : f+j+k+l+r ≤ g+h+i+m+n+o+p+q+s)
    (h3 : f+j ≤ g+h+i)
    (h4 : l ≤ m+n+o)
    (h5 : l+r ≤ m+n+o+p+q+s)
    (h6 : p ≤ q+r)
    (h7 : r ≤ o+p+q+s)
    (h8 : n+o+p ≤ k+l+m+q+r)
    (h9 : n ≤ k+l+m)
    (h10 : j+k+l ≤ h+i+m+n+o)
    (h11 : j+k+l+r ≤ h+i+m+n+o+p+q+s)
    (h12 : j ≤ h+i)
    (h13 : h ≤ e+f+g+i+j+k)
    (h14 : h+n+o+p ≤ e+f+g+i+j+k+l+m+q+r)
    (h15 : h+n ≤ e+f+g+i+j+k+l+m)
    (h16 : d+e+f ≤ b+c+g+h)
    (h17 : d+e+f+j+k+l ≤ b+c+g+h+i+m+n+o)
    (h18 : d+e+f+j+k+l+r ≤ b+c+g+h+i+m+n+o+p+q+s)
    (h19 : d+e+f+j ≤ b+c+g+h+i)
    (h20 : d ≤ b+c)
    (h21 : b ≤ a+c+d+e)
    (h22 : b+h ≤ a+c+d+e+f+g+i+j+k)
    (h23 : b+h+n+o+p ≤ a+c+d+e+f+g+i+j+k+l+m+q+r)
    (h24 : b+h+n ≤ a+c+d+e+f+g+i+j+k+l+m)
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
  have s5 := step s4 (pk2 n o p) q
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have s6 := step s5 (pk1 r) s
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))))
  have hs := finish s6
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout122121 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : f ≤ g+h+i)
    (h1 : f+l ≤ g+h+i+j+k+m+n+o)
    (h2 : f+l+r ≤ g+h+i+j+k+m+n+o+p+q+s)
    (h3 : j ≤ k+l)
    (h4 : j+n+o+p ≤ k+l+m+q+r)
    (h5 : j+n ≤ k+l+m)
    (h6 : p ≤ q+r)
    (h7 : r ≤ o+p+q+s)
    (h8 : n+o+p ≤ l+m+q+r)
    (h9 : n ≤ l+m)
    (h10 : l ≤ i+j+k+m+n+o)
    (h11 : l+r ≤ i+j+k+m+n+o+p+q+s)
    (h12 : h+i+j ≤ e+f+g+k+l)
    (h13 : h+i+j+n+o+p ≤ e+f+g+k+l+m+q+r)
    (h14 : h+i+j+n ≤ e+f+g+k+l+m)
    (h15 : h ≤ e+f+g)
    (h16 : d+e+f ≤ b+c+g+h+i)
    (h17 : d+e+f+l ≤ b+c+g+h+i+j+k+m+n+o)
    (h18 : d+e+f+l+r ≤ b+c+g+h+i+j+k+m+n+o+p+q+s)
    (h19 : d ≤ b+c)
    (h20 : b ≤ a+c+d+e)
    (h21 : b+h+i+j ≤ a+c+d+e+f+g+k+l)
    (h22 : b+h+i+j+n+o+p ≤ a+c+d+e+f+g+k+l+m+q+r)
    (h23 : b+h+i+j+n ≤ a+c+d+e+f+g+k+l+m)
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
  have s5 := step s4 (pk2 n o p) q
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have s6 := step s5 (pk1 r) s
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))))
  have hs := finish s6
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout12321 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : f ≤ g+h+i+j)
    (h1 : f+n+o+p ≤ g+h+i+j+k+l+m+q+r)
    (h2 : f+n ≤ g+h+i+j+k+l+m)
    (h3 : k+l ≤ m+n+o)
    (h4 : k+l+r ≤ m+n+o+p+q+s)
    (h5 : p ≤ q+r)
    (h6 : r ≤ o+p+q+s)
    (h7 : n+o+p ≤ j+k+l+m+q+r)
    (h8 : n ≤ j+k+l+m)
    (h9 : h+i+j+k+l ≤ e+f+g+m+n+o)
    (h10 : h+i+j+k+l+r ≤ e+f+g+m+n+o+p+q+s)
    (h11 : h+i ≤ e+f+g)
    (h12 : d+e+f ≤ b+c+g+h+i+j)
    (h13 : d+e+f+n+o+p ≤ b+c+g+h+i+j+k+l+m+q+r)
    (h14 : d+e+f+n ≤ b+c+g+h+i+j+k+l+m)
    (h15 : d ≤ b+c)
    (h16 : b ≤ a+c+d+e)
    (h17 : b+h+i+j+k+l ≤ a+c+d+e+f+g+m+n+o)
    (h18 : b+h+i+j+k+l+r ≤ a+c+d+e+f+g+m+n+o+p+q+s)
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
  have s4 := step s3 (pk2 n o p) q
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have s5 := step s4 (pk1 r) s
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have hs := finish s5
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout131121 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : g+h ≤ i+j)
    (h1 : g+h+l ≤ i+j+k+m+n+o)
    (h2 : g+h+l+r ≤ i+j+k+m+n+o+p+q+s)
    (h3 : p ≤ q+r)
    (h4 : r ≤ o+p+q+s)
    (h5 : n+o+p ≤ l+m+q+r)
    (h6 : n ≤ l+m)
    (h7 : l ≤ j+k+m+n+o)
    (h8 : l+r ≤ j+k+m+n+o+p+q+s)
    (h9 : j ≤ f+g+h+i+k+l)
    (h10 : j+n+o+p ≤ f+g+h+i+k+l+m+q+r)
    (h11 : j+n ≤ f+g+h+i+k+l+m)
    (h12 : d+e+f+g+h ≤ b+c+i+j)
    (h13 : d+e+f+g+h+l ≤ b+c+i+j+k+m+n+o)
    (h14 : d+e+f+g+h+l+r ≤ b+c+i+j+k+m+n+o+p+q+s)
    (h15 : d+e ≤ b+c)
    (h16 : b ≤ a+c+d+e+f)
    (h17 : b+j ≤ a+c+d+e+f+g+h+i+k+l)
    (h18 : b+j+n+o+p ≤ a+c+d+e+f+g+h+i+k+l+m+q+r)
    (h19 : b+j+n ≤ a+c+d+e+f+g+h+i+k+l+m)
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
  have s5 := step s4 (pk2 n o p) q
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have s6 := step s5 (pk1 r) s
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))))
  have hs := finish s6
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout13221 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : g+h ≤ i+j+k)
    (h1 : g+h+n+o+p ≤ i+j+k+l+m+q+r)
    (h2 : g+h+n ≤ i+j+k+l+m)
    (h3 : l ≤ m+n+o)
    (h4 : l+r ≤ m+n+o+p+q+s)
    (h5 : p ≤ q+r)
    (h6 : r ≤ o+p+q+s)
    (h7 : n+o+p ≤ k+l+m+q+r)
    (h8 : n ≤ k+l+m)
    (h9 : j+k+l ≤ f+g+h+i+m+n+o)
    (h10 : j+k+l+r ≤ f+g+h+i+m+n+o+p+q+s)
    (h11 : j ≤ f+g+h+i)
    (h12 : d+e+f+g+h ≤ b+c+i+j+k)
    (h13 : d+e+f+g+h+n+o+p ≤ b+c+i+j+k+l+m+q+r)
    (h14 : d+e+f+g+h+n ≤ b+c+i+j+k+l+m)
    (h15 : d+e ≤ b+c)
    (h16 : b ≤ a+c+d+e+f)
    (h17 : b+j+k+l ≤ a+c+d+e+f+g+h+i+m+n+o)
    (h18 : b+j+k+l+r ≤ a+c+d+e+f+g+h+i+m+n+o+p+q+s)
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
  have s4 := step s3 (pk2 n o p) q
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have s5 := step s4 (pk1 r) s
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have hs := finish s5
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout14121 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : h+i+j ≤ k+l)
    (h1 : h+i+j+n+o+p ≤ k+l+m+q+r)
    (h2 : h+i+j+n ≤ k+l+m)
    (h3 : p ≤ q+r)
    (h4 : r ≤ o+p+q+s)
    (h5 : n+o+p ≤ l+m+q+r)
    (h6 : n ≤ l+m)
    (h7 : l ≤ g+h+i+j+k+m+n+o)
    (h8 : l+r ≤ g+h+i+j+k+m+n+o+p+q+s)
    (h9 : d+e+f+g+h+i+j ≤ b+c+k+l)
    (h10 : d+e+f+g+h+i+j+n+o+p ≤ b+c+k+l+m+q+r)
    (h11 : d+e+f+g+h+i+j+n ≤ b+c+k+l+m)
    (h12 : d+e+f ≤ b+c)
    (h13 : b ≤ a+c+d+e+f+g)
    (h14 : b+l ≤ a+c+d+e+f+g+h+i+j+k+m+n+o)
    (h15 : b+l+r ≤ a+c+d+e+f+g+h+i+j+k+m+n+o+p+q+s)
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
  have s4 := step s3 (pk2 n o p) q
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have s5 := step s4 (pk1 r) s
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have hs := finish s5
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout1521 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : i+j+k+l ≤ m+n+o)
    (h1 : i+j+k+l+r ≤ m+n+o+p+q+s)
    (h2 : p ≤ q+r)
    (h3 : r ≤ o+p+q+s)
    (h4 : n+o+p ≤ h+i+j+k+l+m+q+r)
    (h5 : n ≤ h+i+j+k+l+m)
    (h6 : d+e+f+g+h+i+j+k+l ≤ b+c+m+n+o)
    (h7 : d+e+f+g+h+i+j+k+l+r ≤ b+c+m+n+o+p+q+s)
    (h8 : d+e+f+g ≤ b+c)
    (h9 : b ≤ a+c+d+e+f+g+h)
    (h10 : b+n+o+p ≤ a+c+d+e+f+g+h+i+j+k+l+m+q+r)
    (h11 : b+n ≤ a+c+d+e+f+g+h+i+j+k+l+m)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk1 b) c
    (Nat.zero_le _)
    (first_low (by omega))
  have s2 := step s1 (pk5 d e f g h i j k l) m
    (first_high (high (by omega) (by omega)))
    (first_low (low (by omega) (by omega) (by omega)))
  have s3 := step s2 (pk2 n o p) q
    (first_high (high (by omega) (low (by omega) (by omega) (by omega))))
    (first_low (low (by omega) (by omega) (high (by omega) (by omega))))
  have s4 := step s3 (pk1 r) s
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have hs := finish s4
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout2111121 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : d ≤ e+f)
    (h1 : d+h ≤ e+f+g+i+j)
    (h2 : d+h+l ≤ e+f+g+i+j+k+m+n+o)
    (h3 : d+h+l+r ≤ e+f+g+i+j+k+m+n+o+p+q+s)
    (h4 : p ≤ q+r)
    (h5 : r ≤ o+p+q+s)
    (h6 : n+o+p ≤ l+m+q+r)
    (h7 : n ≤ l+m)
    (h8 : l ≤ j+k+m+n+o)
    (h9 : l+r ≤ j+k+m+n+o+p+q+s)
    (h10 : j ≤ h+i+k+l)
    (h11 : j+n+o+p ≤ h+i+k+l+m+q+r)
    (h12 : j+n ≤ h+i+k+l+m)
    (h13 : h ≤ f+g+i+j)
    (h14 : h+l ≤ f+g+i+j+k+m+n+o)
    (h15 : h+l+r ≤ f+g+i+j+k+m+n+o+p+q+s)
    (h16 : f ≤ c+d+e+g+h)
    (h17 : f+j ≤ c+d+e+g+h+i+k+l)
    (h18 : f+j+n+o+p ≤ c+d+e+g+h+i+k+l+m+q+r)
    (h19 : f+j+n ≤ c+d+e+g+h+i+k+l+m)
    (h20 : b+c+d ≤ a+e+f)
    (h21 : b+c+d+h ≤ a+e+f+g+i+j)
    (h22 : b+c+d+h+l ≤ a+e+f+g+i+j+k+m+n+o)
    (h23 : b+c+d+h+l+r ≤ a+e+f+g+i+j+k+m+n+o+p+q+s)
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
  have s6 := step s5 (pk2 n o p) q
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))))
  have s7 := step s6 (pk1 r) s
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))))
  have hs := finish s7
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout211221 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : d ≤ e+f)
    (h1 : d+h ≤ e+f+g+i+j+k)
    (h2 : d+h+n+o+p ≤ e+f+g+i+j+k+l+m+q+r)
    (h3 : d+h+n ≤ e+f+g+i+j+k+l+m)
    (h4 : l ≤ m+n+o)
    (h5 : l+r ≤ m+n+o+p+q+s)
    (h6 : p ≤ q+r)
    (h7 : r ≤ o+p+q+s)
    (h8 : n+o+p ≤ k+l+m+q+r)
    (h9 : n ≤ k+l+m)
    (h10 : j+k+l ≤ h+i+m+n+o)
    (h11 : j+k+l+r ≤ h+i+m+n+o+p+q+s)
    (h12 : j ≤ h+i)
    (h13 : h ≤ f+g+i+j+k)
    (h14 : h+n+o+p ≤ f+g+i+j+k+l+m+q+r)
    (h15 : h+n ≤ f+g+i+j+k+l+m)
    (h16 : f ≤ c+d+e+g+h)
    (h17 : f+j+k+l ≤ c+d+e+g+h+i+m+n+o)
    (h18 : f+j+k+l+r ≤ c+d+e+g+h+i+m+n+o+p+q+s)
    (h19 : f+j ≤ c+d+e+g+h+i)
    (h20 : b+c+d ≤ a+e+f)
    (h21 : b+c+d+h ≤ a+e+f+g+i+j+k)
    (h22 : b+c+d+h+n+o+p ≤ a+e+f+g+i+j+k+l+m+q+r)
    (h23 : b+c+d+h+n ≤ a+e+f+g+i+j+k+l+m)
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
  have s5 := step s4 (pk2 n o p) q
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have s6 := step s5 (pk1 r) s
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))))
  have hs := finish s6
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout212121 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : d ≤ e+f)
    (h1 : d+h+i+j ≤ e+f+g+k+l)
    (h2 : d+h+i+j+n+o+p ≤ e+f+g+k+l+m+q+r)
    (h3 : d+h+i+j+n ≤ e+f+g+k+l+m)
    (h4 : d+h ≤ e+f+g)
    (h5 : j ≤ k+l)
    (h6 : j+n+o+p ≤ k+l+m+q+r)
    (h7 : j+n ≤ k+l+m)
    (h8 : p ≤ q+r)
    (h9 : r ≤ o+p+q+s)
    (h10 : n+o+p ≤ l+m+q+r)
    (h11 : n ≤ l+m)
    (h12 : l ≤ i+j+k+m+n+o)
    (h13 : l+r ≤ i+j+k+m+n+o+p+q+s)
    (h14 : h+i+j ≤ f+g+k+l)
    (h15 : h+i+j+n+o+p ≤ f+g+k+l+m+q+r)
    (h16 : h+i+j+n ≤ f+g+k+l+m)
    (h17 : h ≤ f+g)
    (h18 : f ≤ c+d+e+g+h+i)
    (h19 : f+l ≤ c+d+e+g+h+i+j+k+m+n+o)
    (h20 : f+l+r ≤ c+d+e+g+h+i+j+k+m+n+o+p+q+s)
    (h21 : b+c+d ≤ a+e+f)
    (h22 : b+c+d+h+i+j ≤ a+e+f+g+k+l)
    (h23 : b+c+d+h+i+j+n+o+p ≤ a+e+f+g+k+l+m+q+r)
    (h24 : b+c+d+h+i+j+n ≤ a+e+f+g+k+l+m)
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
  have s5 := step s4 (pk2 n o p) q
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have s6 := step s5 (pk1 r) s
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))))
  have hs := finish s6
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout21321 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : d ≤ e+f)
    (h1 : d+h+i+j+k+l ≤ e+f+g+m+n+o)
    (h2 : d+h+i+j+k+l+r ≤ e+f+g+m+n+o+p+q+s)
    (h3 : d+h+i ≤ e+f+g)
    (h4 : k+l ≤ m+n+o)
    (h5 : k+l+r ≤ m+n+o+p+q+s)
    (h6 : p ≤ q+r)
    (h7 : r ≤ o+p+q+s)
    (h8 : n+o+p ≤ j+k+l+m+q+r)
    (h9 : n ≤ j+k+l+m)
    (h10 : h+i+j+k+l ≤ f+g+m+n+o)
    (h11 : h+i+j+k+l+r ≤ f+g+m+n+o+p+q+s)
    (h12 : h+i ≤ f+g)
    (h13 : f ≤ c+d+e+g+h+i+j)
    (h14 : f+n+o+p ≤ c+d+e+g+h+i+j+k+l+m+q+r)
    (h15 : f+n ≤ c+d+e+g+h+i+j+k+l+m)
    (h16 : b+c+d ≤ a+e+f)
    (h17 : b+c+d+h+i+j+k+l ≤ a+e+f+g+m+n+o)
    (h18 : b+c+d+h+i+j+k+l+r ≤ a+e+f+g+m+n+o+p+q+s)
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
  have s4 := step s3 (pk2 n o p) q
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have s5 := step s4 (pk1 r) s
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have hs := finish s5
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout221121 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : d ≤ e+f+g)
    (h1 : d+j ≤ e+f+g+h+i+k+l)
    (h2 : d+j+n+o+p ≤ e+f+g+h+i+k+l+m+q+r)
    (h3 : d+j+n ≤ e+f+g+h+i+k+l+m)
    (h4 : h ≤ i+j)
    (h5 : h+l ≤ i+j+k+m+n+o)
    (h6 : h+l+r ≤ i+j+k+m+n+o+p+q+s)
    (h7 : p ≤ q+r)
    (h8 : r ≤ o+p+q+s)
    (h9 : n+o+p ≤ l+m+q+r)
    (h10 : n ≤ l+m)
    (h11 : l ≤ j+k+m+n+o)
    (h12 : l+r ≤ j+k+m+n+o+p+q+s)
    (h13 : j ≤ g+h+i+k+l)
    (h14 : j+n+o+p ≤ g+h+i+k+l+m+q+r)
    (h15 : j+n ≤ g+h+i+k+l+m)
    (h16 : f+g+h ≤ c+d+e+i+j)
    (h17 : f+g+h+l ≤ c+d+e+i+j+k+m+n+o)
    (h18 : f+g+h+l+r ≤ c+d+e+i+j+k+m+n+o+p+q+s)
    (h19 : f ≤ c+d+e)
    (h20 : b+c+d ≤ a+e+f+g)
    (h21 : b+c+d+j ≤ a+e+f+g+h+i+k+l)
    (h22 : b+c+d+j+n+o+p ≤ a+e+f+g+h+i+k+l+m+q+r)
    (h23 : b+c+d+j+n ≤ a+e+f+g+h+i+k+l+m)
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
  have s5 := step s4 (pk2 n o p) q
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have s6 := step s5 (pk1 r) s
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))))
  have hs := finish s6
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout22221 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : d ≤ e+f+g)
    (h1 : d+j+k+l ≤ e+f+g+h+i+m+n+o)
    (h2 : d+j+k+l+r ≤ e+f+g+h+i+m+n+o+p+q+s)
    (h3 : d+j ≤ e+f+g+h+i)
    (h4 : h ≤ i+j+k)
    (h5 : h+n+o+p ≤ i+j+k+l+m+q+r)
    (h6 : h+n ≤ i+j+k+l+m)
    (h7 : l ≤ m+n+o)
    (h8 : l+r ≤ m+n+o+p+q+s)
    (h9 : p ≤ q+r)
    (h10 : r ≤ o+p+q+s)
    (h11 : n+o+p ≤ k+l+m+q+r)
    (h12 : n ≤ k+l+m)
    (h13 : j+k+l ≤ g+h+i+m+n+o)
    (h14 : j+k+l+r ≤ g+h+i+m+n+o+p+q+s)
    (h15 : j ≤ g+h+i)
    (h16 : f+g+h ≤ c+d+e+i+j+k)
    (h17 : f+g+h+n+o+p ≤ c+d+e+i+j+k+l+m+q+r)
    (h18 : f+g+h+n ≤ c+d+e+i+j+k+l+m)
    (h19 : f ≤ c+d+e)
    (h20 : b+c+d ≤ a+e+f+g)
    (h21 : b+c+d+j+k+l ≤ a+e+f+g+h+i+m+n+o)
    (h22 : b+c+d+j+k+l+r ≤ a+e+f+g+h+i+m+n+o+p+q+s)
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
  have s4 := step s3 (pk2 n o p) q
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have s5 := step s4 (pk1 r) s
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have hs := finish s5
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout23121 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : d ≤ e+f+g+h)
    (h1 : d+l ≤ e+f+g+h+i+j+k+m+n+o)
    (h2 : d+l+r ≤ e+f+g+h+i+j+k+m+n+o+p+q+s)
    (h3 : i+j ≤ k+l)
    (h4 : i+j+n+o+p ≤ k+l+m+q+r)
    (h5 : i+j+n ≤ k+l+m)
    (h6 : p ≤ q+r)
    (h7 : r ≤ o+p+q+s)
    (h8 : n+o+p ≤ l+m+q+r)
    (h9 : n ≤ l+m)
    (h10 : l ≤ h+i+j+k+m+n+o)
    (h11 : l+r ≤ h+i+j+k+m+n+o+p+q+s)
    (h12 : f+g+h+i+j ≤ c+d+e+k+l)
    (h13 : f+g+h+i+j+n+o+p ≤ c+d+e+k+l+m+q+r)
    (h14 : f+g+h+i+j+n ≤ c+d+e+k+l+m)
    (h15 : f+g ≤ c+d+e)
    (h16 : b+c+d ≤ a+e+f+g+h)
    (h17 : b+c+d+l ≤ a+e+f+g+h+i+j+k+m+n+o)
    (h18 : b+c+d+l+r ≤ a+e+f+g+h+i+j+k+m+n+o+p+q+s)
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
  have s4 := step s3 (pk2 n o p) q
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have s5 := step s4 (pk1 r) s
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have hs := finish s5
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout2421 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : d ≤ e+f+g+h+i)
    (h1 : d+n+o+p ≤ e+f+g+h+i+j+k+l+m+q+r)
    (h2 : d+n ≤ e+f+g+h+i+j+k+l+m)
    (h3 : j+k+l ≤ m+n+o)
    (h4 : j+k+l+r ≤ m+n+o+p+q+s)
    (h5 : p ≤ q+r)
    (h6 : r ≤ o+p+q+s)
    (h7 : n+o+p ≤ i+j+k+l+m+q+r)
    (h8 : n ≤ i+j+k+l+m)
    (h9 : f+g+h+i+j+k+l ≤ c+d+e+m+n+o)
    (h10 : f+g+h+i+j+k+l+r ≤ c+d+e+m+n+o+p+q+s)
    (h11 : f+g+h ≤ c+d+e)
    (h12 : b+c+d ≤ a+e+f+g+h+i)
    (h13 : b+c+d+n+o+p ≤ a+e+f+g+h+i+j+k+l+m+q+r)
    (h14 : b+c+d+n ≤ a+e+f+g+h+i+j+k+l+m)
    (h15 : b ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk2 b c d) e
    (first_high (by omega))
    (first_low (by omega))
  have s2 := step s1 (pk4 f g h i j k l) m
    (first_high (high (by omega) (by omega)))
    (first_low (low (by omega) (by omega) (by omega)))
  have s3 := step s2 (pk2 n o p) q
    (first_high (high (by omega) (low (by omega) (by omega) (by omega))))
    (first_low (low (by omega) (by omega) (high (by omega) (by omega))))
  have s4 := step s3 (pk1 r) s
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have hs := finish s4
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout311121 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : e+f ≤ g+h)
    (h1 : e+f+j ≤ g+h+i+k+l)
    (h2 : e+f+j+n+o+p ≤ g+h+i+k+l+m+q+r)
    (h3 : e+f+j+n ≤ g+h+i+k+l+m)
    (h4 : p ≤ q+r)
    (h5 : r ≤ o+p+q+s)
    (h6 : n+o+p ≤ l+m+q+r)
    (h7 : n ≤ l+m)
    (h8 : l ≤ j+k+m+n+o)
    (h9 : l+r ≤ j+k+m+n+o+p+q+s)
    (h10 : j ≤ h+i+k+l)
    (h11 : j+n+o+p ≤ h+i+k+l+m+q+r)
    (h12 : j+n ≤ h+i+k+l+m)
    (h13 : h ≤ d+e+f+g+i+j)
    (h14 : h+l ≤ d+e+f+g+i+j+k+m+n+o)
    (h15 : h+l+r ≤ d+e+f+g+i+j+k+m+n+o+p+q+s)
    (h16 : b+c+d+e+f ≤ a+g+h)
    (h17 : b+c+d+e+f+j ≤ a+g+h+i+k+l)
    (h18 : b+c+d+e+f+j+n+o+p ≤ a+g+h+i+k+l+m+q+r)
    (h19 : b+c+d+e+f+j+n ≤ a+g+h+i+k+l+m)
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
  have s5 := step s4 (pk2 n o p) q
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have s6 := step s5 (pk1 r) s
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))))
  have hs := finish s6
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout31221 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : e+f ≤ g+h)
    (h1 : e+f+j+k+l ≤ g+h+i+m+n+o)
    (h2 : e+f+j+k+l+r ≤ g+h+i+m+n+o+p+q+s)
    (h3 : e+f+j ≤ g+h+i)
    (h4 : l ≤ m+n+o)
    (h5 : l+r ≤ m+n+o+p+q+s)
    (h6 : p ≤ q+r)
    (h7 : r ≤ o+p+q+s)
    (h8 : n+o+p ≤ k+l+m+q+r)
    (h9 : n ≤ k+l+m)
    (h10 : j+k+l ≤ h+i+m+n+o)
    (h11 : j+k+l+r ≤ h+i+m+n+o+p+q+s)
    (h12 : j ≤ h+i)
    (h13 : h ≤ d+e+f+g+i+j+k)
    (h14 : h+n+o+p ≤ d+e+f+g+i+j+k+l+m+q+r)
    (h15 : h+n ≤ d+e+f+g+i+j+k+l+m)
    (h16 : b+c+d+e+f ≤ a+g+h)
    (h17 : b+c+d+e+f+j+k+l ≤ a+g+h+i+m+n+o)
    (h18 : b+c+d+e+f+j+k+l+r ≤ a+g+h+i+m+n+o+p+q+s)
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
  have s4 := step s3 (pk2 n o p) q
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have s5 := step s4 (pk1 r) s
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have hs := finish s5
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout32121 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : e+f ≤ g+h+i)
    (h1 : e+f+l ≤ g+h+i+j+k+m+n+o)
    (h2 : e+f+l+r ≤ g+h+i+j+k+m+n+o+p+q+s)
    (h3 : j ≤ k+l)
    (h4 : j+n+o+p ≤ k+l+m+q+r)
    (h5 : j+n ≤ k+l+m)
    (h6 : p ≤ q+r)
    (h7 : r ≤ o+p+q+s)
    (h8 : n+o+p ≤ l+m+q+r)
    (h9 : n ≤ l+m)
    (h10 : l ≤ i+j+k+m+n+o)
    (h11 : l+r ≤ i+j+k+m+n+o+p+q+s)
    (h12 : h+i+j ≤ d+e+f+g+k+l)
    (h13 : h+i+j+n+o+p ≤ d+e+f+g+k+l+m+q+r)
    (h14 : h+i+j+n ≤ d+e+f+g+k+l+m)
    (h15 : h ≤ d+e+f+g)
    (h16 : b+c+d+e+f ≤ a+g+h+i)
    (h17 : b+c+d+e+f+l ≤ a+g+h+i+j+k+m+n+o)
    (h18 : b+c+d+e+f+l+r ≤ a+g+h+i+j+k+m+n+o+p+q+s)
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
  have s4 := step s3 (pk2 n o p) q
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have s5 := step s4 (pk1 r) s
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have hs := finish s5
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout3321 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : e+f ≤ g+h+i+j)
    (h1 : e+f+n+o+p ≤ g+h+i+j+k+l+m+q+r)
    (h2 : e+f+n ≤ g+h+i+j+k+l+m)
    (h3 : k+l ≤ m+n+o)
    (h4 : k+l+r ≤ m+n+o+p+q+s)
    (h5 : p ≤ q+r)
    (h6 : r ≤ o+p+q+s)
    (h7 : n+o+p ≤ j+k+l+m+q+r)
    (h8 : n ≤ j+k+l+m)
    (h9 : h+i+j+k+l ≤ d+e+f+g+m+n+o)
    (h10 : h+i+j+k+l+r ≤ d+e+f+g+m+n+o+p+q+s)
    (h11 : h+i ≤ d+e+f+g)
    (h12 : b+c+d+e+f ≤ a+g+h+i+j)
    (h13 : b+c+d+e+f+n+o+p ≤ a+g+h+i+j+k+l+m+q+r)
    (h14 : b+c+d+e+f+n ≤ a+g+h+i+j+k+l+m)
    (h15 : b+c ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk3 b c d e f) g
    (first_high (by omega))
    (first_low (by omega))
  have s2 := step s1 (pk3 h i j k l) m
    (first_high (high (by omega) (by omega)))
    (first_low (low (by omega) (by omega) (by omega)))
  have s3 := step s2 (pk2 n o p) q
    (first_high (high (by omega) (low (by omega) (by omega) (by omega))))
    (first_low (low (by omega) (by omega) (high (by omega) (by omega))))
  have s4 := step s3 (pk1 r) s
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have hs := finish s4
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout41121 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : f+g+h ≤ i+j)
    (h1 : f+g+h+l ≤ i+j+k+m+n+o)
    (h2 : f+g+h+l+r ≤ i+j+k+m+n+o+p+q+s)
    (h3 : p ≤ q+r)
    (h4 : r ≤ o+p+q+s)
    (h5 : n+o+p ≤ l+m+q+r)
    (h6 : n ≤ l+m)
    (h7 : l ≤ j+k+m+n+o)
    (h8 : l+r ≤ j+k+m+n+o+p+q+s)
    (h9 : j ≤ e+f+g+h+i+k+l)
    (h10 : j+n+o+p ≤ e+f+g+h+i+k+l+m+q+r)
    (h11 : j+n ≤ e+f+g+h+i+k+l+m)
    (h12 : b+c+d+e+f+g+h ≤ a+i+j)
    (h13 : b+c+d+e+f+g+h+l ≤ a+i+j+k+m+n+o)
    (h14 : b+c+d+e+f+g+h+l+r ≤ a+i+j+k+m+n+o+p+q+s)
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
  have s4 := step s3 (pk2 n o p) q
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have s5 := step s4 (pk1 r) s
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega))))))
  have hs := finish s5
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout4221 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : f+g+h ≤ i+j+k)
    (h1 : f+g+h+n+o+p ≤ i+j+k+l+m+q+r)
    (h2 : f+g+h+n ≤ i+j+k+l+m)
    (h3 : l ≤ m+n+o)
    (h4 : l+r ≤ m+n+o+p+q+s)
    (h5 : p ≤ q+r)
    (h6 : r ≤ o+p+q+s)
    (h7 : n+o+p ≤ k+l+m+q+r)
    (h8 : n ≤ k+l+m)
    (h9 : j+k+l ≤ e+f+g+h+i+m+n+o)
    (h10 : j+k+l+r ≤ e+f+g+h+i+m+n+o+p+q+s)
    (h11 : j ≤ e+f+g+h+i)
    (h12 : b+c+d+e+f+g+h ≤ a+i+j+k)
    (h13 : b+c+d+e+f+g+h+n+o+p ≤ a+i+j+k+l+m+q+r)
    (h14 : b+c+d+e+f+g+h+n ≤ a+i+j+k+l+m)
    (h15 : b+c+d ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s]) := by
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
  have s4 := step s3 (pk1 r) s
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have hs := finish s4
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout5121 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : g+h+i+j ≤ k+l)
    (h1 : g+h+i+j+n+o+p ≤ k+l+m+q+r)
    (h2 : g+h+i+j+n ≤ k+l+m)
    (h3 : p ≤ q+r)
    (h4 : r ≤ o+p+q+s)
    (h5 : n+o+p ≤ l+m+q+r)
    (h6 : n ≤ l+m)
    (h7 : l ≤ f+g+h+i+j+k+m+n+o)
    (h8 : l+r ≤ f+g+h+i+j+k+m+n+o+p+q+s)
    (h9 : b+c+d+e+f+g+h+i+j ≤ a+k+l)
    (h10 : b+c+d+e+f+g+h+i+j+n+o+p ≤ a+k+l+m+q+r)
    (h11 : b+c+d+e+f+g+h+i+j+n ≤ a+k+l+m)
    (h12 : b+c+d+e ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s]) := by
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
  have s4 := step s3 (pk1 r) s
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have hs := finish s4
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout621 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : h+i+j+k+l ≤ m+n+o)
    (h1 : h+i+j+k+l+r ≤ m+n+o+p+q+s)
    (h2 : p ≤ q+r)
    (h3 : r ≤ o+p+q+s)
    (h4 : n+o+p ≤ g+h+i+j+k+l+m+q+r)
    (h5 : n ≤ g+h+i+j+k+l+m)
    (h6 : b+c+d+e+f+g+h+i+j+k+l ≤ a+m+n+o)
    (h7 : b+c+d+e+f+g+h+i+j+k+l+r ≤ a+m+n+o+p+q+s)
    (h8 : b+c+d+e+f ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk6 b c d e f g h i j k l) m
    (first_high (by omega))
    (first_low (by omega))
  have s2 := step s1 (pk2 n o p) q
    (first_high (high (by omega) (by omega)))
    (first_low (low (by omega) (by omega) (by omega)))
  have s3 := step s2 (pk1 r) s
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (by omega))))
  have hs := finish s3
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

end HalfZero.Strips.Eighteen
