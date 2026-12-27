import NewPackets

namespace HalfZero.Strips.Eighteen

set_option maxHeartbeats 6000000 in
lemma layout14 (a b c d e f g h i j k : ℕ)
    (h0 : h+i+j ≤ k)
    (h1 : d+e+f+g+h+i+j ≤ b+c+k)
    (h2 : d+e+f ≤ b+c)
    (h3 : b ≤ a+c+d+e+f+g)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk1 b) c
    (Nat.zero_le _)
    (first_low (by omega))
  have s2 := step s1 (pk4 d e f g h i j) k
    (first_high (high (by omega) (by omega)))
    (first_low (low (by omega) (by omega) (by omega)))
  have hs := finish s2
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (by omega)))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout1113 (a b c d e f g h i j k l m : ℕ)
    (h0 : k+l ≤ m)
    (h1 : h+i+j+k+l ≤ f+g+m)
    (h2 : h+i ≤ f+g)
    (h3 : f ≤ d+e+g+h+i+j)
    (h4 : d ≤ b+c+e+f)
    (h5 : d+h+i+j+k+l ≤ b+c+e+f+g+m)
    (h6 : d+h+i ≤ b+c+e+f+g)
    (h7 : b ≤ a+c+d)
    (h8 : b+f ≤ a+c+d+e+g+h+i+j)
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
  have s4 := step s3 (pk3 h i j k l) m
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have hs := finish s4
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout123 (a b c d e f g h i j k l m : ℕ)
    (h0 : f ≤ g+h+i+j)
    (h1 : k+l ≤ m)
    (h2 : h+i+j+k+l ≤ e+f+g+m)
    (h3 : h+i ≤ e+f+g)
    (h4 : d+e+f ≤ b+c+g+h+i+j)
    (h5 : d ≤ b+c)
    (h6 : b ≤ a+c+d+e)
    (h7 : b+h+i+j+k+l ≤ a+c+d+e+f+g+m)
    (h8 : b+h+i ≤ a+c+d+e+f+g)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m]) := by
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
  have hs := finish s3
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout213 (a b c d e f g h i j k l m : ℕ)
    (h0 : d ≤ e+f)
    (h1 : d+h+i+j+k+l ≤ e+f+g+m)
    (h2 : d+h+i ≤ e+f+g)
    (h3 : k+l ≤ m)
    (h4 : h+i+j+k+l ≤ f+g+m)
    (h5 : h+i ≤ f+g)
    (h6 : f ≤ c+d+e+g+h+i+j)
    (h7 : b+c+d ≤ a+e+f)
    (h8 : b+c+d+h+i+j+k+l ≤ a+e+f+g+m)
    (h9 : b+c+d+h+i ≤ a+e+f+g)
    (h10 : b ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m]) := by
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
  have hs := finish s3
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout411 (a b c d e f g h i j k l m : ℕ)
    (h0 : f+g+h ≤ i+j)
    (h1 : f+g+h+l ≤ i+j+k+m)
    (h2 : l ≤ j+k+m)
    (h3 : j ≤ e+f+g+h+i+k+l)
    (h4 : b+c+d+e+f+g+h ≤ a+i+j)
    (h5 : b+c+d+e+f+g+h+l ≤ a+i+j+k+m)
    (h6 : b+c+d ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m]) := by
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
  have hs := finish s3
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout1114 (a b c d e f g h i j k l m n o : ℕ)
    (h0 : l+m+n ≤ o)
    (h1 : h+i+j+k+l+m+n ≤ f+g+o)
    (h2 : h+i+j ≤ f+g)
    (h3 : f ≤ d+e+g+h+i+j+k)
    (h4 : d ≤ b+c+e+f)
    (h5 : d+h+i+j+k+l+m+n ≤ b+c+e+f+g+o)
    (h6 : d+h+i+j ≤ b+c+e+f+g)
    (h7 : b ≤ a+c+d)
    (h8 : b+f ≤ a+c+d+e+g+h+i+j+k)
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
  have s4 := step s3 (pk4 h i j k l m n) o
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have hs := finish s4
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout115 (a b c d e f g h i j k l m n o : ℕ)
    (h0 : k+l+m+n ≤ o)
    (h1 : f+g+h+i+j+k+l+m+n ≤ d+e+o)
    (h2 : f+g+h+i ≤ d+e)
    (h3 : d ≤ b+c+e+f+g+h+i+j)
    (h4 : b ≤ a+c+d)
    (h5 : b+f+g+h+i+j+k+l+m+n ≤ a+c+d+e+o)
    (h6 : b+f+g+h+i ≤ a+c+d+e)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o]) := by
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
  have hs := finish s3
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout1312 (a b c d e f g h i j k l m n o : ℕ)
    (h0 : g+h ≤ i+j)
    (h1 : g+h+l+m+n ≤ i+j+k+o)
    (h2 : g+h+l ≤ i+j+k)
    (h3 : n ≤ o)
    (h4 : l+m+n ≤ j+k+o)
    (h5 : l ≤ j+k)
    (h6 : j ≤ f+g+h+i+k+l+m)
    (h7 : d+e+f+g+h ≤ b+c+i+j)
    (h8 : d+e+f+g+h+l+m+n ≤ b+c+i+j+k+o)
    (h9 : d+e+f+g+h+l ≤ b+c+i+j+k)
    (h10 : d+e ≤ b+c)
    (h11 : b ≤ a+c+d+e+f)
    (h12 : b+j ≤ a+c+d+e+f+g+h+i+k+l+m)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o]) := by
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
  have hs := finish s4
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout21121 (a b c d e f g h i j k l m n o : ℕ)
    (h0 : d ≤ e+f)
    (h1 : d+h ≤ e+f+g+i+j+k)
    (h2 : d+h+n ≤ e+f+g+i+j+k+l+m+o)
    (h3 : l ≤ m+n)
    (h4 : n ≤ k+l+m+o)
    (h5 : j+k+l ≤ h+i+m+n)
    (h6 : j ≤ h+i)
    (h7 : h ≤ f+g+i+j+k)
    (h8 : h+n ≤ f+g+i+j+k+l+m+o)
    (h9 : f ≤ c+d+e+g+h)
    (h10 : f+j+k+l ≤ c+d+e+g+h+i+m+n)
    (h11 : f+j ≤ c+d+e+g+h+i)
    (h12 : b+c+d ≤ a+e+f)
    (h13 : b+c+d+h ≤ a+e+f+g+i+j+k)
    (h14 : b+c+d+h+n ≤ a+e+f+g+i+j+k+l+m+o)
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
lemma layout2221 (a b c d e f g h i j k l m n o : ℕ)
    (h0 : d ≤ e+f+g)
    (h1 : d+j+k+l ≤ e+f+g+h+i+m+n)
    (h2 : d+j ≤ e+f+g+h+i)
    (h3 : h ≤ i+j+k)
    (h4 : h+n ≤ i+j+k+l+m+o)
    (h5 : l ≤ m+n)
    (h6 : n ≤ k+l+m+o)
    (h7 : j+k+l ≤ g+h+i+m+n)
    (h8 : j ≤ g+h+i)
    (h9 : f+g+h ≤ c+d+e+i+j+k)
    (h10 : f+g+h+n ≤ c+d+e+i+j+k+l+m+o)
    (h11 : f ≤ c+d+e)
    (h12 : b+c+d ≤ a+e+f+g)
    (h13 : b+c+d+j+k+l ≤ a+e+f+g+h+i+m+n)
    (h14 : b+c+d+j ≤ a+e+f+g+h+i)
    (h15 : b ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o]) := by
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
  have hs := finish s4
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout3121 (a b c d e f g h i j k l m n o : ℕ)
    (h0 : e+f ≤ g+h)
    (h1 : e+f+j+k+l ≤ g+h+i+m+n)
    (h2 : e+f+j ≤ g+h+i)
    (h3 : l ≤ m+n)
    (h4 : n ≤ k+l+m+o)
    (h5 : j+k+l ≤ h+i+m+n)
    (h6 : j ≤ h+i)
    (h7 : h ≤ d+e+f+g+i+j+k)
    (h8 : h+n ≤ d+e+f+g+i+j+k+l+m+o)
    (h9 : b+c+d+e+f ≤ a+g+h)
    (h10 : b+c+d+e+f+j+k+l ≤ a+g+h+i+m+n)
    (h11 : b+c+d+e+f+j ≤ a+g+h+i)
    (h12 : b+c ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o]) := by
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
  have hs := finish s4
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout511 (a b c d e f g h i j k l m n o : ℕ)
    (h0 : g+h+i+j ≤ k+l)
    (h1 : g+h+i+j+n ≤ k+l+m+o)
    (h2 : n ≤ l+m+o)
    (h3 : l ≤ f+g+h+i+j+k+m+n)
    (h4 : b+c+d+e+f+g+h+i+j ≤ a+k+l)
    (h5 : b+c+d+e+f+g+h+i+j+n ≤ a+k+l+m+o)
    (h6 : b+c+d+e ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o]) := by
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
  have hs := finish s3
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout1124 (a b c d e f g h i j k l m n o p q : ℕ)
    (h0 : h ≤ i+j+k+l+m)
    (h1 : n+o+p ≤ q)
    (h2 : j+k+l+m+n+o+p ≤ g+h+i+q)
    (h3 : j+k+l ≤ g+h+i)
    (h4 : f+g+h ≤ d+e+i+j+k+l+m)
    (h5 : f ≤ d+e)
    (h6 : d ≤ b+c+e+f+g)
    (h7 : d+j+k+l+m+n+o+p ≤ b+c+e+f+g+h+i+q)
    (h8 : d+j+k+l ≤ b+c+e+f+g+h+i)
    (h9 : b ≤ a+c+d)
    (h10 : b+f+g+h ≤ a+c+d+e+i+j+k+l+m)
    (h11 : b+f ≤ a+c+d+e)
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
  have s4 := step s3 (pk4 j k l m n o p) q
    (first_high (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have hs := finish s4
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout125 (a b c d e f g h i j k l m n o p q : ℕ)
    (h0 : f ≤ g+h+i+j+k+l)
    (h1 : m+n+o+p ≤ q)
    (h2 : h+i+j+k+l+m+n+o+p ≤ e+f+g+q)
    (h3 : h+i+j+k ≤ e+f+g)
    (h4 : d+e+f ≤ b+c+g+h+i+j+k+l)
    (h5 : d ≤ b+c)
    (h6 : b ≤ a+c+d+e)
    (h7 : b+h+i+j+k+l+m+n+o+p ≤ a+c+d+e+f+g+q)
    (h8 : b+h+i+j+k ≤ a+c+d+e+f+g)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk1 b) c
    (Nat.zero_le _)
    (first_low (by omega))
  have s2 := step s1 (pk2 d e f) g
    (first_high (high (by omega) (by omega)))
    (first_low (low (by omega) (by omega) (by omega)))
  have s3 := step s2 (pk5 h i j k l m n o p) q
    (first_high (high (by omega) (low (by omega) (by omega) (by omega))))
    (first_low (low (by omega) (by omega) (high (by omega) (by omega))))
  have hs := finish s3
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout21131 (a b c d e f g h i j k l m n o p q : ℕ)
    (h0 : d ≤ e+f)
    (h1 : d+h ≤ e+f+g+i+j+k+l)
    (h2 : d+h+p ≤ e+f+g+i+j+k+l+m+n+o+q)
    (h3 : m+n ≤ o+p)
    (h4 : p ≤ l+m+n+o+q)
    (h5 : j+k+l+m+n ≤ h+i+o+p)
    (h6 : j+k ≤ h+i)
    (h7 : h ≤ f+g+i+j+k+l)
    (h8 : h+p ≤ f+g+i+j+k+l+m+n+o+q)
    (h9 : f ≤ c+d+e+g+h)
    (h10 : f+j+k+l+m+n ≤ c+d+e+g+h+i+o+p)
    (h11 : f+j+k ≤ c+d+e+g+h+i)
    (h12 : b+c+d ≤ a+e+f)
    (h13 : b+c+d+h ≤ a+e+f+g+i+j+k+l)
    (h14 : b+c+d+h+p ≤ a+e+f+g+i+j+k+l+m+n+o+q)
    (h15 : b ≤ a)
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
lemma layout22121 (a b c d e f g h i j k l m n o p q : ℕ)
    (h0 : d ≤ e+f+g)
    (h1 : d+j ≤ e+f+g+h+i+k+l+m)
    (h2 : d+j+p ≤ e+f+g+h+i+k+l+m+n+o+q)
    (h3 : h ≤ i+j)
    (h4 : h+l+m+n ≤ i+j+k+o+p)
    (h5 : h+l ≤ i+j+k)
    (h6 : n ≤ o+p)
    (h7 : p ≤ m+n+o+q)
    (h8 : l+m+n ≤ j+k+o+p)
    (h9 : l ≤ j+k)
    (h10 : j ≤ g+h+i+k+l+m)
    (h11 : j+p ≤ g+h+i+k+l+m+n+o+q)
    (h12 : f+g+h ≤ c+d+e+i+j)
    (h13 : f+g+h+l+m+n ≤ c+d+e+i+j+k+o+p)
    (h14 : f+g+h+l ≤ c+d+e+i+j+k)
    (h15 : f ≤ c+d+e)
    (h16 : b+c+d ≤ a+e+f+g)
    (h17 : b+c+d+j ≤ a+e+f+g+h+i+k+l+m)
    (h18 : b+c+d+j+p ≤ a+e+f+g+h+i+k+l+m+n+o+q)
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
lemma layout4112 (a b c d e f g h i j k l m n o p q : ℕ)
    (h0 : f+g+h ≤ i+j)
    (h1 : f+g+h+l ≤ i+j+k+m+n+o)
    (h2 : p ≤ q)
    (h3 : n+o+p ≤ l+m+q)
    (h4 : n ≤ l+m)
    (h5 : l ≤ j+k+m+n+o)
    (h6 : j ≤ e+f+g+h+i+k+l)
    (h7 : j+n+o+p ≤ e+f+g+h+i+k+l+m+q)
    (h8 : j+n ≤ e+f+g+h+i+k+l+m)
    (h9 : b+c+d+e+f+g+h ≤ a+i+j)
    (h10 : b+c+d+e+f+g+h+l ≤ a+i+j+k+m+n+o)
    (h11 : b+c+d ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q]) := by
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
  have hs := finish s4
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout71 (a b c d e f g h i j k l m n o p q : ℕ)
    (h0 : i+j+k+l+m+n ≤ o+p)
    (h1 : p ≤ h+i+j+k+l+m+n+o+q)
    (h2 : b+c+d+e+f+g+h+i+j+k+l+m+n ≤ a+o+p)
    (h3 : b+c+d+e+f+g ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk7 b c d e f g h i j k l m n) o
    (first_high (by omega))
    (first_low (by omega))
  have s2 := step s1 (pk1 p) q
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (by omega)))
  have hs := finish s2
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (by omega)))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout1111131 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : o+p ≤ q+r)
    (h1 : r ≤ n+o+p+q+s)
    (h2 : l+m+n+o+p ≤ j+k+q+r)
    (h3 : l+m ≤ j+k)
    (h4 : j ≤ h+i+k+l+m+n)
    (h5 : j+r ≤ h+i+k+l+m+n+o+p+q+s)
    (h6 : h ≤ f+g+i+j)
    (h7 : h+l+m+n+o+p ≤ f+g+i+j+k+q+r)
    (h8 : h+l+m ≤ f+g+i+j+k)
    (h9 : f ≤ d+e+g+h)
    (h10 : f+j ≤ d+e+g+h+i+k+l+m+n)
    (h11 : f+j+r ≤ d+e+g+h+i+k+l+m+n+o+p+q+s)
    (h12 : d ≤ b+c+e+f)
    (h13 : d+h ≤ b+c+e+f+g+i+j)
    (h14 : d+h+l+m+n+o+p ≤ b+c+e+f+g+i+j+k+q+r)
    (h15 : d+h+l+m ≤ b+c+e+f+g+i+j+k)
    (h16 : b ≤ a+c+d)
    (h17 : b+f ≤ a+c+d+e+g+h)
    (h18 : b+f+j ≤ a+c+d+e+g+h+i+k+l+m+n)
    (h19 : b+f+j+r ≤ a+c+d+e+g+h+i+k+l+m+n+o+p+q+s)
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
  have s6 := step s5 (pk3 l m n o p) q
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
lemma layout111141 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : n+o+p ≤ q+r)
    (h1 : r ≤ m+n+o+p+q+s)
    (h2 : j+k+l+m+n+o+p ≤ h+i+q+r)
    (h3 : j+k+l ≤ h+i)
    (h4 : h ≤ f+g+i+j+k+l+m)
    (h5 : h+r ≤ f+g+i+j+k+l+m+n+o+p+q+s)
    (h6 : f ≤ d+e+g+h)
    (h7 : f+j+k+l+m+n+o+p ≤ d+e+g+h+i+q+r)
    (h8 : f+j+k+l ≤ d+e+g+h+i)
    (h9 : d ≤ b+c+e+f)
    (h10 : d+h ≤ b+c+e+f+g+i+j+k+l+m)
    (h11 : d+h+r ≤ b+c+e+f+g+i+j+k+l+m+n+o+p+q+s)
    (h12 : b ≤ a+c+d)
    (h13 : b+f ≤ a+c+d+e+g+h)
    (h14 : b+f+j+k+l+m+n+o+p ≤ a+c+d+e+g+h+i+q+r)
    (h15 : b+f+j+k+l ≤ a+c+d+e+g+h+i)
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
  have s5 := step s4 (pk4 j k l m n o p) q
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
lemma layout111231 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : j ≤ k+l+m+n)
    (h1 : j+r ≤ k+l+m+n+o+p+q+s)
    (h2 : o+p ≤ q+r)
    (h3 : r ≤ n+o+p+q+s)
    (h4 : l+m+n+o+p ≤ i+j+k+q+r)
    (h5 : l+m ≤ i+j+k)
    (h6 : h+i+j ≤ f+g+k+l+m+n)
    (h7 : h+i+j+r ≤ f+g+k+l+m+n+o+p+q+s)
    (h8 : h ≤ f+g)
    (h9 : f ≤ d+e+g+h+i)
    (h10 : f+l+m+n+o+p ≤ d+e+g+h+i+j+k+q+r)
    (h11 : f+l+m ≤ d+e+g+h+i+j+k)
    (h12 : d ≤ b+c+e+f)
    (h13 : d+h+i+j ≤ b+c+e+f+g+k+l+m+n)
    (h14 : d+h+i+j+r ≤ b+c+e+f+g+k+l+m+n+o+p+q+s)
    (h15 : d+h ≤ b+c+e+f+g)
    (h16 : b ≤ a+c+d)
    (h17 : b+f ≤ a+c+d+e+g+h+i)
    (h18 : b+f+l+m+n+o+p ≤ a+c+d+e+g+h+i+j+k+q+r)
    (h19 : b+f+l+m ≤ a+c+d+e+g+h+i+j+k)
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
  have s5 := step s4 (pk3 l m n o p) q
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
lemma layout11151 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : m+n+o+p ≤ q+r)
    (h1 : r ≤ l+m+n+o+p+q+s)
    (h2 : h+i+j+k+l+m+n+o+p ≤ f+g+q+r)
    (h3 : h+i+j+k ≤ f+g)
    (h4 : f ≤ d+e+g+h+i+j+k+l)
    (h5 : f+r ≤ d+e+g+h+i+j+k+l+m+n+o+p+q+s)
    (h6 : d ≤ b+c+e+f)
    (h7 : d+h+i+j+k+l+m+n+o+p ≤ b+c+e+f+g+q+r)
    (h8 : d+h+i+j+k ≤ b+c+e+f+g)
    (h9 : b ≤ a+c+d)
    (h10 : b+f ≤ a+c+d+e+g+h+i+j+k+l)
    (h11 : b+f+r ≤ a+c+d+e+g+h+i+j+k+l+m+n+o+p+q+s)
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
  have s4 := step s3 (pk5 h i j k l m n o p) q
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
lemma layout112131 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : h ≤ i+j)
    (h1 : h+l+m+n+o+p ≤ i+j+k+q+r)
    (h2 : h+l+m ≤ i+j+k)
    (h3 : o+p ≤ q+r)
    (h4 : r ≤ n+o+p+q+s)
    (h5 : l+m+n+o+p ≤ j+k+q+r)
    (h6 : l+m ≤ j+k)
    (h7 : j ≤ g+h+i+k+l+m+n)
    (h8 : j+r ≤ g+h+i+k+l+m+n+o+p+q+s)
    (h9 : f+g+h ≤ d+e+i+j)
    (h10 : f+g+h+l+m+n+o+p ≤ d+e+i+j+k+q+r)
    (h11 : f+g+h+l+m ≤ d+e+i+j+k)
    (h12 : f ≤ d+e)
    (h13 : d ≤ b+c+e+f+g)
    (h14 : d+j ≤ b+c+e+f+g+h+i+k+l+m+n)
    (h15 : d+j+r ≤ b+c+e+f+g+h+i+k+l+m+n+o+p+q+s)
    (h16 : b ≤ a+c+d)
    (h17 : b+f+g+h ≤ a+c+d+e+i+j)
    (h18 : b+f+g+h+l+m+n+o+p ≤ a+c+d+e+i+j+k+q+r)
    (h19 : b+f+g+h+l+m ≤ a+c+d+e+i+j+k)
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
  have s4 := step s3 (pk1 j) k
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have s5 := step s4 (pk3 l m n o p) q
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
lemma layout11241 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : h ≤ i+j+k+l+m)
    (h1 : h+r ≤ i+j+k+l+m+n+o+p+q+s)
    (h2 : n+o+p ≤ q+r)
    (h3 : r ≤ m+n+o+p+q+s)
    (h4 : j+k+l+m+n+o+p ≤ g+h+i+q+r)
    (h5 : j+k+l ≤ g+h+i)
    (h6 : f+g+h ≤ d+e+i+j+k+l+m)
    (h7 : f+g+h+r ≤ d+e+i+j+k+l+m+n+o+p+q+s)
    (h8 : f ≤ d+e)
    (h9 : d ≤ b+c+e+f+g)
    (h10 : d+j+k+l+m+n+o+p ≤ b+c+e+f+g+h+i+q+r)
    (h11 : d+j+k+l ≤ b+c+e+f+g+h+i)
    (h12 : b ≤ a+c+d)
    (h13 : b+f+g+h ≤ a+c+d+e+i+j+k+l+m)
    (h14 : b+f+g+h+r ≤ a+c+d+e+i+j+k+l+m+n+o+p+q+s)
    (h15 : b+f ≤ a+c+d+e)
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
  have s4 := step s3 (pk4 j k l m n o p) q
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
lemma layout11331 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : i+j ≤ k+l+m+n)
    (h1 : i+j+r ≤ k+l+m+n+o+p+q+s)
    (h2 : o+p ≤ q+r)
    (h3 : r ≤ n+o+p+q+s)
    (h4 : l+m+n+o+p ≤ h+i+j+k+q+r)
    (h5 : l+m ≤ h+i+j+k)
    (h6 : f+g+h+i+j ≤ d+e+k+l+m+n)
    (h7 : f+g+h+i+j+r ≤ d+e+k+l+m+n+o+p+q+s)
    (h8 : f+g ≤ d+e)
    (h9 : d ≤ b+c+e+f+g+h)
    (h10 : d+l+m+n+o+p ≤ b+c+e+f+g+h+i+j+k+q+r)
    (h11 : d+l+m ≤ b+c+e+f+g+h+i+j+k)
    (h12 : b ≤ a+c+d)
    (h13 : b+f+g+h+i+j ≤ a+c+d+e+k+l+m+n)
    (h14 : b+f+g+h+i+j+r ≤ a+c+d+e+k+l+m+n+o+p+q+s)
    (h15 : b+f+g ≤ a+c+d+e)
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
  have s4 := step s3 (pk3 l m n o p) q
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
lemma layout1161 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : l+m+n+o+p ≤ q+r)
    (h1 : r ≤ k+l+m+n+o+p+q+s)
    (h2 : f+g+h+i+j+k+l+m+n+o+p ≤ d+e+q+r)
    (h3 : f+g+h+i+j ≤ d+e)
    (h4 : d ≤ b+c+e+f+g+h+i+j+k)
    (h5 : d+r ≤ b+c+e+f+g+h+i+j+k+l+m+n+o+p+q+s)
    (h6 : b ≤ a+c+d)
    (h7 : b+f+g+h+i+j+k+l+m+n+o+p ≤ a+c+d+e+q+r)
    (h8 : b+f+g+h+i+j ≤ a+c+d+e)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk1 b) c
    (Nat.zero_le _)
    (first_low (by omega))
  have s2 := step s1 (pk1 d) e
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (by omega)))
  have s3 := step s2 (pk6 f g h i j k l m n o p) q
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
lemma layout121131 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : f ≤ g+h)
    (h1 : f+j ≤ g+h+i+k+l+m+n)
    (h2 : f+j+r ≤ g+h+i+k+l+m+n+o+p+q+s)
    (h3 : o+p ≤ q+r)
    (h4 : r ≤ n+o+p+q+s)
    (h5 : l+m+n+o+p ≤ j+k+q+r)
    (h6 : l+m ≤ j+k)
    (h7 : j ≤ h+i+k+l+m+n)
    (h8 : j+r ≤ h+i+k+l+m+n+o+p+q+s)
    (h9 : h ≤ e+f+g+i+j)
    (h10 : h+l+m+n+o+p ≤ e+f+g+i+j+k+q+r)
    (h11 : h+l+m ≤ e+f+g+i+j+k)
    (h12 : d+e+f ≤ b+c+g+h)
    (h13 : d+e+f+j ≤ b+c+g+h+i+k+l+m+n)
    (h14 : d+e+f+j+r ≤ b+c+g+h+i+k+l+m+n+o+p+q+s)
    (h15 : d ≤ b+c)
    (h16 : b ≤ a+c+d+e)
    (h17 : b+h ≤ a+c+d+e+f+g+i+j)
    (h18 : b+h+l+m+n+o+p ≤ a+c+d+e+f+g+i+j+k+q+r)
    (h19 : b+h+l+m ≤ a+c+d+e+f+g+i+j+k)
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
  have s5 := step s4 (pk3 l m n o p) q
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
lemma layout12141 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : f ≤ g+h)
    (h1 : f+j+k+l+m+n+o+p ≤ g+h+i+q+r)
    (h2 : f+j+k+l ≤ g+h+i)
    (h3 : n+o+p ≤ q+r)
    (h4 : r ≤ m+n+o+p+q+s)
    (h5 : j+k+l+m+n+o+p ≤ h+i+q+r)
    (h6 : j+k+l ≤ h+i)
    (h7 : h ≤ e+f+g+i+j+k+l+m)
    (h8 : h+r ≤ e+f+g+i+j+k+l+m+n+o+p+q+s)
    (h9 : d+e+f ≤ b+c+g+h)
    (h10 : d+e+f+j+k+l+m+n+o+p ≤ b+c+g+h+i+q+r)
    (h11 : d+e+f+j+k+l ≤ b+c+g+h+i)
    (h12 : d ≤ b+c)
    (h13 : b ≤ a+c+d+e)
    (h14 : b+h ≤ a+c+d+e+f+g+i+j+k+l+m)
    (h15 : b+h+r ≤ a+c+d+e+f+g+i+j+k+l+m+n+o+p+q+s)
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
  have s4 := step s3 (pk4 j k l m n o p) q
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
lemma layout12231 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : f ≤ g+h+i)
    (h1 : f+l+m+n+o+p ≤ g+h+i+j+k+q+r)
    (h2 : f+l+m ≤ g+h+i+j+k)
    (h3 : j ≤ k+l+m+n)
    (h4 : j+r ≤ k+l+m+n+o+p+q+s)
    (h5 : o+p ≤ q+r)
    (h6 : r ≤ n+o+p+q+s)
    (h7 : l+m+n+o+p ≤ i+j+k+q+r)
    (h8 : l+m ≤ i+j+k)
    (h9 : h+i+j ≤ e+f+g+k+l+m+n)
    (h10 : h+i+j+r ≤ e+f+g+k+l+m+n+o+p+q+s)
    (h11 : h ≤ e+f+g)
    (h12 : d+e+f ≤ b+c+g+h+i)
    (h13 : d+e+f+l+m+n+o+p ≤ b+c+g+h+i+j+k+q+r)
    (h14 : d+e+f+l+m ≤ b+c+g+h+i+j+k)
    (h15 : d ≤ b+c)
    (h16 : b ≤ a+c+d+e)
    (h17 : b+h+i+j ≤ a+c+d+e+f+g+k+l+m+n)
    (h18 : b+h+i+j+r ≤ a+c+d+e+f+g+k+l+m+n+o+p+q+s)
    (h19 : b+h ≤ a+c+d+e+f+g)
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
  have s4 := step s3 (pk3 l m n o p) q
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
lemma layout1251 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : f ≤ g+h+i+j+k+l)
    (h1 : f+r ≤ g+h+i+j+k+l+m+n+o+p+q+s)
    (h2 : m+n+o+p ≤ q+r)
    (h3 : r ≤ l+m+n+o+p+q+s)
    (h4 : h+i+j+k+l+m+n+o+p ≤ e+f+g+q+r)
    (h5 : h+i+j+k ≤ e+f+g)
    (h6 : d+e+f ≤ b+c+g+h+i+j+k+l)
    (h7 : d+e+f+r ≤ b+c+g+h+i+j+k+l+m+n+o+p+q+s)
    (h8 : d ≤ b+c)
    (h9 : b ≤ a+c+d+e)
    (h10 : b+h+i+j+k+l+m+n+o+p ≤ a+c+d+e+f+g+q+r)
    (h11 : b+h+i+j+k ≤ a+c+d+e+f+g)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk1 b) c
    (Nat.zero_le _)
    (first_low (by omega))
  have s2 := step s1 (pk2 d e f) g
    (first_high (high (by omega) (by omega)))
    (first_low (low (by omega) (by omega) (by omega)))
  have s3 := step s2 (pk5 h i j k l m n o p) q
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
lemma layout13131 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : g+h ≤ i+j)
    (h1 : g+h+l+m+n+o+p ≤ i+j+k+q+r)
    (h2 : g+h+l+m ≤ i+j+k)
    (h3 : o+p ≤ q+r)
    (h4 : r ≤ n+o+p+q+s)
    (h5 : l+m+n+o+p ≤ j+k+q+r)
    (h6 : l+m ≤ j+k)
    (h7 : j ≤ f+g+h+i+k+l+m+n)
    (h8 : j+r ≤ f+g+h+i+k+l+m+n+o+p+q+s)
    (h9 : d+e+f+g+h ≤ b+c+i+j)
    (h10 : d+e+f+g+h+l+m+n+o+p ≤ b+c+i+j+k+q+r)
    (h11 : d+e+f+g+h+l+m ≤ b+c+i+j+k)
    (h12 : d+e ≤ b+c)
    (h13 : b ≤ a+c+d+e+f)
    (h14 : b+j ≤ a+c+d+e+f+g+h+i+k+l+m+n)
    (h15 : b+j+r ≤ a+c+d+e+f+g+h+i+k+l+m+n+o+p+q+s)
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
  have s4 := step s3 (pk3 l m n o p) q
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
lemma layout1341 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : g+h ≤ i+j+k+l+m)
    (h1 : g+h+r ≤ i+j+k+l+m+n+o+p+q+s)
    (h2 : n+o+p ≤ q+r)
    (h3 : r ≤ m+n+o+p+q+s)
    (h4 : j+k+l+m+n+o+p ≤ f+g+h+i+q+r)
    (h5 : j+k+l ≤ f+g+h+i)
    (h6 : d+e+f+g+h ≤ b+c+i+j+k+l+m)
    (h7 : d+e+f+g+h+r ≤ b+c+i+j+k+l+m+n+o+p+q+s)
    (h8 : d+e ≤ b+c)
    (h9 : b ≤ a+c+d+e+f)
    (h10 : b+j+k+l+m+n+o+p ≤ a+c+d+e+f+g+h+i+q+r)
    (h11 : b+j+k+l ≤ a+c+d+e+f+g+h+i)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk1 b) c
    (Nat.zero_le _)
    (first_low (by omega))
  have s2 := step s1 (pk3 d e f g h) i
    (first_high (high (by omega) (by omega)))
    (first_low (low (by omega) (by omega) (by omega)))
  have s3 := step s2 (pk4 j k l m n o p) q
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
lemma layout1431 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : h+i+j ≤ k+l+m+n)
    (h1 : h+i+j+r ≤ k+l+m+n+o+p+q+s)
    (h2 : o+p ≤ q+r)
    (h3 : r ≤ n+o+p+q+s)
    (h4 : l+m+n+o+p ≤ g+h+i+j+k+q+r)
    (h5 : l+m ≤ g+h+i+j+k)
    (h6 : d+e+f+g+h+i+j ≤ b+c+k+l+m+n)
    (h7 : d+e+f+g+h+i+j+r ≤ b+c+k+l+m+n+o+p+q+s)
    (h8 : d+e+f ≤ b+c)
    (h9 : b ≤ a+c+d+e+f+g)
    (h10 : b+l+m+n+o+p ≤ a+c+d+e+f+g+h+i+j+k+q+r)
    (h11 : b+l+m ≤ a+c+d+e+f+g+h+i+j+k)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk1 b) c
    (Nat.zero_le _)
    (first_low (by omega))
  have s2 := step s1 (pk4 d e f g h i j) k
    (first_high (high (by omega) (by omega)))
    (first_low (low (by omega) (by omega) (by omega)))
  have s3 := step s2 (pk3 l m n o p) q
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
lemma layout171 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : k+l+m+n+o+p ≤ q+r)
    (h1 : r ≤ j+k+l+m+n+o+p+q+s)
    (h2 : d+e+f+g+h+i+j+k+l+m+n+o+p ≤ b+c+q+r)
    (h3 : d+e+f+g+h+i ≤ b+c)
    (h4 : b ≤ a+c+d+e+f+g+h+i+j)
    (h5 : b+r ≤ a+c+d+e+f+g+h+i+j+k+l+m+n+o+p+q+s)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk1 b) c
    (Nat.zero_le _)
    (first_low (by omega))
  have s2 := step s1 (pk7 d e f g h i j k l m n o p) q
    (first_high (high (by omega) (by omega)))
    (first_low (low (by omega) (by omega) (by omega)))
  have s3 := step s2 (pk1 r) s
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (by omega))))
  have hs := finish s3
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout211131 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : d ≤ e+f)
    (h1 : d+h ≤ e+f+g+i+j)
    (h2 : d+h+l+m+n+o+p ≤ e+f+g+i+j+k+q+r)
    (h3 : d+h+l+m ≤ e+f+g+i+j+k)
    (h4 : o+p ≤ q+r)
    (h5 : r ≤ n+o+p+q+s)
    (h6 : l+m+n+o+p ≤ j+k+q+r)
    (h7 : l+m ≤ j+k)
    (h8 : j ≤ h+i+k+l+m+n)
    (h9 : j+r ≤ h+i+k+l+m+n+o+p+q+s)
    (h10 : h ≤ f+g+i+j)
    (h11 : h+l+m+n+o+p ≤ f+g+i+j+k+q+r)
    (h12 : h+l+m ≤ f+g+i+j+k)
    (h13 : f ≤ c+d+e+g+h)
    (h14 : f+j ≤ c+d+e+g+h+i+k+l+m+n)
    (h15 : f+j+r ≤ c+d+e+g+h+i+k+l+m+n+o+p+q+s)
    (h16 : b+c+d ≤ a+e+f)
    (h17 : b+c+d+h ≤ a+e+f+g+i+j)
    (h18 : b+c+d+h+l+m+n+o+p ≤ a+e+f+g+i+j+k+q+r)
    (h19 : b+c+d+h+l+m ≤ a+e+f+g+i+j+k)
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
  have s4 := step s3 (pk1 j) k
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have s5 := step s4 (pk3 l m n o p) q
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
lemma layout21141 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : d ≤ e+f)
    (h1 : d+h ≤ e+f+g+i+j+k+l+m)
    (h2 : d+h+r ≤ e+f+g+i+j+k+l+m+n+o+p+q+s)
    (h3 : n+o+p ≤ q+r)
    (h4 : r ≤ m+n+o+p+q+s)
    (h5 : j+k+l+m+n+o+p ≤ h+i+q+r)
    (h6 : j+k+l ≤ h+i)
    (h7 : h ≤ f+g+i+j+k+l+m)
    (h8 : h+r ≤ f+g+i+j+k+l+m+n+o+p+q+s)
    (h9 : f ≤ c+d+e+g+h)
    (h10 : f+j+k+l+m+n+o+p ≤ c+d+e+g+h+i+q+r)
    (h11 : f+j+k+l ≤ c+d+e+g+h+i)
    (h12 : b+c+d ≤ a+e+f)
    (h13 : b+c+d+h ≤ a+e+f+g+i+j+k+l+m)
    (h14 : b+c+d+h+r ≤ a+e+f+g+i+j+k+l+m+n+o+p+q+s)
    (h15 : b ≤ a)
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
  have s4 := step s3 (pk4 j k l m n o p) q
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
lemma layout21231 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : d ≤ e+f)
    (h1 : d+h+i+j ≤ e+f+g+k+l+m+n)
    (h2 : d+h+i+j+r ≤ e+f+g+k+l+m+n+o+p+q+s)
    (h3 : d+h ≤ e+f+g)
    (h4 : j ≤ k+l+m+n)
    (h5 : j+r ≤ k+l+m+n+o+p+q+s)
    (h6 : o+p ≤ q+r)
    (h7 : r ≤ n+o+p+q+s)
    (h8 : l+m+n+o+p ≤ i+j+k+q+r)
    (h9 : l+m ≤ i+j+k)
    (h10 : h+i+j ≤ f+g+k+l+m+n)
    (h11 : h+i+j+r ≤ f+g+k+l+m+n+o+p+q+s)
    (h12 : h ≤ f+g)
    (h13 : f ≤ c+d+e+g+h+i)
    (h14 : f+l+m+n+o+p ≤ c+d+e+g+h+i+j+k+q+r)
    (h15 : f+l+m ≤ c+d+e+g+h+i+j+k)
    (h16 : b+c+d ≤ a+e+f)
    (h17 : b+c+d+h+i+j ≤ a+e+f+g+k+l+m+n)
    (h18 : b+c+d+h+i+j+r ≤ a+e+f+g+k+l+m+n+o+p+q+s)
    (h19 : b+c+d+h ≤ a+e+f+g)
    (h20 : b ≤ a)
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
  have s4 := step s3 (pk3 l m n o p) q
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
lemma layout2151 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : d ≤ e+f)
    (h1 : d+h+i+j+k+l+m+n+o+p ≤ e+f+g+q+r)
    (h2 : d+h+i+j+k ≤ e+f+g)
    (h3 : m+n+o+p ≤ q+r)
    (h4 : r ≤ l+m+n+o+p+q+s)
    (h5 : h+i+j+k+l+m+n+o+p ≤ f+g+q+r)
    (h6 : h+i+j+k ≤ f+g)
    (h7 : f ≤ c+d+e+g+h+i+j+k+l)
    (h8 : f+r ≤ c+d+e+g+h+i+j+k+l+m+n+o+p+q+s)
    (h9 : b+c+d ≤ a+e+f)
    (h10 : b+c+d+h+i+j+k+l+m+n+o+p ≤ a+e+f+g+q+r)
    (h11 : b+c+d+h+i+j+k ≤ a+e+f+g)
    (h12 : b ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s]) := by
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
  have s4 := step s3 (pk1 r) s
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega)))))
  have hs := finish s4
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (high (by omega) (by omega)))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout22131 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : d ≤ e+f+g)
    (h1 : d+j ≤ e+f+g+h+i+k+l+m+n)
    (h2 : d+j+r ≤ e+f+g+h+i+k+l+m+n+o+p+q+s)
    (h3 : h ≤ i+j)
    (h4 : h+l+m+n+o+p ≤ i+j+k+q+r)
    (h5 : h+l+m ≤ i+j+k)
    (h6 : o+p ≤ q+r)
    (h7 : r ≤ n+o+p+q+s)
    (h8 : l+m+n+o+p ≤ j+k+q+r)
    (h9 : l+m ≤ j+k)
    (h10 : j ≤ g+h+i+k+l+m+n)
    (h11 : j+r ≤ g+h+i+k+l+m+n+o+p+q+s)
    (h12 : f+g+h ≤ c+d+e+i+j)
    (h13 : f+g+h+l+m+n+o+p ≤ c+d+e+i+j+k+q+r)
    (h14 : f+g+h+l+m ≤ c+d+e+i+j+k)
    (h15 : f ≤ c+d+e)
    (h16 : b+c+d ≤ a+e+f+g)
    (h17 : b+c+d+j ≤ a+e+f+g+h+i+k+l+m+n)
    (h18 : b+c+d+j+r ≤ a+e+f+g+h+i+k+l+m+n+o+p+q+s)
    (h19 : b ≤ a)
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
  have s4 := step s3 (pk3 l m n o p) q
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
lemma layout2241 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : d ≤ e+f+g)
    (h1 : d+j+k+l+m+n+o+p ≤ e+f+g+h+i+q+r)
    (h2 : d+j+k+l ≤ e+f+g+h+i)
    (h3 : h ≤ i+j+k+l+m)
    (h4 : h+r ≤ i+j+k+l+m+n+o+p+q+s)
    (h5 : n+o+p ≤ q+r)
    (h6 : r ≤ m+n+o+p+q+s)
    (h7 : j+k+l+m+n+o+p ≤ g+h+i+q+r)
    (h8 : j+k+l ≤ g+h+i)
    (h9 : f+g+h ≤ c+d+e+i+j+k+l+m)
    (h10 : f+g+h+r ≤ c+d+e+i+j+k+l+m+n+o+p+q+s)
    (h11 : f ≤ c+d+e)
    (h12 : b+c+d ≤ a+e+f+g)
    (h13 : b+c+d+j+k+l+m+n+o+p ≤ a+e+f+g+h+i+q+r)
    (h14 : b+c+d+j+k+l ≤ a+e+f+g+h+i)
    (h15 : b ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk2 b c d) e
    (first_high (by omega))
    (first_low (by omega))
  have s2 := step s1 (pk2 f g h) i
    (first_high (high (by omega) (by omega)))
    (first_low (low (by omega) (by omega) (by omega)))
  have s3 := step s2 (pk4 j k l m n o p) q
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
lemma layout2331 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : d ≤ e+f+g+h)
    (h1 : d+l+m+n+o+p ≤ e+f+g+h+i+j+k+q+r)
    (h2 : d+l+m ≤ e+f+g+h+i+j+k)
    (h3 : i+j ≤ k+l+m+n)
    (h4 : i+j+r ≤ k+l+m+n+o+p+q+s)
    (h5 : o+p ≤ q+r)
    (h6 : r ≤ n+o+p+q+s)
    (h7 : l+m+n+o+p ≤ h+i+j+k+q+r)
    (h8 : l+m ≤ h+i+j+k)
    (h9 : f+g+h+i+j ≤ c+d+e+k+l+m+n)
    (h10 : f+g+h+i+j+r ≤ c+d+e+k+l+m+n+o+p+q+s)
    (h11 : f+g ≤ c+d+e)
    (h12 : b+c+d ≤ a+e+f+g+h)
    (h13 : b+c+d+l+m+n+o+p ≤ a+e+f+g+h+i+j+k+q+r)
    (h14 : b+c+d+l+m ≤ a+e+f+g+h+i+j+k)
    (h15 : b ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk2 b c d) e
    (first_high (by omega))
    (first_low (by omega))
  have s2 := step s1 (pk3 f g h i j) k
    (first_high (high (by omega) (by omega)))
    (first_low (low (by omega) (by omega) (by omega)))
  have s3 := step s2 (pk3 l m n o p) q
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
lemma layout261 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : d ≤ e+f+g+h+i+j+k)
    (h1 : d+r ≤ e+f+g+h+i+j+k+l+m+n+o+p+q+s)
    (h2 : l+m+n+o+p ≤ q+r)
    (h3 : r ≤ k+l+m+n+o+p+q+s)
    (h4 : f+g+h+i+j+k+l+m+n+o+p ≤ c+d+e+q+r)
    (h5 : f+g+h+i+j ≤ c+d+e)
    (h6 : b+c+d ≤ a+e+f+g+h+i+j+k)
    (h7 : b+c+d+r ≤ a+e+f+g+h+i+j+k+l+m+n+o+p+q+s)
    (h8 : b ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk2 b c d) e
    (first_high (by omega))
    (first_low (by omega))
  have s2 := step s1 (pk6 f g h i j k l m n o p) q
    (first_high (high (by omega) (by omega)))
    (first_low (low (by omega) (by omega) (by omega)))
  have s3 := step s2 (pk1 r) s
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (by omega))))
  have hs := finish s3
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout31131 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : e+f ≤ g+h)
    (h1 : e+f+j ≤ g+h+i+k+l+m+n)
    (h2 : e+f+j+r ≤ g+h+i+k+l+m+n+o+p+q+s)
    (h3 : o+p ≤ q+r)
    (h4 : r ≤ n+o+p+q+s)
    (h5 : l+m+n+o+p ≤ j+k+q+r)
    (h6 : l+m ≤ j+k)
    (h7 : j ≤ h+i+k+l+m+n)
    (h8 : j+r ≤ h+i+k+l+m+n+o+p+q+s)
    (h9 : h ≤ d+e+f+g+i+j)
    (h10 : h+l+m+n+o+p ≤ d+e+f+g+i+j+k+q+r)
    (h11 : h+l+m ≤ d+e+f+g+i+j+k)
    (h12 : b+c+d+e+f ≤ a+g+h)
    (h13 : b+c+d+e+f+j ≤ a+g+h+i+k+l+m+n)
    (h14 : b+c+d+e+f+j+r ≤ a+g+h+i+k+l+m+n+o+p+q+s)
    (h15 : b+c ≤ a)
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
  have s4 := step s3 (pk3 l m n o p) q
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
lemma layout3141 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : e+f ≤ g+h)
    (h1 : e+f+j+k+l+m+n+o+p ≤ g+h+i+q+r)
    (h2 : e+f+j+k+l ≤ g+h+i)
    (h3 : n+o+p ≤ q+r)
    (h4 : r ≤ m+n+o+p+q+s)
    (h5 : j+k+l+m+n+o+p ≤ h+i+q+r)
    (h6 : j+k+l ≤ h+i)
    (h7 : h ≤ d+e+f+g+i+j+k+l+m)
    (h8 : h+r ≤ d+e+f+g+i+j+k+l+m+n+o+p+q+s)
    (h9 : b+c+d+e+f ≤ a+g+h)
    (h10 : b+c+d+e+f+j+k+l+m+n+o+p ≤ a+g+h+i+q+r)
    (h11 : b+c+d+e+f+j+k+l ≤ a+g+h+i)
    (h12 : b+c ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk3 b c d e f) g
    (first_high (by omega))
    (first_low (by omega))
  have s2 := step s1 (pk1 h) i
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (by omega)))
  have s3 := step s2 (pk4 j k l m n o p) q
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
lemma layout3231 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : e+f ≤ g+h+i)
    (h1 : e+f+l+m+n+o+p ≤ g+h+i+j+k+q+r)
    (h2 : e+f+l+m ≤ g+h+i+j+k)
    (h3 : j ≤ k+l+m+n)
    (h4 : j+r ≤ k+l+m+n+o+p+q+s)
    (h5 : o+p ≤ q+r)
    (h6 : r ≤ n+o+p+q+s)
    (h7 : l+m+n+o+p ≤ i+j+k+q+r)
    (h8 : l+m ≤ i+j+k)
    (h9 : h+i+j ≤ d+e+f+g+k+l+m+n)
    (h10 : h+i+j+r ≤ d+e+f+g+k+l+m+n+o+p+q+s)
    (h11 : h ≤ d+e+f+g)
    (h12 : b+c+d+e+f ≤ a+g+h+i)
    (h13 : b+c+d+e+f+l+m+n+o+p ≤ a+g+h+i+j+k+q+r)
    (h14 : b+c+d+e+f+l+m ≤ a+g+h+i+j+k)
    (h15 : b+c ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk3 b c d e f) g
    (first_high (by omega))
    (first_low (by omega))
  have s2 := step s1 (pk2 h i j) k
    (first_high (high (by omega) (by omega)))
    (first_low (low (by omega) (by omega) (by omega)))
  have s3 := step s2 (pk3 l m n o p) q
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
lemma layout351 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : e+f ≤ g+h+i+j+k+l)
    (h1 : e+f+r ≤ g+h+i+j+k+l+m+n+o+p+q+s)
    (h2 : m+n+o+p ≤ q+r)
    (h3 : r ≤ l+m+n+o+p+q+s)
    (h4 : h+i+j+k+l+m+n+o+p ≤ d+e+f+g+q+r)
    (h5 : h+i+j+k ≤ d+e+f+g)
    (h6 : b+c+d+e+f ≤ a+g+h+i+j+k+l)
    (h7 : b+c+d+e+f+r ≤ a+g+h+i+j+k+l+m+n+o+p+q+s)
    (h8 : b+c ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk3 b c d e f) g
    (first_high (by omega))
    (first_low (by omega))
  have s2 := step s1 (pk5 h i j k l m n o p) q
    (first_high (high (by omega) (by omega)))
    (first_low (low (by omega) (by omega) (by omega)))
  have s3 := step s2 (pk1 r) s
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (by omega))))
  have hs := finish s3
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout4131 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : f+g+h ≤ i+j)
    (h1 : f+g+h+l+m+n+o+p ≤ i+j+k+q+r)
    (h2 : f+g+h+l+m ≤ i+j+k)
    (h3 : o+p ≤ q+r)
    (h4 : r ≤ n+o+p+q+s)
    (h5 : l+m+n+o+p ≤ j+k+q+r)
    (h6 : l+m ≤ j+k)
    (h7 : j ≤ e+f+g+h+i+k+l+m+n)
    (h8 : j+r ≤ e+f+g+h+i+k+l+m+n+o+p+q+s)
    (h9 : b+c+d+e+f+g+h ≤ a+i+j)
    (h10 : b+c+d+e+f+g+h+l+m+n+o+p ≤ a+i+j+k+q+r)
    (h11 : b+c+d+e+f+g+h+l+m ≤ a+i+j+k)
    (h12 : b+c+d ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk4 b c d e f g h) i
    (first_high (by omega))
    (first_low (by omega))
  have s2 := step s1 (pk1 j) k
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (by omega)))
  have s3 := step s2 (pk3 l m n o p) q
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
lemma layout441 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : f+g+h ≤ i+j+k+l+m)
    (h1 : f+g+h+r ≤ i+j+k+l+m+n+o+p+q+s)
    (h2 : n+o+p ≤ q+r)
    (h3 : r ≤ m+n+o+p+q+s)
    (h4 : j+k+l+m+n+o+p ≤ e+f+g+h+i+q+r)
    (h5 : j+k+l ≤ e+f+g+h+i)
    (h6 : b+c+d+e+f+g+h ≤ a+i+j+k+l+m)
    (h7 : b+c+d+e+f+g+h+r ≤ a+i+j+k+l+m+n+o+p+q+s)
    (h8 : b+c+d ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk4 b c d e f g h) i
    (first_high (by omega))
    (first_low (by omega))
  have s2 := step s1 (pk4 j k l m n o p) q
    (first_high (high (by omega) (by omega)))
    (first_low (low (by omega) (by omega) (by omega)))
  have s3 := step s2 (pk1 r) s
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (by omega))))
  have hs := finish s3
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout531 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : g+h+i+j ≤ k+l+m+n)
    (h1 : g+h+i+j+r ≤ k+l+m+n+o+p+q+s)
    (h2 : o+p ≤ q+r)
    (h3 : r ≤ n+o+p+q+s)
    (h4 : l+m+n+o+p ≤ f+g+h+i+j+k+q+r)
    (h5 : l+m ≤ f+g+h+i+j+k)
    (h6 : b+c+d+e+f+g+h+i+j ≤ a+k+l+m+n)
    (h7 : b+c+d+e+f+g+h+i+j+r ≤ a+k+l+m+n+o+p+q+s)
    (h8 : b+c+d+e ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk5 b c d e f g h i j) k
    (first_high (by omega))
    (first_low (by omega))
  have s2 := step s1 (pk3 l m n o p) q
    (first_high (high (by omega) (by omega)))
    (first_low (low (by omega) (by omega) (by omega)))
  have s3 := step s2 (pk1 r) s
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (high (by omega) (by omega))))
  have hs := finish s3
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (low (by omega) (by omega) (by omega))))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

set_option maxHeartbeats 6000000 in
lemma layout81 (a b c d e f g h i j k l m n o p q r s : ℕ)
    (h0 : j+k+l+m+n+o+p ≤ q+r)
    (h1 : r ≤ i+j+k+l+m+n+o+p+q+s)
    (h2 : b+c+d+e+f+g+h+i+j+k+l+m+n+o+p ≤ a+q+r)
    (h3 : b+c+d+e+f+g+h ≤ a)
    : Feasible (line [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s]) := by
  have s0 := interval_start a
  have s1 := step s0 (pk8 b c d e f g h i j k l m n o p) q
    (first_high (by omega))
    (first_low (by omega))
  have s2 := step s1 (pk1 r) s
    (Nat.zero_le _)
    (first_low (low (by omega) (by omega) (by omega)))
  have hs := finish s2
    (Nat.eq_zero_of_le_zero (first_low (low (by omega) (by omega) (high (by omega) (by omega)))))
  simpa only [line,afterMarks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] using hs

end HalfZero.Strips.Eighteen
