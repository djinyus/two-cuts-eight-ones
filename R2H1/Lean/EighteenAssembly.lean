import TypesEighteen

namespace HalfZero.Strips.Eighteen

set_option maxHeartbeats 5800000 in
theorem combine
    (branch00 : ∀ a b c d e f g h i j k l m n o p q r s : ℕ,
      Kind0 a b c d e f g h → Kind0 s r q p o n m l →
      p+b+c+e ≤ d+r+q+o →
      Good [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s])
    (branch01 : ∀ a b c d e f g h i j k l m n o p q r s : ℕ,
      Kind0 a b c d e f g h → Kind1 s r q p o n m l →
      Good [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s])
    (branch02 : ∀ a b c d e f g h i j k l m n o p q r s : ℕ,
      Kind0 a b c d e f g h → Kind2 s r q p o n m l →
      Good [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s])
    (branch03 : ∀ a b c d e f g h i j k l m n o p q r s : ℕ,
      Kind0 a b c d e f g h → Kind3 s r q p o n m l →
      Good [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s])
    (branch04 : ∀ a b c d e f g h i j k l m n o p q r s : ℕ,
      Kind0 a b c d e f g h → Kind4 s r q p o n m l →
      Good [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s])
    (branch05 : ∀ a b c d e f g h i j k l m n o p q r s : ℕ,
      Kind0 a b c d e f g h → Kind5 s r q p o n m l →
      Good [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s])
    (branch06 : ∀ a b c d e f g h i j k l m n o p q r s : ℕ,
      Kind0 a b c d e f g h → Kind6 s r q p o n m l →
      Good [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s])
    (branch07 : ∀ a b c d e f g h i j k l m n o p q r s : ℕ,
      Kind0 a b c d e f g h → Kind7 s r q p o n m l →
      Good [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s])
    (branch08 : ∀ a b c d e f g h i j k l m n o p q r s : ℕ,
      Kind0 a b c d e f g h → Kind8 s r q p o n m l →
      Good [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s])
    (branch11 : ∀ a b c d e f g h i j k l m n o p q r s : ℕ,
      Kind1 a b c d e f g h → Kind1 s r q p o n m l →
      n+c+d+e+g+h ≤ f+q+p+o+m+l →
      Good [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s])
    (branch12 : ∀ a b c d e f g h i j k l m n o p q r s : ℕ,
      Kind1 a b c d e f g h → Kind2 s r q p o n m l →
      Good [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s])
    (branch13 : ∀ a b c d e f g h i j k l m n o p q r s : ℕ,
      Kind1 a b c d e f g h → Kind3 s r q p o n m l →
      Good [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s])
    (branch14 : ∀ a b c d e f g h i j k l m n o p q r s : ℕ,
      Kind1 a b c d e f g h → Kind4 s r q p o n m l →
      Good [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s])
    (branch15 : ∀ a b c d e f g h i j k l m n o p q r s : ℕ,
      Kind1 a b c d e f g h → Kind5 s r q p o n m l →
      Good [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s])
    (branch16 : ∀ a b c d e f g h i j k l m n o p q r s : ℕ,
      Kind1 a b c d e f g h → Kind6 s r q p o n m l →
      Good [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s])
    (branch17 : ∀ a b c d e f g h i j k l m n o p q r s : ℕ,
      Kind1 a b c d e f g h → Kind7 s r q p o n m l →
      Good [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s])
    (branch18 : ∀ a b c d e f g h i j k l m n o p q r s : ℕ,
      Kind1 a b c d e f g h → Kind8 s r q p o n m l →
      Good [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s])
    (branch22 : ∀ a b c d e f g h i j k l m n o p q r s : ℕ,
      Kind2 a b c d e f g h → Kind2 s r q p o n m l →
      s+b+c ≤ a+r+q →
      Good [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s])
    (branch23 : ∀ a b c d e f g h i j k l m n o p q r s : ℕ,
      Kind2 a b c d e f g h → Kind3 s r q p o n m l →
      Good [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s])
    (branch24 : ∀ a b c d e f g h i j k l m n o p q r s : ℕ,
      Kind2 a b c d e f g h → Kind4 s r q p o n m l →
      Good [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s])
    (branch25 : ∀ a b c d e f g h i j k l m n o p q r s : ℕ,
      Kind2 a b c d e f g h → Kind5 s r q p o n m l →
      Good [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s])
    (branch26 : ∀ a b c d e f g h i j k l m n o p q r s : ℕ,
      Kind2 a b c d e f g h → Kind6 s r q p o n m l →
      Good [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s])
    (branch27 : ∀ a b c d e f g h i j k l m n o p q r s : ℕ,
      Kind2 a b c d e f g h → Kind7 s r q p o n m l →
      Good [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s])
    (branch28 : ∀ a b c d e f g h i j k l m n o p q r s : ℕ,
      Kind2 a b c d e f g h → Kind8 s r q p o n m l →
      Good [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s])
    (branch33 : ∀ a b c d e f g h i j k l m n o p q r s : ℕ,
      Kind3 a b c d e f g h → Kind3 s r q p o n m l →
      q+a+b+d+e ≤ c+s+r+p+o →
      Good [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s])
    (branch34 : ∀ a b c d e f g h i j k l m n o p q r s : ℕ,
      Kind3 a b c d e f g h → Kind4 s r q p o n m l →
      Good [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s])
    (branch35 : ∀ a b c d e f g h i j k l m n o p q r s : ℕ,
      Kind3 a b c d e f g h → Kind5 s r q p o n m l →
      Good [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s])
    (branch36 : ∀ a b c d e f g h i j k l m n o p q r s : ℕ,
      Kind3 a b c d e f g h → Kind6 s r q p o n m l →
      Good [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s])
    (branch37 : ∀ a b c d e f g h i j k l m n o p q r s : ℕ,
      Kind3 a b c d e f g h → Kind7 s r q p o n m l →
      Good [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s])
    (branch38 : ∀ a b c d e f g h i j k l m n o p q r s : ℕ,
      Kind3 a b c d e f g h → Kind8 s r q p o n m l →
      Good [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s])
    (branch44 : ∀ a b c d e f g h i j k l m n o p q r s : ℕ,
      Kind4 a b c d e f g h → Kind4 s r q p o n m l →
      q+a+b+d+e+f ≤ c+s+r+p+o+n →
      Good [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s])
    (branch45 : ∀ a b c d e f g h i j k l m n o p q r s : ℕ,
      Kind4 a b c d e f g h → Kind5 s r q p o n m l →
      Good [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s])
    (branch46 : ∀ a b c d e f g h i j k l m n o p q r s : ℕ,
      Kind4 a b c d e f g h → Kind6 s r q p o n m l →
      Good [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s])
    (branch47 : ∀ a b c d e f g h i j k l m n o p q r s : ℕ,
      Kind4 a b c d e f g h → Kind7 s r q p o n m l →
      Good [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s])
    (branch48 : ∀ a b c d e f g h i j k l m n o p q r s : ℕ,
      Kind4 a b c d e f g h → Kind8 s r q p o n m l →
      Good [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s])
    (branch55 : ∀ a b c d e f g h i j k l m n o p q r s : ℕ,
      Kind5 a b c d e f g h → Kind5 s r q p o n m l →
      o+c+d+f+g ≤ e+q+p+n+m →
      Good [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s])
    (branch56 : ∀ a b c d e f g h i j k l m n o p q r s : ℕ,
      Kind5 a b c d e f g h → Kind6 s r q p o n m l →
      Good [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s])
    (branch57 : ∀ a b c d e f g h i j k l m n o p q r s : ℕ,
      Kind5 a b c d e f g h → Kind7 s r q p o n m l →
      Good [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s])
    (branch58 : ∀ a b c d e f g h i j k l m n o p q r s : ℕ,
      Kind5 a b c d e f g h → Kind8 s r q p o n m l →
      Good [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s])
    (branch66 : ∀ a b c d e f g h i j k l m n o p q r s : ℕ,
      Kind6 a b c d e f g h → Kind6 s r q p o n m l →
      o+d+f+g ≤ e+p+n+m →
      Good [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s])
    (branch67 : ∀ a b c d e f g h i j k l m n o p q r s : ℕ,
      Kind6 a b c d e f g h → Kind7 s r q p o n m l →
      Good [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s])
    (branch68 : ∀ a b c d e f g h i j k l m n o p q r s : ℕ,
      Kind6 a b c d e f g h → Kind8 s r q p o n m l →
      Good [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s])
    (branch77 : ∀ a b c d e f g h i j k l m n o p q r s : ℕ,
      Kind7 a b c d e f g h → Kind7 s r q p o n m l →
      m+d+e+f+h ≤ g+p+o+n+l →
      Good [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s])
    (branch78 : ∀ a b c d e f g h i j k l m n o p q r s : ℕ,
      Kind7 a b c d e f g h → Kind8 s r q p o n m l →
      Good [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s])
    (branch88 : ∀ a b c d e f g h i j k l m n o p q r s : ℕ,
      Kind8 a b c d e f g h → Kind8 s r q p o n m l →
      p+b+c+e+f ≤ d+r+q+o+n →
      Good [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s])
    (a b c d e f g h i j k l m n o p q r s : ℕ) :
    Good [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s] := by
  by_contra ht
  have ha := nine_types a b c d e f g h (fun hfit =>
    ht (put_first (a:=[a,b,c,d,e,f,g,h]) (b:=[i,j,k,l,m,n,o,p,q,r,s]) (by simp) (by simp) hfit (length11 _ rfl)))
  have hrev : ¬Good [s,r,q,p,o,n,m,l,k,j,i,h,g,f,e,d,c,b,a] := fun t => ht (opposite t)
  have hb := nine_types s r q p o n m l (fun hfit =>
    hrev (put_first (a:=[s,r,q,p,o,n,m,l]) (b:=[k,j,i,h,g,f,e,d,c,b,a]) (by simp) (by simp) hfit (length11 _ rfl)))
  rcases ha with ha|ha|ha|ha|ha|ha|ha|ha|ha <;> rcases hb with hb|hb|hb|hb|hb|hb|hb|hb|hb
  · rcases le_total (p+b+c+e) (d+r+q+o) with h₁|h₁
    · exact ht (branch00 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha hb h₁)
    · exact hrev (branch00 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb ha h₁)
  · exact ht (branch01 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha hb)
  · exact ht (branch02 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha hb)
  · exact ht (branch03 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha hb)
  · exact ht (branch04 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha hb)
  · exact ht (branch05 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha hb)
  · exact ht (branch06 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha hb)
  · exact ht (branch07 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha hb)
  · exact ht (branch08 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha hb)
  · exact hrev (branch01 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb ha)
  · rcases le_total (n+c+d+e+g+h) (f+q+p+o+m+l) with h₁|h₁
    · exact ht (branch11 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha hb h₁)
    · exact hrev (branch11 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb ha h₁)
  · exact ht (branch12 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha hb)
  · exact ht (branch13 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha hb)
  · exact ht (branch14 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha hb)
  · exact ht (branch15 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha hb)
  · exact ht (branch16 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha hb)
  · exact ht (branch17 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha hb)
  · exact ht (branch18 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha hb)
  · exact hrev (branch02 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb ha)
  · exact hrev (branch12 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb ha)
  · rcases le_total (s+b+c) (a+r+q) with h₁|h₁
    · exact ht (branch22 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha hb h₁)
    · exact hrev (branch22 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb ha h₁)
  · exact ht (branch23 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha hb)
  · exact ht (branch24 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha hb)
  · exact ht (branch25 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha hb)
  · exact ht (branch26 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha hb)
  · exact ht (branch27 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha hb)
  · exact ht (branch28 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha hb)
  · exact hrev (branch03 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb ha)
  · exact hrev (branch13 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb ha)
  · exact hrev (branch23 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb ha)
  · rcases le_total (q+a+b+d+e) (c+s+r+p+o) with h₁|h₁
    · exact ht (branch33 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha hb h₁)
    · exact hrev (branch33 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb ha h₁)
  · exact ht (branch34 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha hb)
  · exact ht (branch35 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha hb)
  · exact ht (branch36 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha hb)
  · exact ht (branch37 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha hb)
  · exact ht (branch38 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha hb)
  · exact hrev (branch04 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb ha)
  · exact hrev (branch14 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb ha)
  · exact hrev (branch24 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb ha)
  · exact hrev (branch34 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb ha)
  · rcases le_total (q+a+b+d+e+f) (c+s+r+p+o+n) with h₁|h₁
    · exact ht (branch44 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha hb h₁)
    · exact hrev (branch44 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb ha h₁)
  · exact ht (branch45 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha hb)
  · exact ht (branch46 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha hb)
  · exact ht (branch47 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha hb)
  · exact ht (branch48 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha hb)
  · exact hrev (branch05 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb ha)
  · exact hrev (branch15 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb ha)
  · exact hrev (branch25 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb ha)
  · exact hrev (branch35 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb ha)
  · exact hrev (branch45 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb ha)
  · rcases le_total (o+c+d+f+g) (e+q+p+n+m) with h₁|h₁
    · exact ht (branch55 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha hb h₁)
    · exact hrev (branch55 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb ha h₁)
  · exact ht (branch56 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha hb)
  · exact ht (branch57 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha hb)
  · exact ht (branch58 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha hb)
  · exact hrev (branch06 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb ha)
  · exact hrev (branch16 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb ha)
  · exact hrev (branch26 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb ha)
  · exact hrev (branch36 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb ha)
  · exact hrev (branch46 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb ha)
  · exact hrev (branch56 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb ha)
  · rcases le_total (o+d+f+g) (e+p+n+m) with h₁|h₁
    · exact ht (branch66 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha hb h₁)
    · exact hrev (branch66 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb ha h₁)
  · exact ht (branch67 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha hb)
  · exact ht (branch68 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha hb)
  · exact hrev (branch07 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb ha)
  · exact hrev (branch17 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb ha)
  · exact hrev (branch27 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb ha)
  · exact hrev (branch37 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb ha)
  · exact hrev (branch47 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb ha)
  · exact hrev (branch57 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb ha)
  · exact hrev (branch67 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb ha)
  · rcases le_total (m+d+e+f+h) (g+p+o+n+l) with h₁|h₁
    · exact ht (branch77 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha hb h₁)
    · exact hrev (branch77 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb ha h₁)
  · exact ht (branch78 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha hb)
  · exact hrev (branch08 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb ha)
  · exact hrev (branch18 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb ha)
  · exact hrev (branch28 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb ha)
  · exact hrev (branch38 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb ha)
  · exact hrev (branch48 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb ha)
  · exact hrev (branch58 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb ha)
  · exact hrev (branch68 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb ha)
  · exact hrev (branch78 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb ha)
  · rcases le_total (p+b+c+e+f) (d+r+q+o+n) with h₁|h₁
    · exact ht (branch88 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha hb h₁)
    · exact hrev (branch88 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb ha h₁)

end HalfZero.Strips.Eighteen
