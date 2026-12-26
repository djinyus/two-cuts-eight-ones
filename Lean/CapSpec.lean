import Rows
namespace Shuf.Row

def beginWith (qs : List Word) (r : Row) : Bool :=
  r.suf == [] && r.bag.all fun q => q ∈ qs

def boundary (xs ys : List Word) (rs : List Row) : Bool :=
  (rs.head?.any (beginWith xs)) &&
  rs.all fun r => (r.bag.any fun q => q ∈ ys) &&
    legal rs r false r.left && legal rs r true r.right

def mono (a : Bool) (n : ℕ) : List Word :=
  (List.range (n+1)).map fun k => List.replicate k a

end Shuf.Row
