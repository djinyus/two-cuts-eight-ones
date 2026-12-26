import Mathlib

/-!
A finite verification of an infinite family of rotations.

Each node gives a suffix, the parity of the number of ones, an optional
exact prefix, and several queues which are all guaranteed reachable.
Extra reachable queues can be forgotten when changing state.
-/

namespace Shuf
abbrev Word := List Bool

def exc : Word :=
  [true,false,false,true,true,false,true,true,false,false,true]

structure Row where
  suf : Word
  par : ℕ
  history : Option Word
  bag : List Word
  left : ℕ
  right : ℕ

namespace Row

/-- A compact notation for a word of at most 11 letters.
Read low bits first, omitting a final sentinel bit. -/
def digits : ℕ → ℕ → Word
  | 0, _ => []
  | k+1, n => if n ≤ 1 then [] else (n % 2 == 1) :: digits k (n/2)

def mkRow (s p h : ℕ) (b : List ℕ) (u v : ℕ) : Row :=
  ⟨digits 11 s, p, if h == 0 then none else some (digits 11 h),
    b.map (digits 11), u, v⟩

def goodStart (r : Row) : Bool :=
  r.suf == [] && r.par == 0 && r.history == some [] &&
    r.bag.all fun q => q == [] || q == [false]

def goodEnd (r : Row) : Bool :=
  r.par == 1 || r.history == some exc || [] ∈ r.bag || [false] ∈ r.bag

def stepOK (r : Row) (a : Bool) (t : Row) : Bool :=
  (t.suf == [a] || t.suf == r.suf ++ [a]) &&
  (t.par == (r.par + a.toNat) % 2) &&
  (t.history == none || t.history == r.history.map (· ++ [a])) &&
  t.bag.all fun q => r.bag.any fun p => (q == p ++ [a]) || (p == a :: q)

def legal (rs : List Row) (r : Row) (a : Bool) (i : ℕ) : Bool :=
  r.suf == [a,a] || (rs[i]?.any fun t => stepOK r a t)

def check (rs : List Row) : Bool :=
  (rs.head?.any goodStart) &&
  rs.all fun r => goodEnd r && legal rs r false r.left && legal rs r true r.right

end Row
end Shuf
