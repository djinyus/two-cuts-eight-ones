import OddOffset

/-! # A ratio of nine to two between circular gaps -/

namespace HalfZero.Nine
open Four

variable {l h a b c d e f g i j x y : ℕ} {w u v : Word}

lemma restrict_shared {p q n : ℕ} (ht : Deletions u v p q n) (hl : l ≤ n) :
    Deletions u v p q l := ⟨hl.trans ht.1,hl.trans ht.2.1,fun t h => ht.2.2 t (by omega)⟩

lemma pack2 (hw : Interval w i j) (ha : l ≤ a) (hc : l ≤ c)
    (h₁ : a ≤ j+l) (h₂ : i ≤ a+b) (d : ℕ) :
    Interval (w ++ part a b ++ part c d)
      (lower a b c l i j - d) (upper a b c i j + d) := by
  have hh : Deletions (half [a]) (half [c]) a c (min a c) := by
    simpa [shared] using deletions [a] [c] rfl
  have hh' := rich_step hw (restrict_shared hh (l:=l) (by omega)) b d h₁ h₂
  simpa [half,afterMarks,part,List.append_assoc] using hh'

lemma pack3 (hw : Interval w i j) (ha : l ≤ a) (hb : l ≤ b)
    (hd : l ≤ d) (he : l ≤ e) (h₁ : a+b ≤ j+2*l) (h₂ : i ≤ a+b+c) (f : ℕ) :
    Interval (w ++ part a b ++ part c d ++ part e f)
      (lower (a+b) c (d+e) (2*l) i j - f) (upper (a+b) c (d+e) i j + f) := by
  have hh : Deletions (half [a,b]) (half [d,e]) (a+b) (d+e) (min a d + min b e) := by
    simpa [shared] using deletions [a,b] [d,e] rfl
  have hh' := rich_step hw (restrict_shared hh (l:=2*l) (by omega)) c f h₁ h₂
  simpa [half,afterMarks,part,List.append_assoc] using hh'

def Strong (l h : ℕ) (w : Word) : Prop :=
  Interval w 0 h ∨ ∃ i, i ≤ l ∧ Interval w i (i+h+l)

def Wide (l h : ℕ) (w : Word) : Prop := ∃ i, i ≤ l ∧ Interval w i (i+h)

lemma first (hw : Interval w i j) (hi : i = 0) (hj : h ≤ j) :
    Strong l h w := Or.inl (shorten hw hi.le hj (by omega))

lemma second (hw : Interval w i j) (hi : i ≤ l) (hj : i+h+l ≤ j) :
    Strong l h w := Or.inr ⟨i,hi,shorten hw le_rfl hj (by omega)⟩

lemma wide (hw : Interval w i j) (hi : i ≤ l) (hj : i+h ≤ j) :
    Wide l h w := ⟨i,hi,shorten hw le_rfl hj (by omega)⟩

def Bounds (l h a : ℕ) : Prop := l ≤ a ∧ a ≤ h+2*l
def Ratio (l h : ℕ) : Prop := 2*l ≤ h ∧ 2*h ≤ 5*l

end HalfZero.Nine

namespace HalfZero.Nine

/- Resolve a bound involving one packet before looking through previous packets.
This keeps the size of the arithmetic subgoals small. -/

variable {a b c d f i j k l p q r : ℕ}

lemma toDown (h : 0+i ≤ q) : i ≤ q := by omega
lemma toZero (h : 0+i ≤ 0) : i = 0 := by omega
lemma toUp (h : p ≤ 0+j) : p ≤ j := by omega
lemma toUpK (h : p ≤ q+j) : p ≤ j+q := by omega
lemma toBoth (h : p+i ≤ 0+j) : i+p ≤ j := by omega
lemma toBothL (h : p+l+i ≤ 0+j) : i+p+l ≤ j := by omega

lemma downOne (h₀ : p ≤ q) (h₁ : p+a ≤ q+b+j) : p+(a-j-b) ≤ q := by omega
lemma upOne (h₁ : p+i ≤ q+a+b) : p ≤ q+(a+b-i) := by omega
lemma bothOne (h₁ : p+i ≤ q+a+b) (h₂ : p+i ≤ q+b+b+j) :
    p+(a-j-b) ≤ q+(a+b-i) := by omega

lemma downPack (h₀ : p ≤ q) (h₁ : p+r ≤ q+k+f)
    (h₂ : p+l+c+r ≤ q+2*k+f+j) (h₃ : p+r+i ≤ q+l+c+f) :
    p+(lower l c r k i j-f) ≤ q := by unfold lower; omega

lemma upPack (h₀ : p ≤ q+r+c+f) (h₁ : p+i ≤ q+l+c+r+f) (h₂ : p+l ≤ q+r+c+f+j) :
    p ≤ q+(upper l c r i j+f) := by unfold upper; omega

lemma bothPack (h₀ : p ≤ q+r+c+f) (h₁ : p+i ≤ q+l+c+r+f) (h₂ : p+l ≤ q+r+c+f+j)
    (h₃ : p+r ≤ q+k+f+r+c+f) (h₄ : p+r+i ≤ q+k+f+l+c+r+f)
    (h₅ : p+r+l ≤ q+k+f+r+c+f+j)
    (h₆ : p+l+c+r ≤ q+2*k+f+j+r+c+f) (h₇ : p+l+c+r+i ≤ q+2*k+f+j+l+c+r+f)
    (h₈ : p+l+c+r+l ≤ q+2*k+f+j+r+c+f+j)
    (h₉ : p+r+i ≤ q+l+c+f+r+c+f) (ha : p+r+i+i ≤ q+l+c+f+l+c+r+f)
    (hb : p+r+i+l ≤ q+l+c+f+r+c+f+j) :
    p+(lower l c r k i j-f) ≤ q+(upper l c r i j+f) := by
  apply downPack
  · exact upPack h₀ h₁ h₂
  · have hh := upPack (q:=q+k+f) (l:=l) (i:=i) (j:=j) h₃ h₄ h₅
    omega
  · have hh := upPack (q:=q+2*k+f+j) (l:=l) (i:=i) (j:=j) h₆ h₇ h₈
    omega
  · have hh := upPack (q:=q+l+c+f) (l:=l) (i:=i) (j:=j) h₉ ha hb
    omega

end HalfZero.Nine

namespace HalfZero.Nine
open Four

set_option maxHeartbeats 6000000 in
lemma path500 {w : Word} {l h a b c d e f g u v y : ℕ}
    (hr : Ratio l h) (ha : Bounds l h a) (hb : Bounds l h b)
    (hc : Bounds l h c) (hd : Bounds l h d) (he : Bounds l h e)
    (hf : Bounds l h f) (hg : Bounds l h g) (hu : Bounds l h u)
    (hv : Bounds l h v) (hy : Bounds l h y)
    (hw : Interval w 0 h) :
    Strong l h (w ++ part a b) ∨
    Strong l h (w ++ part a b ++ part c d) ∨
    Strong l h (w ++ part a b ++ part c d ++ part e f) ∨
    Strong l h (w ++ part a b ++ part c d ++ part e f ++ part g u) ∨
    Strong l h (w ++ part a b ++ part c d ++ part e f ++ part g u ++ part v y) := by
  unfold Ratio Bounds at *
  have row0 (p0 : l+h ≤ a+b) : Strong l h (w ++ part a b) := by
    have a0 := one (b:=a) hw (by clear * - hr; omega) b
    exact second a0 (toDown (downOne (by clear * - hr; omega) (by clear * - ha hb; omega))) (toBothL (bothOne (by clear * - p0; omega) (by clear * - hb; omega)))
  have row1 (p0 : h ≤ c+d) (p1 : a ≤ b+c+d)
      (p2 : c ≤ a+b+d) : Strong l h (w ++ part a b ++ part c d) := by
    have a0 := one (b:=a) hw (by clear * - hr; omega) b
    have a1 := one (b:=c) a0 (toDown (downOne (by clear * - hr; omega) (by clear * - ha hb hc; omega))) d
    exact first a1 (toZero (downOne (by clear * - hr; omega) (upOne (by clear * - p2; omega)))) (toUp (upOne (downOne (by clear * - p0; omega) (by clear * - p1; omega))))
  have row2 (p0 : c ≤ l+d) (p1 : a ≤ l+h)
      (p2 : a ≤ b+c+d) (p3 : a+b+c ≤ 2*l+h+d) : Strong l h (w ++ part a b ++ part c d) := by
    have a0 := pack2 (l:=l) (a:=a) (b:=b) (c:=c) hw ha.1 hc.1 (by clear * - p1; omega) (by clear * - hr; omega) d
    exact first a0 (toZero (downPack (by clear * - hr; omega) (by clear * - p0; omega) (by clear * - p3; omega) (by clear * - ha p0; omega))) (toUp (upPack (by clear * - hb hc hd hr; omega) (by clear * - ha hb hc hr; omega) (by clear * - p2; omega)))
  have row3 (p0 : h ≤ e+f) (p1 : e ≤ c+d+f)
      (p2 : c ≤ a+b+d+e) (p3 : h+c ≤ a+b+d+e+f)
      (p4 : a+e ≤ h+b+c+d+f) : Strong l h (w ++ part a b ++ part c d ++ part e f) := by
    have a0 := one (b:=a) hw (by clear * - hr; omega) b
    have a1 := one (b:=c) a0 (toDown (downOne (by clear * - hr; omega) (by clear * - ha hb hc; omega))) d
    have a2 := one (b:=e) a1 (toDown (downOne (by clear * - hr; omega) (upOne (by clear * - p2; omega)))) f
    exact first a2 (toZero (downOne (by clear * - hr; omega) (upOne (downOne (by clear * - p1; omega) (by clear * - p4; omega))))) (toUp (upOne (downOne (by clear * - p0; omega) (upOne (by clear * - p3; omega)))))
  have row4 (p0 : h ≤ g+u) (p1 : a+b ≤ 2*l+h)
      (p2 : d+e ≤ 2*l+f+g) (p3 : h+d+e ≤ 2*l+f+g+u)
      (p4 : a+b+g ≤ h+c+d+e+f+u) (p5 : a+b+c+d+e ≤ 4*l+f+g+u)
      (p6 : a+b+c+d+e ≤ 4*l+h+f+g) : Strong l h (w ++ part a b ++ part c d ++ part e f ++ part g u) := by
    have a0 := pack3 (l:=l) (a:=a) (b:=b) (c:=c) (d:=d) (e:=e) hw ha.1 hb.1 hd.1 he.1 (by clear * - p1; omega) (by clear * - hr; omega) f
    have a1 := one (b:=g) a0 (toDown (downPack (by clear * - hr; omega) (by clear * - p2; omega) (by clear * - p6; omega) (by clear * - hb hc p2; omega))) u
    exact first a1 (toZero (downOne (by clear * - hr; omega) (upPack (by clear * - hc hd he hf hg hr hu; omega) (by clear * - ha hb hc hd he hg hr; omega) (by clear * - p4; omega)))) (toUp (upOne (downPack (by clear * - p0; omega) (by clear * - p3; omega) (by clear * - p5; omega) (by clear * - hb hc p3; omega))))
  have row5 (p0 : g ≤ l+u) (p1 : e ≤ l+c+d)
      (p2 : h+e ≤ c+d+f+g+u) (p3 : a+e ≤ l+h+b+c+d)
      (p4 : a+e ≤ b+c+d+f+g+u) (p5 : c+g ≤ a+b+d+e+f+u)
      (p6 : e+f+g ≤ 2*l+c+d+u) (p7 : a+e+f+g ≤ 2*l+h+b+c+d+u) : Strong l h (w ++ part a b ++ part c d ++ part e f ++ part g u) := by
    have a0 := one (b:=a) hw (by clear * - hr; omega) b
    have a1 := one (b:=c) a0 (toDown (downOne (by clear * - hr; omega) (by clear * - ha hb hc; omega))) d
    have a2 := pack2 (l:=l) (a:=e) (b:=f) (c:=g) a1 he.1 hg.1 (toUpK (upOne (downOne (by clear * - p1; omega) (by clear * - p3; omega)))) (toDown (downOne (by clear * - hr; omega) (upOne (by clear * - ha hb hc hd he hf hr; omega)))) u
    exact first a2 (toZero (downPack (by clear * - hr; omega) (by clear * - p0; omega) (upOne (downOne (by clear * - p6; omega) (by clear * - p7; omega))) (downOne (by clear * - he p0; omega) (upOne (by clear * - p5; omega))))) (toUp (upPack (by clear * - hf hg hr hu; omega) (downOne (by clear * - he hf hg hr; omega) (upOne (by clear * - ha hb hc hd he hf hg hr hu; omega))) (upOne (downOne (by clear * - p2; omega) (by clear * - p4; omega)))))
  have row6 (p0 : u+v ≤ 2*l+y) (p1 : e+f ≤ 2*l+c+d)
      (p2 : h+e+f ≤ c+d+g+u+v+y) (p3 : a+e+f ≤ 2*l+h+b+c+d)
      (p4 : a+e+f ≤ b+c+d+g+u+v+y) (p5 : c+u+v ≤ a+b+d+e+f+g+y)
      (p6 : e+f+g+u+v ≤ 4*l+c+d+y) (p7 : a+e+f+g+u+v ≤ 4*l+h+b+c+d+y) : Strong l h (w ++ part a b ++ part c d ++ part e f ++ part g u ++ part v y) := by
    have a0 := one (b:=a) hw (by clear * - hr; omega) b
    have a1 := one (b:=c) a0 (toDown (downOne (by clear * - hr; omega) (by clear * - ha hb hc; omega))) d
    have a2 := pack3 (l:=l) (a:=e) (b:=f) (c:=g) (d:=u) (e:=v) a1 he.1 hf.1 hu.1 hv.1 (toUpK (upOne (downOne (by clear * - p1; omega) (by clear * - p3; omega)))) (toDown (downOne (by clear * - hr; omega) (upOne (by clear * - ha hb hc hd he hf hr; omega)))) y
    exact first a2 (toZero (downPack (by clear * - hr; omega) (by clear * - p0; omega) (upOne (downOne (by clear * - p6; omega) (by clear * - p7; omega))) (downOne (by clear * - he hf p0; omega) (upOne (by clear * - p5; omega))))) (toUp (upPack (by clear * - hg hr hu hv; omega) (downOne (by clear * - he hf hg hr; omega) (upOne (by clear * - ha hb hc hd he hf hg hr hu; omega))) (upOne (downOne (by clear * - p2; omega) (by clear * - p4; omega)))))
  have row7 (p0 : h ≤ g+u) (p1 : g ≤ e+f+u)
      (p2 : e ≤ c+d+f+g) (p3 : c ≤ a+b+d+e)
      (p4 : h+e ≤ c+d+f+g+u) (p5 : a+e ≤ b+c+d+f+g+u)
      (p6 : c+g ≤ a+b+d+e+f+u) (p7 : a+e ≤ h+b+c+d+f+g) : Strong l h (w ++ part a b ++ part c d ++ part e f ++ part g u) := by
    have a0 := one (b:=a) hw (by clear * - hr; omega) b
    have a1 := one (b:=c) a0 (toDown (downOne (by clear * - hr; omega) (by clear * - ha hb hc; omega))) d
    have a2 := one (b:=e) a1 (toDown (downOne (by clear * - hr; omega) (upOne (by clear * - p3; omega)))) f
    have a3 := one (b:=g) a2 (toDown (downOne (by clear * - hr; omega) (upOne (downOne (by clear * - p2; omega) (by clear * - p7; omega))))) u
    exact first a3 (toZero (downOne (by clear * - hr; omega) (upOne (downOne (by clear * - p1; omega) (upOne (by clear * - p6; omega)))))) (toUp (upOne (downOne (by clear * - p0; omega) (upOne (downOne (by clear * - p4; omega) (by clear * - p5; omega))))))
  have row8 (p0 : h ≤ v+y) (p1 : v ≤ g+u+y)
      (p2 : a+b ≤ 2*l+h) (p3 : d+e ≤ 2*l+f+g)
      (p4 : d+e+v ≤ 2*l+f+g+u+y) (p5 : a+b+g ≤ c+d+e+f+u+v+y)
      (p6 : a+b+g ≤ h+c+d+e+f+u+v) (p7 : a+b+c+d+e ≤ 4*l+h+f+g)
      (p8 : a+b+c+d+e+v ≤ 4*l+h+f+g+u+y) : Strong l h (w ++ part a b ++ part c d ++ part e f ++ part g u ++ part v y) := by
    have a0 := pack3 (l:=l) (a:=a) (b:=b) (c:=c) (d:=d) (e:=e) hw ha.1 hb.1 hd.1 he.1 (by clear * - p2; omega) (by clear * - hr; omega) f
    have a1 := one (b:=g) a0 (toDown (downPack (by clear * - hr; omega) (by clear * - p3; omega) (by clear * - p7; omega) (by clear * - ha hb p3; omega))) u
    have a2 := one (b:=v) a1 (toDown (downOne (by clear * - hr; omega) (upPack (by clear * - hc hd he hf hg hr hu; omega) (by clear * - ha hb hc hd he hg hr; omega) (by clear * - p6; omega)))) y
    exact first a2 (toZero (downOne (by clear * - hr; omega) (upOne (downPack (by clear * - p1; omega) (by clear * - p4; omega) (by clear * - p8; omega) (by clear * - ha hb p4; omega))))) (toUp (upOne (downOne (by clear * - p0; omega) (upPack (by clear * - hc hd he hf hg hr hu hv hy; omega) (by clear * - ha hb hc hd he hf hg hr hu; omega) (by clear * - p5; omega)))))
  have row9 (p0 : l+h ≤ g+u) (p1 : e ≤ c+d+f+g)
      (p2 : c ≤ a+b+d+e) (p3 : g ≤ l+e+f+u)
      (p4 : l+h+e ≤ c+d+f+g+u) (p5 : a+e ≤ h+b+c+d+f+g)
      (p6 : l+a+e ≤ b+c+d+f+g+u) (p7 : c+g ≤ l+a+b+d+e+f+u)
      (p8 : l+h+c ≤ a+b+d+e+f+2*u) : Strong l h (w ++ part a b ++ part c d ++ part e f ++ part g u) := by
    have a0 := one (b:=a) hw (by clear * - hr; omega) b
    have a1 := one (b:=c) a0 (toDown (downOne (by clear * - hr; omega) (by clear * - ha hb hc; omega))) d
    have a2 := one (b:=e) a1 (toDown (downOne (by clear * - hr; omega) (upOne (by clear * - p2; omega)))) f
    have a3 := one (b:=g) a2 (toDown (downOne (by clear * - hr; omega) (upOne (downOne (by clear * - p1; omega) (by clear * - p5; omega))))) u
    exact second a3 (toDown (downOne (by clear * - hr; omega) (upOne (downOne (by clear * - p3; omega) (upOne (by clear * - p7; omega)))))) (toBothL (bothOne (downOne (by clear * - p0; omega) (upOne (downOne (by clear * - p4; omega) (by clear * - p6; omega)))) (bothOne (downOne (by clear * - he hf hr hu; omega) (upOne (by clear * - p8; omega))) (bothOne (downOne (by clear * - hc hd hf hr; omega) (by clear * - ha hc hd hf hr hu; omega)) (bothOne (by clear * - ha hb hd hr; omega) (by clear * - hb; omega))))))
  have row10 (p0 : l+h ≤ v+y) (p1 : v ≤ l+g+u+y)
      (p2 : a+b ≤ 2*l+h) (p3 : d+e ≤ 2*l+f+g)
      (p4 : h+d+e ≤ l+f+g+u+2*y) (p5 : a+b+g ≤ h+c+d+e+f+u+v)
      (p6 : d+e+v ≤ 3*l+f+g+u+y) (p7 : l+a+b+g ≤ c+d+e+f+u+v+y)
      (p8 : a+b+c+d+e ≤ 4*l+h+f+g) (p9 : a+b+c+d+e ≤ 3*l+f+g+u+2*y)
      (p10 : a+b+c+d+e+v ≤ 5*l+h+f+g+u+y) : Strong l h (w ++ part a b ++ part c d ++ part e f ++ part g u ++ part v y) := by
    have a0 := pack3 (l:=l) (a:=a) (b:=b) (c:=c) (d:=d) (e:=e) hw ha.1 hb.1 hd.1 he.1 (by clear * - p2; omega) (by clear * - hr; omega) f
    have a1 := one (b:=g) a0 (toDown (downPack (by clear * - hr; omega) (by clear * - p3; omega) (by clear * - p8; omega) (by clear * - ha hc p3; omega))) u
    have a2 := one (b:=v) a1 (toDown (downOne (by clear * - hr; omega) (upPack (by clear * - hc hd he hf hg hr hu; omega) (by clear * - ha hb hc hd he hg hr; omega) (by clear * - p5; omega)))) y
    exact second a2 (toDown (downOne (by clear * - hr; omega) (upOne (downPack (by clear * - p1; omega) (by clear * - p6; omega) (by clear * - p10; omega) (by clear * - hb hc p6; omega))))) (toBothL (bothOne (downOne (by clear * - p0; omega) (upPack (by clear * - hc hd he hf hg hr hu p0; omega) (by clear * - ha hb hc hd he hf hg hr hu hv; omega) (by clear * - p7; omega))) (bothOne (downPack (by clear * - hg hr hu hy; omega) (by clear * - p4; omega) (by clear * - p9; omega) (by clear * - ha hb hc hr hu hy p3; omega)) (bothPack (by clear * - hc hd he hf hr; omega) (by clear * - ha hb hc hd hr; omega) (by clear * - hd he hr hu hy p2; omega) (by clear * - hf hr; omega) (by clear * - ha hb hr; omega) (by clear * - hr hu hy p2; omega) (by clear * - ha hb hf hr hu hy; omega) (by clear * - hr; omega) (by clear * - hf hr hy p2; omega) (by clear * - ha hb hc hr; omega) (by clear * - ha hb hr; omega) (by clear * - hc; omega)))))
  have row11 (p0 : l+h ≤ v+y) (p1 : g ≤ l+u+v)
      (p2 : e ≤ l+c+d) (p3 : h+g ≤ u+v+y)
      (p4 : a+e ≤ l+h+b+c+d) (p5 : c+g ≤ a+b+d+e+f+u+v)
      (p6 : e+v ≤ l+c+d+f+g+u+y) (p7 : e+f+g ≤ 2*l+c+d+u+v)
      (p8 : h+e+f+g ≤ l+c+d+u+v+y) (p9 : a+e+f+g ≤ l+b+c+d+u+v+y)
      (p10 : l+h+c+g ≤ a+b+d+e+f+u+v+y) (p11 : a+e+v ≤ l+h+b+c+d+f+g+u+y)
      (p12 : a+e+f+g ≤ 2*l+h+b+c+d+u+v) : Strong l h (w ++ part a b ++ part c d ++ part e f ++ part g u ++ part v y) := by
    have a0 := one (b:=a) hw (by clear * - hr; omega) b
    have a1 := one (b:=c) a0 (toDown (downOne (by clear * - hr; omega) (by clear * - ha hb hc; omega))) d
    have a2 := pack2 (l:=l) (a:=e) (b:=f) (c:=g) a1 he.1 hg.1 (toUpK (upOne (downOne (by clear * - p2; omega) (by clear * - p4; omega)))) (toDown (downOne (by clear * - hr; omega) (upOne (by clear * - ha hb hc hd he hf hr; omega)))) u
    have a3 := one (b:=v) a2 (toDown (downPack (by clear * - hr; omega) (by clear * - p1; omega) (upOne (downOne (by clear * - p7; omega) (by clear * - p12; omega))) (downOne (by clear * - he p1; omega) (upOne (by clear * - p5; omega))))) y
    exact second a3 (toDown (downOne (by clear * - hr; omega) (upPack (by clear * - hf hg hr hu hv hy; omega) (downOne (by clear * - he hf hg hr hu hv; omega) (upOne (by clear * - ha hb hc hd he hf hg hr hu hv hy; omega))) (upOne (downOne (by clear * - p6; omega) (by clear * - p11; omega)))))) (toBothL (bothOne (downPack (by clear * - p0; omega) (by clear * - p3; omega) (upOne (downOne (by clear * - p8; omega) (by clear * - p9; omega))) (downOne (by clear * - he p3; omega) (upOne (by clear * - p10; omega)))) (bothPack (by clear * - hf hr hu hy; omega) (by clear * - ha hb hc hd he hf hg hr hu hy; omega) (by clear * - hf hg hr hu hy p2 p4; omega) (by clear * - hf hr hu; omega) (by clear * - ha hb hc hd he hf hr hu; omega) (by clear * - ha hb hc hd he hf hr hu hy p2; omega) (by clear * - ha hb hc hd he hr hu hy p2; omega) (by clear * - ha hb hc hd hr hu; omega) (by clear * - hr hu hy p2 p4; omega) (by clear * - ha hb hc hd he hf hr hu; omega) (by clear * - ha hb hc hd he hf hr hu hy; omega) (by clear * - ha hb hc hd hf hr hu; omega))))
  rcases le_total (l+h) (a+b) with d0|d0
  · exact Or.inl (row0 (by clear * - d0; omega))
  · rcases le_total (h) (c+d) with d1|d1
    · rcases le_total (c) (a+b+d) with d2|d2
      · exact Or.inr (Or.inl (row1 (by clear * - d1; omega) (by clear * - d0 hb hc hd hr; omega) (by clear * - d2; omega)))
      · rcases le_total (h+c) (a+b+d+e+f) with d3|d3
        · rcases le_total (c) (a+b+d+e) with d4|d4
          · exact Or.inr (Or.inr (Or.inl (row3 (by clear * - d2 d3; omega) (by clear * - d2 ha hb hd he hf hr; omega) (by clear * - d4; omega) (by clear * - d3; omega) (by clear * - d0 d1 hb he hf; omega))))
          · rcases le_total (h) (g+u) with d5|d5
            · exact Or.inr (Or.inr (Or.inr (Or.inl (row4 (by clear * - d5; omega) (by clear * - d0; omega) (by clear * - d4 ha hb hc hf hr; omega) (by clear * - d4 ha hb hc hf hg hr hu; omega) (by clear * - d0 d1 he hf hg hu; omega) (by clear * - d3 d4 d5 hc; omega) (by clear * - d3 d4 hc; omega)))))
            · exact Or.inr (Or.inr (Or.inr (Or.inl (row5 (by clear * - d5 hr hu; omega) (by clear * - d4; omega) (by clear * - d2 ha hb hd he hf hg hr hu; omega) (by clear * - d4; omega) (by clear * - d4; omega) (by clear * - d3 d5; omega) (by clear * - d4 d5 hb hd hf hr hu; omega) (by clear * - d4 hb hd hf hg hr hu; omega)))))
        · rcases le_total (c+g) (a+b+d+e+f+u) with d4|d4
          · rcases le_total (g) (l+u) with d5|d5
            · exact Or.inr (Or.inr (Or.inr (Or.inl (row5 (by clear * - d5; omega) (by clear * - d2 ha hb hd he hr; omega) (by clear * - d2 ha hb hd he hf hg hr hu; omega) (by clear * - d3; omega) (by clear * - d2 hb he hf hg hr hu; omega) (by clear * - d4; omega) (by clear * - d3 ha hb hd hg hr hu; omega) (by clear * - d3 d5; omega)))))
            · rcases le_total (c) (a+b+d+e) with d6|d6
              · exact Or.inr (Or.inr (Or.inr (Or.inl (row7 (by clear * - d5 hr hu; omega) (by clear * - d2 d4; omega) (by clear * - d1 he hf hg; omega) (by clear * - d6; omega) (by clear * - d2 ha hb hd he hf hg hr hu; omega) (by clear * - d2 hb he hf hg hr hu; omega) (by clear * - d4; omega) (by clear * - d3; omega)))))
              · rcases le_total (a+b+c+d+e) (4*l+f+g+u) with d7|d7
                · exact Or.inr (Or.inr (Or.inr (Or.inl (row4 (by clear * - d5 hr hu; omega) (by clear * - d0; omega) (by clear * - d3 ha hb hc hf hg hr; omega) (by clear * - d5 d6 ha hb hc hr hu; omega) (by clear * - d0 d1 he hf hg hu; omega) (by clear * - d7; omega) (by clear * - d5 d6 hc hf hr hu; omega)))))
                · rcases le_total (a+b+c+d+e+v) (5*l+h+f+g+u+y) with d8|d8
                  · rcases le_total (l+h) (v+y) with d9|d9
                    · exact Or.inr (Or.inr (Or.inr (Or.inr (row10 (by clear * - d9; omega) (by clear * - d5 hr hu hv hy; omega) (by clear * - d0; omega) (by clear * - d3 ha hb hc hf hg hr; omega) (by clear * - d3 d5 ha hb hc hf hr hu hy; omega) (by clear * - d0 hc hd he hf hg hr hu hv; omega) (by clear * - d5 d6 hb hc hf hr hu hv hy; omega) (by clear * - d2 hd he hf hg hr hv hy; omega) (by clear * - d5 d6 hc hf hr hu; omega) (by clear * - d5 d6 hc hf hr hu hy; omega) (by clear * - d8; omega)))))
                    · rcases le_total (u+v) (2*l+y) with d10|d10
                      · exact Or.inr (Or.inr (Or.inr (Or.inr (row6 (by clear * - d10; omega) (by clear * - d3 ha hr; omega) (by clear * - d3 hd hg hr hu hy; omega) (by clear * - d3; omega) (by clear * - d3 hd hr hu; omega) (by clear * - d4 d5 d9 hr hy; omega) (by clear * - d6 d7 d9 hb hc hd hr hy; omega) (by clear * - d6 d7 hb hc hr hv hy; omega)))))
                      · exact Or.inr (Or.inr (Or.inr (Or.inr (row8 (by clear * - d10 d5 d6 d7 hc hf hr hy; omega) (by clear * - d5 d9 hr hu hy; omega) (by clear * - d0; omega) (by clear * - d3 ha hb hc hf hg hr; omega) (by clear * - d5 d6 ha hb hc hf hr hu hv hy; omega) (by clear * - d2 hd hf hg hr hu hy; omega) (by clear * - d0 hc hd he hf hg hr hu hv; omega) (by clear * - d5 d6 hc hf hr hu; omega) (by clear * - d5 d6 d9 hc hf hr hu hy; omega)))))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (row11 (by clear * - d5 d6 d8 hc hr hu hy; omega) (by clear * - d4 d6 d7 hc hr hu hv; omega) (by clear * - d6; omega) (by clear * - d6 d8 hc hr hu hy; omega) (by clear * - d3; omega) (by clear * - d4; omega) (by clear * - d2 ha hb hd he hf hg hr hu hv hy; omega) (by clear * - d3 ha hb hd hg hr hv; omega) (by clear * - d6 d7 ha hc hd hr hu hv hy; omega) (by clear * - d3 hb hd hg hr hu hy; omega) (by clear * - d8 hc hf hr hu hy; omega) (by clear * - d2 hb he hf hg hr hu hv hy; omega) (by clear * - d3 hd hg hr hv; omega)))))
          · rcases le_total (a+b+c+d+e) (4*l+f+g+u) with d5|d5
            · exact Or.inr (Or.inr (Or.inr (Or.inl (row4 (by clear * - d4 ha hb hc hd he hf hr hu; omega) (by clear * - d0; omega) (by clear * - d3 ha hb hc hf hg hr; omega) (by clear * - d4 hb hc hf hr hu; omega) (by clear * - d0 d1 he hf hg hu; omega) (by clear * - d5; omega) (by clear * - d4 hc hf hr hu; omega)))))
            · rcases le_total (a+b+c+d+e+v) (5*l+h+f+g+u+y) with d6|d6
              · rcases le_total (l+h) (v+y) with d7|d7
                · exact Or.inr (Or.inr (Or.inr (Or.inr (row10 (by clear * - d7; omega) (by clear * - d4 ha hb hc hd he hf hr hu hv hy; omega) (by clear * - d0; omega) (by clear * - d3 ha hb hc hf hg hr; omega) (by clear * - d4 ha hb hc hf hr hy; omega) (by clear * - d0 hc hd he hf hg hr hu hv; omega) (by clear * - d4 hb hc hf hr hu hv hy; omega) (by clear * - d2 hd he hg hr hu hv hy; omega) (by clear * - d4 hc hf hr hu; omega) (by clear * - d4 hc hf hr hu hy; omega) (by clear * - d6; omega)))))
                · rcases le_total (h) (v+y) with d8|d8
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (row8 (by clear * - d8; omega) (by clear * - d4 d6 d7 ha hb hd he hr hu hy; omega) (by clear * - d0; omega) (by clear * - d3 ha hb hc hf hg hr; omega) (by clear * - d4 ha hb hc hf hr hu hv hy; omega) (by clear * - d2 hd he hg hr hv hy; omega) (by clear * - d0 hc hd he hf hg hr hu hv; omega) (by clear * - d4 hc hf hr hu; omega) (by clear * - d4 d7 hc hf hr hu hy; omega)))))
                  · rcases le_total (e+f+g+u+v) (4*l+c+d+y) with d9|d9
                    · exact Or.inr (Or.inr (Or.inr (Or.inr (row6 (by clear * - d4 d5 d8 hc hf hr hy; omega) (by clear * - d3 hd hr; omega) (by clear * - d3 ha hb hg hr hu hv; omega) (by clear * - d3; omega) (by clear * - d4; omega) (by clear * - d4 d8 ha hb hc hd he hf hr hy; omega) (by clear * - d9; omega) (by clear * - d3 d5 d7 hb hc hd hf hr hy; omega)))))
                    · exact Or.inr (Or.inr (Or.inr (Or.inl (row9 (by clear * - d4 d7 d9 ha hd hr hu hy; omega) (by clear * - d4; omega) (by clear * - d5 d7 d9 ha hc hd hr hy; omega) (by clear * - d2 d5 hc hf hr hu; omega) (by clear * - d3 ha hb hd hg hr hu; omega) (by clear * - d3; omega) (by clear * - d4 hb; omega) (by clear * - d5 hc hf hr hu; omega) (by clear * - d5 d7 d9 ha hb hc hd hf hr hu hy; omega)))))
              · rcases le_total (h+g) (u+v+y) with d7|d7
                · exact Or.inr (Or.inr (Or.inr (Or.inr (row11 (by clear * - d4 d6 hc hf hr hu hy; omega) (by clear * - d3 d6 hc hf hr hu; omega) (by clear * - d2 ha hb hd he hr; omega) (by clear * - d7; omega) (by clear * - d3; omega) (by clear * - d5 hc hf hr hu hv; omega) (by clear * - d2 ha hb hd he hf hg hr hu hv hy; omega) (by clear * - d3 ha hb hd hg hr hv; omega) (by clear * - d3 d6 hc hd hf hr hu hy; omega) (by clear * - d3 d7; omega) (by clear * - d6 hc hf hr hu hy; omega) (by clear * - d2 hb he hf hg hr hu hv hy; omega) (by clear * - d3 hb hg hr hv; omega)))))
                · exact Or.inr (Or.inr (Or.inr (Or.inl (row9 (by clear * - d4 d6 d7 hc hf hr hu hy; omega) (by clear * - d4; omega) (by clear * - d6 d7 hc hr hu hy; omega) (by clear * - d2 d5 hc hf hr hu; omega) (by clear * - d3 ha hb hd hg hr hu; omega) (by clear * - d3; omega) (by clear * - d4 hb; omega) (by clear * - d5 hc hf hr hu; omega) (by clear * - d6 d7 hc hf hr hu hy; omega)))))
    · exact Or.inr (Or.inl (row2 (by clear * - d1 hd hr; omega) (by clear * - d0; omega) (by clear * - d0 hb hc hd hr; omega) (by clear * - d0 d1 hd hr; omega)))

set_option maxHeartbeats 6000000 in
lemma path104 {w : Word} {l h a : ℕ}
    (_hr : Ratio l h) (ha : Bounds l h a)
    (_hlast : a ≤ 3*l)
    (hw : Interval w 0 h) :
    Feasible (w ++ part a (2*l)) := by
  unfold Ratio Bounds at *
  have row0 : Feasible (w ++ part a (2*l)) := by
    have a0 := one (b:=a) hw (by clear * - _hr; omega) (2*l)
    exact finish a0 (toZero (downOne (by clear * - _hr; omega) (by clear * - ha; omega)))
  exact row0

set_option maxHeartbeats 6000000 in
lemma path204 {w : Word} {l h a b c : ℕ}
    (_hr : Ratio l h) (ha : Bounds l h a) (hb : Bounds l h b)
    (hc : Bounds l h c)
    (hlast : c ≤ 3*l)
    (hw : Interval w 0 h) :
    Feasible (w ++ part a b ++ part c (2*l)) := by
  unfold Ratio Bounds at *
  have row0 : Feasible (w ++ part a b ++ part c (2*l)) := by
    have a0 := one (b:=a) hw (by clear * - _hr; omega) b
    have a1 := one (b:=c) a0 (toDown (downOne (by clear * - _hr; omega) (by clear * - ha hb hc; omega))) (2*l)
    exact finish a1 (toZero (downOne (by clear * - _hr; omega) (upOne (by clear * - ha hlast; omega))))
  exact row0

set_option maxHeartbeats 6000000 in
lemma path301 {w : Word} {l h a b c d e : ℕ}
    (_hr : Ratio l h) (ha : Bounds l h a) (hb : Bounds l h b)
    (hc : Bounds l h c) (hd : Bounds l h d) (_he : Bounds l h e)
    (hlast : e ≤ 3*l) (hguard : h ≤ e+l)
    (hw : Interval w 0 h) :
    Feasible (w ++ part a b ++ part c d ++ part e (2*l)) := by
  unfold Ratio Bounds at *
  have row0 : Feasible (w ++ part a b ++ part c d ++ part e (2*l)) := by
    have a0 := one (b:=a) hw (by clear * - _hr; omega) b
    have a1 := one (b:=c) a0 (toDown (downOne (by clear * - _hr; omega) (by clear * - ha hb hc; omega))) d
    have a2 := one (b:=e) a1 (toDown (downOne (by clear * - _hr; omega) (upOne (by clear * - ha hb hc hd hguard; omega)))) (2*l)
    exact finish a2 (toZero (downOne (by clear * - _hr; omega) (upOne (downOne (by clear * - hc hlast; omega) (by clear * - ha hb hc hd hlast; omega)))))
  exact row0

set_option maxHeartbeats 6000000 in
lemma path302 {w : Word} {l h a b c d e : ℕ}
    (_hr : Ratio l h) (ha : Bounds l h a) (hb : Bounds l h b)
    (hc : Bounds l h c) (hd : Bounds l h d) (_he : Bounds l h e)
    (hlast : e ≤ 3*l) (hguard : h ≤ e+d)
    (hw : Interval w 0 h) :
    Feasible (w ++ part a b ++ part c d ++ part e (2*l)) := by
  unfold Ratio Bounds at *
  have row0 : Feasible (w ++ part a b ++ part c d ++ part e (2*l)) := by
    have a0 := one (b:=a) hw (by clear * - _hr; omega) b
    have a1 := one (b:=c) a0 (toDown (downOne (by clear * - _hr; omega) (by clear * - ha hb hc; omega))) d
    have a2 := one (b:=e) a1 (toDown (downOne (by clear * - _hr; omega) (upOne (by clear * - ha hb hc hguard; omega)))) (2*l)
    exact finish a2 (toZero (downOne (by clear * - _hr; omega) (upOne (downOne (by clear * - hc hlast; omega) (by clear * - ha hb hc hd hlast; omega)))))
  exact row0

set_option maxHeartbeats 6000000 in
lemma path303 {w : Word} {l h a b c d e : ℕ}
    (_hr : Ratio l h) (ha : Bounds l h a) (hb : Bounds l h b)
    (hc : Bounds l h c) (hd : Bounds l h d) (he : Bounds l h e)
    (hlast : e ≤ 3*l) (hguard : c ≤ 4*l)
    (hw : Interval w 0 h) :
    Feasible (w ++ part a b ++ part c d ++ part e (2*l)) := by
  unfold Ratio Bounds at *
  have row0 : Feasible (w ++ part a b ++ part c d ++ part e (2*l)) := by
    have a0 := one (b:=a) hw (by clear * - _hr; omega) b
    have a1 := one (b:=c) a0 (toDown (downOne (by clear * - _hr; omega) (by clear * - ha hb hc; omega))) d
    have a2 := one (b:=e) a1 (toDown (downOne (by clear * - _hr; omega) (upOne (by clear * - ha hb hd he hguard; omega)))) (2*l)
    exact finish a2 (toZero (downOne (by clear * - _hr; omega) (upOne (downOne (by clear * - hc hlast; omega) (by clear * - ha hb hc hd hlast; omega)))))
  exact row0

set_option maxHeartbeats 6000000 in
lemma path404 {w : Word} {l h a b c d e f g : ℕ}
    (hr : Ratio l h) (ha : Bounds l h a) (hb : Bounds l h b)
    (hc : Bounds l h c) (hd : Bounds l h d) (he : Bounds l h e)
    (hf : Bounds l h f) (hg : Bounds l h g)
    (hlast : g ≤ 3*l)
    (hw : Interval w 0 h) :
    Feasible (w ++ part a b ++ part c d ++ part e f ++ part g (2*l)) := by
  unfold Ratio Bounds at *
  have row0 (p0 : c+d ≤ 2*l+a+b) (p1 : f+g ≤ 4*l)
      (p2 : c+d+e+f+g ≤ 6*l+a+b) : Feasible (w ++ part a b ++ part c d ++ part e f ++ part g (2*l)) := by
    have a0 := one (b:=a) hw (by clear * - hr; omega) b
    have a1 := pack3 (l:=l) (a:=c) (b:=d) (c:=e) (d:=f) (e:=g) a0 hc.1 hd.1 hf.1 hg.1 (toUpK (upOne (by clear * - p0; omega))) (toDown (downOne (by clear * - hr; omega) (by clear * - ha hb hc; omega))) (2*l)
    exact finish a1 (toZero (downPack (by clear * - hr; omega) (by clear * - p1; omega) (upOne (by clear * - p2; omega)) (downOne (by clear * - hc he p1; omega) (by clear * - ha hb hc hd he p1; omega))))
  have row1 (p0 : a+b ≤ 2*l+h) (p1 : d+e ≤ 2*l+f+g)
      (p2 : a+b+c+d+e ≤ 4*l+h+f+g) : Feasible (w ++ part a b ++ part c d ++ part e f ++ part g (2*l)) := by
    have a0 := pack3 (l:=l) (a:=a) (b:=b) (c:=c) (d:=d) (e:=e) hw ha.1 hb.1 hd.1 he.1 (by clear * - p0; omega) (by clear * - hr; omega) f
    have a1 := one (b:=g) a0 (toDown (downPack (by clear * - hr; omega) (by clear * - p1; omega) (by clear * - p2; omega) (by clear * - hb hc p1; omega))) (2*l)
    exact finish a1 (toZero (downOne (by clear * - hr; omega) (upPack (by clear * - hc hlast; omega) (by clear * - ha hlast; omega) (by clear * - hc hd hf hlast p0; omega))))
  have row2 (p0 : e ≤ c+d+f+g) (p1 : c ≤ a+b+d+e)
      (p2 : a+e ≤ h+b+c+d+f+g) : Feasible (w ++ part a b ++ part c d ++ part e f ++ part g (2*l)) := by
    have a0 := one (b:=a) hw (by clear * - hr; omega) b
    have a1 := one (b:=c) a0 (toDown (downOne (by clear * - hr; omega) (by clear * - ha hb hc; omega))) d
    have a2 := one (b:=e) a1 (toDown (downOne (by clear * - hr; omega) (upOne (by clear * - p1; omega)))) f
    have a3 := one (b:=g) a2 (toDown (downOne (by clear * - hr; omega) (upOne (downOne (by clear * - p0; omega) (by clear * - p2; omega))))) (2*l)
    exact finish a3 (toZero (downOne (by clear * - hr; omega) (upOne (downOne (by clear * - he hlast; omega) (upOne (by clear * - hf hlast p1; omega))))))
  have row3 (p0 : a ≤ l+h) (p1 : c ≤ l+d+e)
      (p2 : a+e ≤ h+b+c+d+f+g) (p3 : a+b+c ≤ 2*l+h+d+e) : Feasible (w ++ part a b ++ part c d ++ part e f ++ part g (2*l)) := by
    have a0 := pack2 (l:=l) (a:=a) (b:=b) (c:=c) hw ha.1 hc.1 (by clear * - p0; omega) (by clear * - hr; omega) d
    have a1 := one (b:=e) a0 (toDown (downPack (by clear * - hr; omega) (by clear * - p1; omega) (by clear * - p3; omega) (by clear * - ha p1; omega))) f
    have a2 := one (b:=g) a1 (toDown (downOne (by clear * - hr; omega) (upPack (by clear * - hb hc hd he hf hg hr; omega) (by clear * - ha hb hc hd he hf hr; omega) (by clear * - p2; omega)))) (2*l)
    exact finish a2 (toZero (downOne (by clear * - hr; omega) (upOne (downPack (by clear * - he hlast; omega) (by clear * - hf hlast p1; omega) (by clear * - hf hlast p3; omega) (by clear * - ha hf hlast p1; omega)))))
  have row4 (p0 : e ≤ l+c+d) (p1 : a+e ≤ l+h+b+c+d)
      (p2 : c+g ≤ 2*l+a+b+d+e+f) (p3 : e+f+g ≤ 4*l+c+d)
      (p4 : a+e+f+g ≤ 4*l+h+b+c+d) : Feasible (w ++ part a b ++ part c d ++ part e f ++ part g (2*l)) := by
    have a0 := one (b:=a) hw (by clear * - hr; omega) b
    have a1 := one (b:=c) a0 (toDown (downOne (by clear * - hr; omega) (by clear * - ha hb hc; omega))) d
    have a2 := pack2 (l:=l) (a:=e) (b:=f) (c:=g) a1 he.1 hg.1 (toUpK (upOne (downOne (by clear * - p0; omega) (by clear * - p1; omega)))) (toDown (downOne (by clear * - hr; omega) (upOne (by clear * - ha hb hc hd he hf hr; omega)))) (2*l)
    exact finish a2 (toZero (downPack (by clear * - hr; omega) (by clear * - hlast; omega) (upOne (downOne (by clear * - p3; omega) (by clear * - p4; omega))) (downOne (by clear * - he hlast; omega) (upOne (by clear * - p2; omega)))))
  rcases le_total (a+e) (h+b+c+d+f+g) with d0|d0
  · rcases le_total (e) (c+d+f+g) with d1|d1
    · rcases le_total (c) (a+b+d+e) with d2|d2
      · exact row2 (by clear * - d1; omega) (by clear * - d2; omega) (by clear * - d0; omega)
      · rcases le_total (a+b+c+d+e) (4*l+h+f+g) with d3|d3
        · exact row1 (by clear * - d2 hc; omega) (by clear * - d2 ha hc hf hg hr; omega) (by clear * - d3; omega)
        · exact row4 (by clear * - d2; omega) (by clear * - d2; omega) (by clear * - d3 hc hf hr; omega) (by clear * - d2 ha hb hd hf hlast hr; omega) (by clear * - d2 hb hf hlast; omega)
    · rcases le_total (c+d+e+f+g) (6*l+a+b) with d2|d2
      · exact row0 (by clear * - d1 ha hb he hg hr; omega) (by clear * - d1 hc he hr; omega) (by clear * - d2; omega)
      · exact row3 (by clear * - d1 d2 he hr; omega) (by clear * - d1; omega) (by clear * - d0; omega) (by clear * - d1 d2 he hr; omega)
  · exact row0 (by clear * - d0 he; omega) (by clear * - d0 ha hb hc hd he hr; omega) (by clear * - d0 hb he hr; omega)

set_option maxHeartbeats 6000000 in
lemma path504 {w : Word} {l h a b c d e f g u v : ℕ}
    (hr : Ratio l h) (ha : Bounds l h a) (hb : Bounds l h b)
    (hc : Bounds l h c) (hd : Bounds l h d) (he : Bounds l h e)
    (hf : Bounds l h f) (hg : Bounds l h g) (hu : Bounds l h u)
    (hv : Bounds l h v)
    (hlast : v ≤ 3*l)
    (hw : Interval w 0 h) :
    Feasible (w ++ part a b ++ part c d ++ part e f ++ part g u ++ part v (2*l)) := by
  unfold Ratio Bounds at *
  have row0 (p0 : f+g ≤ 2*l+u+v) (p1 : c+d ≤ 2*l+a+b)
      (p2 : c+d+e+f+g ≤ 4*l+a+b+u+v) : Feasible (w ++ part a b ++ part c d ++ part e f ++ part g u ++ part v (2*l)) := by
    have a0 := one (b:=a) hw (by clear * - hr; omega) b
    have a1 := pack3 (l:=l) (a:=c) (b:=d) (c:=e) (d:=f) (e:=g) a0 hc.1 hd.1 hf.1 hg.1 (toUpK (upOne (by clear * - p1; omega))) (toDown (downOne (by clear * - hr; omega) (by clear * - ha hb hc; omega))) u
    have a2 := one (b:=v) a1 (toDown (downPack (by clear * - hr; omega) (by clear * - p0; omega) (upOne (by clear * - p2; omega)) (downOne (by clear * - hc he p0; omega) (by clear * - ha hb hc hd he p0; omega)))) (2*l)
    exact finish a2 (toZero (downOne (by clear * - hr; omega) (upPack (by clear * - he hlast; omega) (downOne (by clear * - hc hlast; omega) (by clear * - ha hb hc hd he hf hr hv; omega)) (upOne (by clear * - he hg hlast hu p1; omega)))))
  have row1 (p0 : a+b ≤ 2*l+h) (p1 : d+e ≤ 2*l+f+g)
      (p2 : a+b+g ≤ h+c+d+e+f+u+v) (p3 : a+b+c+d+e ≤ 4*l+h+f+g) : Feasible (w ++ part a b ++ part c d ++ part e f ++ part g u ++ part v (2*l)) := by
    have a0 := pack3 (l:=l) (a:=a) (b:=b) (c:=c) (d:=d) (e:=e) hw ha.1 hb.1 hd.1 he.1 (by clear * - p0; omega) (by clear * - hr; omega) f
    have a1 := one (b:=g) a0 (toDown (downPack (by clear * - hr; omega) (by clear * - p1; omega) (by clear * - p3; omega) (by clear * - ha hb p1; omega))) u
    have a2 := one (b:=v) a1 (toDown (downOne (by clear * - hr; omega) (upPack (by clear * - hc hd he hf hg hr hu; omega) (by clear * - ha hb hc hd he hg hr; omega) (by clear * - p2; omega)))) (2*l)
    exact finish a2 (toZero (downOne (by clear * - hr; omega) (upOne (downPack (by clear * - hg hlast; omega) (by clear * - hlast hu p1; omega) (by clear * - hlast hu p3; omega) (by clear * - hb hc hlast hu p1; omega)))))
  have row2 (p0 : e ≤ l+f+g) (p1 : c ≤ l+a+b)
      (p2 : c+g ≤ a+b+d+e+f+u+v) (p3 : c+d+e ≤ 2*l+a+b+f+g) : Feasible (w ++ part a b ++ part c d ++ part e f ++ part g u ++ part v (2*l)) := by
    have a0 := one (b:=a) hw (by clear * - hr; omega) b
    have a1 := pack2 (l:=l) (a:=c) (b:=d) (c:=e) a0 hc.1 he.1 (toUpK (upOne (by clear * - p1; omega))) (toDown (downOne (by clear * - hr; omega) (by clear * - ha hb hc; omega))) f
    have a2 := one (b:=g) a1 (toDown (downPack (by clear * - hr; omega) (by clear * - p0; omega) (upOne (by clear * - p3; omega)) (downOne (by clear * - hc p0; omega) (by clear * - ha hb hc hd p0; omega)))) u
    have a3 := one (b:=v) a2 (toDown (downOne (by clear * - hr; omega) (upPack (by clear * - hd he hf hg hr hu hv; omega) (downOne (by clear * - hc hd he hf hg hr hu; omega) (by clear * - ha hb hc hd he hf hg hr hu hv; omega)) (upOne (by clear * - p2; omega))))) (2*l)
    exact finish a3 (toZero (downOne (by clear * - hr; omega) (upOne (downPack (by clear * - hg hlast; omega) (by clear * - hlast hu p0; omega) (upOne (by clear * - hlast hu p3; omega)) (downOne (by clear * - hc hd hlast p0; omega) (by clear * - ha hb hc hd hlast hu p0; omega))))))
  have row3 (p0 : g ≤ e+f+u+v) (p1 : e ≤ c+d+f+g)
      (p2 : c ≤ a+b+d+e) (p3 : a+e ≤ h+b+c+d+f+g)
      (p4 : c+g ≤ a+b+d+e+f+u+v) : Feasible (w ++ part a b ++ part c d ++ part e f ++ part g u ++ part v (2*l)) := by
    have a0 := one (b:=a) hw (by clear * - hr; omega) b
    have a1 := one (b:=c) a0 (toDown (downOne (by clear * - hr; omega) (by clear * - ha hb hc; omega))) d
    have a2 := one (b:=e) a1 (toDown (downOne (by clear * - hr; omega) (upOne (by clear * - p2; omega)))) f
    have a3 := one (b:=g) a2 (toDown (downOne (by clear * - hr; omega) (upOne (downOne (by clear * - p1; omega) (by clear * - p3; omega))))) u
    have a4 := one (b:=v) a3 (toDown (downOne (by clear * - hr; omega) (upOne (downOne (by clear * - p0; omega) (upOne (by clear * - p4; omega)))))) (2*l)
    exact finish a4 (toZero (downOne (by clear * - hr; omega) (upOne (downOne (by clear * - hg hlast; omega) (upOne (downOne (by clear * - hlast hu p1; omega) (by clear * - hlast hu p3; omega)))))))
  have row4 (p0 : e+f ≤ 2*l+c+d) (p1 : u+v ≤ 4*l)
      (p2 : a+e+f ≤ 2*l+h+b+c+d) (p3 : c+u+v ≤ 2*l+a+b+d+e+f+g)
      (p4 : e+f+g+u+v ≤ 6*l+c+d) (p5 : a+e+f+g+u+v ≤ 6*l+h+b+c+d) : Feasible (w ++ part a b ++ part c d ++ part e f ++ part g u ++ part v (2*l)) := by
    have a0 := one (b:=a) hw (by clear * - hr; omega) b
    have a1 := one (b:=c) a0 (toDown (downOne (by clear * - hr; omega) (by clear * - ha hb hc; omega))) d
    have a2 := pack3 (l:=l) (a:=e) (b:=f) (c:=g) (d:=u) (e:=v) a1 he.1 hf.1 hu.1 hv.1 (toUpK (upOne (downOne (by clear * - p0; omega) (by clear * - p2; omega)))) (toDown (downOne (by clear * - hr; omega) (upOne (by clear * - ha hb hc hd he hf hr; omega)))) (2*l)
    exact finish a2 (toZero (downPack (by clear * - hr; omega) (by clear * - p1; omega) (upOne (downOne (by clear * - p4; omega) (by clear * - p5; omega))) (downOne (by clear * - he hg p1; omega) (upOne (by clear * - p3; omega)))))
  have row5 (p0 : g ≤ l+u+v) (p1 : e ≤ l+c+d)
      (p2 : a+e ≤ l+h+b+c+d) (p3 : c+g ≤ a+b+d+e+f+u+v)
      (p4 : e+f+g ≤ 2*l+c+d+u+v) (p5 : a+e+f+g ≤ 2*l+h+b+c+d+u+v) : Feasible (w ++ part a b ++ part c d ++ part e f ++ part g u ++ part v (2*l)) := by
    have a0 := one (b:=a) hw (by clear * - hr; omega) b
    have a1 := one (b:=c) a0 (toDown (downOne (by clear * - hr; omega) (by clear * - ha hb hc; omega))) d
    have a2 := pack2 (l:=l) (a:=e) (b:=f) (c:=g) a1 he.1 hg.1 (toUpK (upOne (downOne (by clear * - p1; omega) (by clear * - p2; omega)))) (toDown (downOne (by clear * - hr; omega) (upOne (by clear * - ha hb hc hd he hf hr; omega)))) u
    have a3 := one (b:=v) a2 (toDown (downPack (by clear * - hr; omega) (by clear * - p0; omega) (upOne (downOne (by clear * - p4; omega) (by clear * - p5; omega))) (downOne (by clear * - he p0; omega) (upOne (by clear * - p3; omega))))) (2*l)
    exact finish a3 (toZero (downOne (by clear * - hr; omega) (upPack (by clear * - hf hlast; omega) (downOne (by clear * - he hlast; omega) (upOne (by clear * - ha hb hc hd he hf hg hr hu hv; omega))) (upOne (downOne (by clear * - hf hg hlast p1; omega) (by clear * - ha hb hf hg hlast hu p1; omega))))))
  have row6 (p0 : a ≤ l+h) (p1 : c ≤ l+d+e)
      (p2 : g ≤ e+f+u+v) (p3 : a+e ≤ h+b+c+d+f+g)
      (p4 : c+g ≤ l+d+e+f+u+v) (p5 : a+b+c ≤ 2*l+h+d+e)
      (p6 : a+b+c+g ≤ 2*l+h+d+e+f+u+v) : Feasible (w ++ part a b ++ part c d ++ part e f ++ part g u ++ part v (2*l)) := by
    have a0 := pack2 (l:=l) (a:=a) (b:=b) (c:=c) hw ha.1 hc.1 (by clear * - p0; omega) (by clear * - hr; omega) d
    have a1 := one (b:=e) a0 (toDown (downPack (by clear * - hr; omega) (by clear * - p1; omega) (by clear * - p5; omega) (by clear * - ha p1; omega))) f
    have a2 := one (b:=g) a1 (toDown (downOne (by clear * - hr; omega) (upPack (by clear * - hb hc hd he hf hg hr; omega) (by clear * - ha hb hc hd he hf hr; omega) (by clear * - p3; omega)))) u
    have a3 := one (b:=v) a2 (toDown (downOne (by clear * - hr; omega) (upOne (downPack (by clear * - p2; omega) (by clear * - p4; omega) (by clear * - p6; omega) (by clear * - ha p4; omega))))) (2*l)
    exact finish a3 (toZero (downOne (by clear * - hr; omega) (upOne (downOne (by clear * - hg hlast; omega) (upPack (by clear * - hb hc hd he hf hg hlast hr hu; omega) (by clear * - ha hb hc hd he hf hg hr hu hv; omega) (by clear * - hlast hu p3; omega))))))
  rcases le_total (f+g) (2*l+u+v) with d0|d0
  · rcases le_total (c+d) (2*l+a+b) with d1|d1
    · rcases le_total (c+d+e+f+g) (4*l+a+b+u+v) with d2|d2
      · exact row0 (by clear * - d0; omega) (by clear * - d1; omega) (by clear * - d2; omega)
      · rcases le_total (e) (c+d+f+g) with d3|d3
        · exact row3 (by clear * - d0 hf; omega) (by clear * - d3; omega) (by clear * - d1 hd; omega) (by clear * - d2 hb he hr hv; omega) (by clear * - d0 d1 hd hf; omega)
        · exact row6 (by clear * - d2 d3 hb he hr hv; omega) (by clear * - d3; omega) (by clear * - d3; omega) (by clear * - d2 hb he hr hv; omega) (by clear * - d3; omega) (by clear * - d2 d3 he hr hv; omega) (by clear * - d3 ha hb hd hf hr hv; omega)
    · rcases le_total (c) (a+b+d+e) with d2|d2
      · exact row3 (by clear * - d0 hf; omega) (by clear * - d1 ha hb he hf hr; omega) (by clear * - d2; omega) (by clear * - d1 he; omega) (by clear * - d0 d2 hf; omega)
      · rcases le_total (c+g) (a+b+d+e+f+u+v) with d3|d3
        · exact row5 (by clear * - d0 hf; omega) (by clear * - d2; omega) (by clear * - d2; omega) (by clear * - d3; omega) (by clear * - d0 d2; omega) (by clear * - d0 d2; omega)
        · exact row1 (by clear * - d2 hc; omega) (by clear * - d2 ha hb hc hf hr; omega) (by clear * - d1 hg; omega) (by clear * - d3 hc hf hr hu; omega)
  · rcases le_total (c+g) (a+b+d+e+f+u+v) with d1|d1
    · rcases le_total (c) (a+b+d+e) with d2|d2
      · rcases le_total (g) (e+f+u+v) with d3|d3
        · exact row3 (by clear * - d3; omega) (by clear * - d0 hc hd he hr hu; omega) (by clear * - d2; omega) (by clear * - d0 ha hb hc hd he hr hu hv; omega) (by clear * - d1; omega)
        · rcases le_total (c) (l+a+b) with d4|d4
          · exact row2 (by clear * - d3; omega) (by clear * - d4; omega) (by clear * - d1; omega) (by clear * - d3 d4 hd hf hr hu hv; omega)
          · exact row4 (by clear * - d3 hc hd hg hr hv; omega) (by clear * - d3 he hg hr; omega) (by clear * - d3 ha hb hc hd hg hr hu hv; omega) (by clear * - d0 d2; omega) (by clear * - d3 d4 hb hd hg hr; omega) (by clear * - d3 d4 hg hr; omega)
      · exact row1 (by clear * - d2 hc; omega) (by clear * - d0 d2 hc hr hu; omega) (by clear * - d2 hf hg hv; omega) (by clear * - d0 d2 hc hr hv; omega)
    · exact row1 (by clear * - d1 hc hd he hf hg hr hu hv; omega) (by clear * - d1 ha hb hc hr hv; omega) (by clear * - d1 hd he hg hr hu hv; omega) (by clear * - d1 hc hf hr hv; omega)

end HalfZero.Nine

namespace HalfZero.Nine
open Four

set_option maxHeartbeats 6000000 in
lemma path510 {w : Word} {l h a b c d e f g u v y i : ℕ}
    (hr : Ratio l h) (ha : Bounds l h a) (hb : Bounds l h b)
    (hc : Bounds l h c) (hd : Bounds l h d) (he : Bounds l h e)
    (hf : Bounds l h f) (hg : Bounds l h g) (hu : Bounds l h u)
    (_hv : Bounds l h v) (_hy : Bounds l h y) (hi : i ≤ l)
    (hw : Interval w i (i+h+l)) :
    Strong l h (w ++ part a b) ∨
    Strong l h (w ++ part a b ++ part c d) ∨
    Strong l h (w ++ part a b ++ part c d ++ part e f) ∨
    Strong l h (w ++ part a b ++ part c d ++ part e f ++ part g u) ∨
    Strong l h (w ++ part a b ++ part c d ++ part e f ++ part g u ++ part v y) := by
  unfold Ratio Bounds at *
  have row0 (p0 : h+i ≤ a+b) : Strong l h (w ++ part a b) := by
    have a0 := one (b:=a) hw (by clear * - ha hi; omega) b
    exact first a0 (toZero (downOne (by clear * - hr; omega) (by clear * - ha hb; omega))) (toUp (upOne (by clear * - p0; omega)))
  have row1 (p0 : h ≤ c+d) (p1 : i+c ≤ a+b+d) : Strong l h (w ++ part a b ++ part c d) := by
    have a0 := one (b:=a) hw (by clear * - ha hi; omega) b
    have a1 := one (b:=c) a0 (toDown (downOne (by clear * - hr; omega) (by clear * - ha hb; omega))) d
    exact first a1 (toZero (downOne (by clear * - hr; omega) (upOne (by clear * - p1; omega)))) (toUp (upOne (downOne (by clear * - p0; omega) (by clear * - ha hb p0; omega))))
  have row2 (p0 : c ≤ l+d) (p1 : a ≤ l+i+b+c+d)
      (p2 : a+b+c ≤ 3*l+h+i+d) : Strong l h (w ++ part a b ++ part c d) := by
    have a0 := pack2 (l:=l) (a:=a) (b:=b) (c:=c) hw ha.1 hc.1 (by clear * - ha; omega) (by clear * - ha hi; omega) d
    exact first a0 (toZero (downPack (by clear * - hr; omega) (by clear * - p0; omega) (by clear * - p2; omega) (by clear * - ha hb hi p0; omega))) (toUp (upPack (by clear * - hb hc hd hr; omega) (by clear * - ha hb hc hd hi hr; omega) (by clear * - p1; omega)))
  have row3 (p0 : d+e ≤ 2*l+f) (p1 : a+b ≤ 3*l+h+i)
      (p2 : a+b ≤ l+i+c+d+e+f) (p3 : a+b+c+d+e ≤ 5*l+h+i+f) : Strong l h (w ++ part a b ++ part c d ++ part e f) := by
    have a0 := pack3 (l:=l) (a:=a) (b:=b) (c:=c) (d:=d) (e:=e) hw ha.1 hb.1 hd.1 he.1 (by clear * - p1; omega) (by clear * - ha hi; omega) f
    exact first a0 (toZero (downPack (by clear * - hr; omega) (by clear * - p0; omega) (by clear * - p3; omega) (by clear * - ha hb hc hi p0; omega))) (toUp (upPack (by clear * - hc hd he hr; omega) (by clear * - ha hb hc hd hi hr; omega) (by clear * - p2; omega)))
  have row4 (p0 : l+h ≤ e+f) (p1 : e ≤ l+c+d+f)
      (p2 : i+c ≤ a+b+d+e) (p3 : l+h+i+c ≤ a+b+d+e+f) : Strong l h (w ++ part a b ++ part c d ++ part e f) := by
    have a0 := one (b:=a) hw (by clear * - ha hi; omega) b
    have a1 := one (b:=c) a0 (toDown (downOne (by clear * - hr; omega) (by clear * - ha hb; omega))) d
    have a2 := one (b:=e) a1 (toDown (downOne (by clear * - hr; omega) (upOne (by clear * - p2; omega)))) f
    exact second a2 (toDown (downOne (by clear * - hr; omega) (upOne (downOne (by clear * - p1; omega) (by clear * - ha hb p1; omega))))) (toBothL (bothOne (downOne (by clear * - p0; omega) (upOne (by clear * - p3; omega))) (bothOne (downOne (by clear * - hc hd hf hr; omega) (by clear * - ha hb hc hd hf hr; omega)) (bothOne (by clear * - ha hd hf hi hr; omega) (by clear * - hr; omega)))))
  have row5 (p0 : h ≤ g+u) (p1 : g ≤ e+f+u)
      (p2 : e ≤ c+d+f+g) (p3 : i+c ≤ a+b+d+e)
      (p4 : h+e ≤ c+d+f+g+u) (p5 : i+c+g ≤ a+b+d+e+f+u) : Strong l h (w ++ part a b ++ part c d ++ part e f ++ part g u) := by
    have a0 := one (b:=a) hw (by clear * - ha hi; omega) b
    have a1 := one (b:=c) a0 (toDown (downOne (by clear * - hr; omega) (by clear * - ha hb; omega))) d
    have a2 := one (b:=e) a1 (toDown (downOne (by clear * - hr; omega) (upOne (by clear * - p3; omega)))) f
    have a3 := one (b:=g) a2 (toDown (downOne (by clear * - hr; omega) (upOne (downOne (by clear * - p2; omega) (by clear * - ha hb p2; omega))))) u
    exact first a3 (toZero (downOne (by clear * - hr; omega) (upOne (downOne (by clear * - p1; omega) (upOne (by clear * - p5; omega)))))) (toUp (upOne (downOne (by clear * - p0; omega) (upOne (downOne (by clear * - p4; omega) (by clear * - ha hb p4; omega))))))
  have row6 (p0 : h ≤ g+u) (p1 : d+e ≤ 2*l+f+g)
      (p2 : a+b ≤ 3*l+h+i) (p3 : h+d+e ≤ 2*l+f+g+u)
      (p4 : a+b+g ≤ l+h+i+c+d+e+f+u) (p5 : a+b+c+d+e ≤ 5*l+i+f+g+u)
      (p6 : a+b+c+d+e ≤ 5*l+h+i+f+g) : Strong l h (w ++ part a b ++ part c d ++ part e f ++ part g u) := by
    have a0 := pack3 (l:=l) (a:=a) (b:=b) (c:=c) (d:=d) (e:=e) hw ha.1 hb.1 hd.1 he.1 (by clear * - p2; omega) (by clear * - ha hi; omega) f
    have a1 := one (b:=g) a0 (toDown (downPack (by clear * - hr; omega) (by clear * - p1; omega) (by clear * - p6; omega) (by clear * - ha hb hc hi p1; omega))) u
    exact first a1 (toZero (downOne (by clear * - hr; omega) (upPack (by clear * - hc hd he hf hg hr hu; omega) (by clear * - ha hb hc hd he hf hg hi hr; omega) (by clear * - p4; omega)))) (toUp (upOne (downPack (by clear * - p0; omega) (by clear * - p3; omega) (by clear * - p5; omega) (by clear * - ha hb hc hi p3; omega))))
  have row7 (p0 : g ≤ l+u) (p1 : e ≤ l+c+d)
      (p2 : h+e ≤ c+d+f+g+u) (p3 : i+c ≤ a+b+d+e+f)
      (p4 : e+f+g ≤ 2*l+c+d+u) (p5 : i+c+g ≤ a+b+d+e+f+u)
      (p6 : h+i+c ≤ a+b+d+e+f+g+u) : Strong l h (w ++ part a b ++ part c d ++ part e f ++ part g u) := by
    have a0 := one (b:=a) hw (by clear * - ha hi; omega) b
    have a1 := one (b:=c) a0 (toDown (downOne (by clear * - hr; omega) (by clear * - ha hb; omega))) d
    have a2 := pack2 (l:=l) (a:=e) (b:=f) (c:=g) a1 he.1 hg.1 (toUpK (upOne (downOne (by clear * - p1; omega) (by clear * - ha hb p1; omega)))) (toDown (downOne (by clear * - hr; omega) (upOne (by clear * - p3; omega)))) u
    exact first a2 (toZero (downPack (by clear * - hr; omega) (by clear * - p0; omega) (upOne (downOne (by clear * - p4; omega) (by clear * - ha hb p4; omega))) (downOne (by clear * - he p0; omega) (upOne (by clear * - p5; omega))))) (toUp (upPack (by clear * - hf hg hr hu; omega) (downOne (by clear * - he hf hg hr; omega) (upOne (by clear * - p6; omega))) (upOne (downOne (by clear * - p2; omega) (by clear * - ha hb p2; omega)))))
  rcases le_total (h+i) (a+b) with d0|d0
  · exact Or.inl (row0 (by clear * - d0; omega))
  · rcases le_total (h) (c+d) with d1|d1
    · rcases le_total (i+c) (a+b+d) with d2|d2
      · exact Or.inr (Or.inl (row1 (by clear * - d1; omega) (by clear * - d2; omega)))
      · rcases le_total (d+e) (2*l+f) with d3|d3
        · rcases le_total (a+b+c+d+e) (5*l+h+i+f) with d4|d4
          · exact Or.inr (Or.inr (Or.inl (row3 (by clear * - d3; omega) (by clear * - d0; omega) (by clear * - d2; omega) (by clear * - d4; omega))))
          · rcases le_total (l+h+i+c) (a+b+d+e+f) with d5|d5
            · exact Or.inr (Or.inr (Or.inl (row4 (by clear * - d2 d5; omega) (by clear * - d3 hc; omega) (by clear * - d4 d5 hc; omega) (by clear * - d5; omega))))
            · rcases le_total (g) (l+u) with d6|d6
              · rcases le_total (i+c+g) (a+b+d+e+f+u) with d7|d7
                · exact Or.inr (Or.inr (Or.inr (Or.inl (row7 (by clear * - d6; omega) (by clear * - d2 d3 d4 hd he hr; omega) (by clear * - d2 d3 ha hb hd hg hi hr; omega) (by clear * - d4 hc hf hr; omega) (by clear * - d5 d6 ha hb hd hi hr; omega) (by clear * - d7; omega) (by clear * - d4 hc hf hg hr hu; omega)))))
                · exact Or.inr (Or.inr (Or.inr (Or.inl (row6 (by clear * - d4 d7 hc hf hr hu; omega) (by clear * - d3; omega) (by clear * - d0; omega) (by clear * - d7 ha hb hc hf hi hr hu; omega) (by clear * - d0 d6; omega) (by clear * - d7 hc hf hr hu; omega) (by clear * - d7 hc hf hr; omega)))))
              · rcases le_total (a+b+c+d+e) (5*l+i+f+g+u) with d7|d7
                · exact Or.inr (Or.inr (Or.inr (Or.inl (row6 (by clear * - d4 d7; omega) (by clear * - d3; omega) (by clear * - d0; omega) (by clear * - d3 d6 hr hu; omega) (by clear * - d0 hc hd hf hg hr hu; omega) (by clear * - d7; omega) (by clear * - d0 d3 d6 hc hr hu; omega)))))
                · exact Or.inr (Or.inr (Or.inr (Or.inl (row5 (by clear * - d6 hr hu; omega) (by clear * - d2 d7 hc hf hr hu; omega) (by clear * - d1 he hf hg; omega) (by clear * - d6 d7 hc hf hr hu; omega) (by clear * - d2 d3 ha hd hg hi hr hu; omega) (by clear * - d7 hc hf hr hu; omega)))))
        · rcases le_total (l+h+i+c) (a+b+d+e+f) with d4|d4
          · exact Or.inr (Or.inr (Or.inl (row4 (by clear * - d2 d4; omega) (by clear * - d1 he hf; omega) (by clear * - d3 d4 hc hi; omega) (by clear * - d4; omega))))
          · rcases le_total (i+c+g) (a+b+d+e+f+u) with d5|d5
            · rcases le_total (g) (l+u) with d6|d6
              · exact Or.inr (Or.inr (Or.inr (Or.inl (row7 (by clear * - d6; omega) (by clear * - d4 ha hd hf hi hr; omega) (by clear * - d4 hb hd hf hg hi hr hu; omega) (by clear * - d3 ha hb hc hf hi hr; omega) (by clear * - d4 d6 ha hb hd hi hr; omega) (by clear * - d5; omega) (by clear * - d3 ha hb hc hf hg hi hr hu; omega)))))
              · rcases le_total (i+c) (a+b+d+e) with d7|d7
                · exact Or.inr (Or.inr (Or.inr (Or.inl (row5 (by clear * - d6 hr hu; omega) (by clear * - d2 d5; omega) (by clear * - d1 he hf hg; omega) (by clear * - d7; omega) (by clear * - d4 ha hb hd hf hi hr hu; omega) (by clear * - d5; omega)))))
                · exact Or.inr (Or.inr (Or.inr (Or.inl (row6 (by clear * - d6 hr hu; omega) (by clear * - d6 d7 ha hc hf hi hr hu; omega) (by clear * - d0; omega) (by clear * - d6 d7 ha hb hc hf hi hr hu; omega) (by clear * - d0 hc hd he hg hr hu; omega) (by clear * - d6 d7 hc hf hr hu; omega) (by clear * - d6 d7 hc hr hu; omega)))))
            · exact Or.inr (Or.inr (Or.inr (Or.inl (row6 (by clear * - d3 d5 ha hb hc hf hi hr hu; omega) (by clear * - d5 ha hb hc hf hi hr; omega) (by clear * - d0; omega) (by clear * - d5 ha hb hc hf hi hr hu; omega) (by clear * - d0 hc he hf hg hr hu; omega) (by clear * - d5 hc hf hr hu; omega) (by clear * - d5 hc hf hr; omega)))))
    · exact Or.inr (Or.inl (row2 (by clear * - d1 hd hr; omega) (by clear * - d0 hb hr; omega) (by clear * - d0 d1 hr; omega)))

set_option maxHeartbeats 6000000 in
lemma path114 {w : Word} {l h a i : ℕ}
    (_hr : Ratio l h) (ha : Bounds l h a)
    (_hlast : a ≤ 3*l) (hi : i ≤ l)
    (hw : Interval w i (i+h+l)) :
    Feasible (w ++ part a (2*l)) := by
  unfold Ratio Bounds at *
  have row0 : Feasible (w ++ part a (2*l)) := by
    have a0 := one (b:=a) hw (by clear * - ha hi; omega) (2*l)
    exact finish a0 (toZero (downOne (by clear * - _hr; omega) (by clear * - ha; omega)))
  exact row0

set_option maxHeartbeats 6000000 in
lemma path214 {w : Word} {l h a b c i : ℕ}
    (_hr : Ratio l h) (ha : Bounds l h a) (hb : Bounds l h b)
    (_hc : Bounds l h c)
    (hlast : c ≤ 3*l) (hi : i ≤ l)
    (hw : Interval w i (i+h+l)) :
    Feasible (w ++ part a b ++ part c (2*l)) := by
  unfold Ratio Bounds at *
  have row0 : Feasible (w ++ part a b ++ part c (2*l)) := by
    have a0 := one (b:=a) hw (by clear * - ha hi; omega) b
    have a1 := one (b:=c) a0 (toDown (downOne (by clear * - _hr; omega) (by clear * - ha hb; omega))) (2*l)
    exact finish a1 (toZero (downOne (by clear * - _hr; omega) (upOne (by clear * - ha hb hi hlast; omega))))
  exact row0

set_option maxHeartbeats 6000000 in
lemma path311 {w : Word} {l h a b c d e i : ℕ}
    (hr : Ratio l h) (ha : Bounds l h a) (hb : Bounds l h b)
    (hc : Bounds l h c) (hd : Bounds l h d) (he : Bounds l h e)
    (hlast : e ≤ 3*l) (_hguard : h ≤ e+l) (hi : i ≤ l)
    (hw : Interval w i (i+h+l)) :
    Feasible (w ++ part a b ++ part c d ++ part e (2*l)) := by
  unfold Ratio Bounds at *
  have row0 (p0 : i+c ≤ a+b+d+e) : Feasible (w ++ part a b ++ part c d ++ part e (2*l)) := by
    have a0 := one (b:=a) hw (by clear * - ha hi; omega) b
    have a1 := one (b:=c) a0 (toDown (downOne (by clear * - hr; omega) (by clear * - ha hb; omega))) d
    have a2 := one (b:=e) a1 (toDown (downOne (by clear * - hr; omega) (upOne (by clear * - p0; omega)))) (2*l)
    exact finish a2 (toZero (downOne (by clear * - hr; omega) (upOne (downOne (by clear * - hc hlast; omega) (by clear * - ha hc hd hlast; omega)))))
  have row1 (p0 : d+e ≤ 4*l) (p1 : a+b ≤ 3*l+h+i)
      (p2 : a+b+c+d+e ≤ 7*l+h+i) : Feasible (w ++ part a b ++ part c d ++ part e (2*l)) := by
    have a0 := pack3 (l:=l) (a:=a) (b:=b) (c:=c) (d:=d) (e:=e) hw ha.1 hb.1 hd.1 he.1 (by clear * - p1; omega) (by clear * - ha hi; omega) (2*l)
    exact finish a0 (toZero (downPack (by clear * - hr; omega) (by clear * - p0; omega) (by clear * - p2; omega) (by clear * - ha hb hc hi p0; omega)))
  rcases le_total (i+c) (a+b+d+e) with d0|d0
  · exact row0 (by clear * - d0; omega)
  · exact row1 (by clear * - d0 ha hb hc hi hr; omega) (by clear * - d0 hc; omega) (by clear * - d0 hc hr; omega)

set_option maxHeartbeats 6000000 in
lemma path312 {w : Word} {l h a b c d e i : ℕ}
    (hr : Ratio l h) (ha : Bounds l h a) (hb : Bounds l h b)
    (hc : Bounds l h c) (hd : Bounds l h d) (he : Bounds l h e)
    (hlast : e ≤ 3*l) (_hguard : h ≤ e+d) (hi : i ≤ l)
    (hw : Interval w i (i+h+l)) :
    Feasible (w ++ part a b ++ part c d ++ part e (2*l)) := by
  unfold Ratio Bounds at *
  have row0 (p0 : i+c ≤ a+b+d+e) : Feasible (w ++ part a b ++ part c d ++ part e (2*l)) := by
    have a0 := one (b:=a) hw (by clear * - ha hi; omega) b
    have a1 := one (b:=c) a0 (toDown (downOne (by clear * - hr; omega) (by clear * - ha hb; omega))) d
    have a2 := one (b:=e) a1 (toDown (downOne (by clear * - hr; omega) (upOne (by clear * - p0; omega)))) (2*l)
    exact finish a2 (toZero (downOne (by clear * - hr; omega) (upOne (downOne (by clear * - hc hlast; omega) (by clear * - ha hb hc hlast; omega)))))
  have row1 (p0 : d+e ≤ 4*l) (p1 : a+b ≤ 3*l+h+i)
      (p2 : a+b+c+d+e ≤ 7*l+h+i) : Feasible (w ++ part a b ++ part c d ++ part e (2*l)) := by
    have a0 := pack3 (l:=l) (a:=a) (b:=b) (c:=c) (d:=d) (e:=e) hw ha.1 hb.1 hd.1 he.1 (by clear * - p1; omega) (by clear * - ha hi; omega) (2*l)
    exact finish a0 (toZero (downPack (by clear * - hr; omega) (by clear * - p0; omega) (by clear * - p2; omega) (by clear * - ha hb hc hi p0; omega)))
  rcases le_total (i+c) (a+b+d+e) with d0|d0
  · exact row0 (by clear * - d0; omega)
  · exact row1 (by clear * - d0 ha hb hc hi hr; omega) (by clear * - d0 hc; omega) (by clear * - d0 hc hr; omega)

set_option maxHeartbeats 6000000 in
lemma path313 {w : Word} {l h a b c d e i : ℕ}
    (hr : Ratio l h) (ha : Bounds l h a) (hb : Bounds l h b)
    (hc : Bounds l h c) (hd : Bounds l h d) (he : Bounds l h e)
    (hlast : e ≤ 3*l) (hguard : c ≤ 4*l) (hi : i ≤ l)
    (hw : Interval w i (i+h+l)) :
    Feasible (w ++ part a b ++ part c d ++ part e (2*l)) := by
  unfold Ratio Bounds at *
  have row0 (p0 : i+c ≤ a+b+d+e) : Feasible (w ++ part a b ++ part c d ++ part e (2*l)) := by
    have a0 := one (b:=a) hw (by clear * - ha hi; omega) b
    have a1 := one (b:=c) a0 (toDown (downOne (by clear * - hr; omega) (by clear * - ha hb; omega))) d
    have a2 := one (b:=e) a1 (toDown (downOne (by clear * - hr; omega) (upOne (by clear * - p0; omega)))) (2*l)
    exact finish a2 (toZero (downOne (by clear * - hr; omega) (upOne (downOne (by clear * - hc hlast; omega) (by clear * - ha hc hd hlast; omega)))))
  have row1 (p0 : d+e ≤ 4*l) (p1 : a+b ≤ 3*l+h+i)
      (p2 : a+b+c+d+e ≤ 7*l+h+i) : Feasible (w ++ part a b ++ part c d ++ part e (2*l)) := by
    have a0 := pack3 (l:=l) (a:=a) (b:=b) (c:=c) (d:=d) (e:=e) hw ha.1 hb.1 hd.1 he.1 (by clear * - p1; omega) (by clear * - ha hi; omega) (2*l)
    exact finish a0 (toZero (downPack (by clear * - hr; omega) (by clear * - p0; omega) (by clear * - p2; omega) (by clear * - ha hb hc hi p0; omega)))
  rcases le_total (i+c) (a+b+d+e) with d0|d0
  · exact row0 (by clear * - d0; omega)
  · exact row1 (by clear * - d0 ha hb hc hi hr; omega) (by clear * - d0 hc; omega) (by clear * - d0 hguard hr; omega)

set_option maxHeartbeats 6000000 in
lemma path414 {w : Word} {l h a b c d e f g i : ℕ}
    (hr : Ratio l h) (ha : Bounds l h a) (hb : Bounds l h b)
    (hc : Bounds l h c) (hd : Bounds l h d) (he : Bounds l h e)
    (hf : Bounds l h f) (hg : Bounds l h g)
    (hlast : g ≤ 3*l) (hi : i ≤ l)
    (hw : Interval w i (i+h+l)) :
    Feasible (w ++ part a b ++ part c d ++ part e f ++ part g (2*l)) := by
  unfold Ratio Bounds at *
  have row0 (p0 : e ≤ c+d+f+g) (p1 : i+c ≤ a+b+d+e) : Feasible (w ++ part a b ++ part c d ++ part e f ++ part g (2*l)) := by
    have a0 := one (b:=a) hw (by clear * - ha hi; omega) b
    have a1 := one (b:=c) a0 (toDown (downOne (by clear * - hr; omega) (by clear * - ha hb; omega))) d
    have a2 := one (b:=e) a1 (toDown (downOne (by clear * - hr; omega) (upOne (by clear * - p1; omega)))) f
    have a3 := one (b:=g) a2 (toDown (downOne (by clear * - hr; omega) (upOne (downOne (by clear * - p0; omega) (by clear * - ha hb p0; omega))))) (2*l)
    exact finish a3 (toZero (downOne (by clear * - hr; omega) (upOne (downOne (by clear * - he hlast; omega) (upOne (by clear * - hf hlast p1; omega))))))
  have row1 (p0 : f+g ≤ 4*l) (p1 : i+c+d ≤ 2*l+a+b)
      (p2 : i+c+d+e+f+g ≤ 6*l+a+b) : Feasible (w ++ part a b ++ part c d ++ part e f ++ part g (2*l)) := by
    have a0 := one (b:=a) hw (by clear * - ha hi; omega) b
    have a1 := pack3 (l:=l) (a:=c) (b:=d) (c:=e) (d:=f) (e:=g) a0 hc.1 hd.1 hf.1 hg.1 (toUpK (upOne (by clear * - p1; omega))) (toDown (downOne (by clear * - hr; omega) (by clear * - ha hb; omega))) (2*l)
    exact finish a1 (toZero (downPack (by clear * - hr; omega) (by clear * - p0; omega) (upOne (by clear * - p2; omega)) (downOne (by clear * - hc hd p0; omega) (by clear * - ha hb hc hd p0; omega))))
  have row2 (p0 : d+e ≤ 2*l+f+g) (p1 : a+b ≤ 3*l+h+i)
      (p2 : a+b+c+d+e ≤ 5*l+h+i+f+g) : Feasible (w ++ part a b ++ part c d ++ part e f ++ part g (2*l)) := by
    have a0 := pack3 (l:=l) (a:=a) (b:=b) (c:=c) (d:=d) (e:=e) hw ha.1 hb.1 hd.1 he.1 (by clear * - p1; omega) (by clear * - ha hi; omega) f
    have a1 := one (b:=g) a0 (toDown (downPack (by clear * - hr; omega) (by clear * - p0; omega) (by clear * - p2; omega) (by clear * - ha hb hc hi p0; omega))) (2*l)
    exact finish a1 (toZero (downOne (by clear * - hr; omega) (upPack (by clear * - hc hlast; omega) (by clear * - ha hb hc hd hg hi hr; omega) (by clear * - hd he hf hlast p1; omega))))
  have row3 (p0 : c ≤ l+d+e) (p1 : a+e ≤ l+h+i+b+c+d+f+g)
      (p2 : a+b+c ≤ 3*l+h+i+d+e) : Feasible (w ++ part a b ++ part c d ++ part e f ++ part g (2*l)) := by
    have a0 := pack2 (l:=l) (a:=a) (b:=b) (c:=c) hw ha.1 hc.1 (by clear * - ha; omega) (by clear * - ha hi; omega) d
    have a1 := one (b:=e) a0 (toDown (downPack (by clear * - hr; omega) (by clear * - p0; omega) (by clear * - p2; omega) (by clear * - ha hb hi p0; omega))) f
    have a2 := one (b:=g) a1 (toDown (downOne (by clear * - hr; omega) (upPack (by clear * - hb hc hd he hf hg hr; omega) (by clear * - ha hb hc hd he hf hg hi hr; omega) (by clear * - p1; omega)))) (2*l)
    exact finish a2 (toZero (downOne (by clear * - hr; omega) (upOne (downPack (by clear * - he hlast; omega) (by clear * - hf hlast p0; omega) (by clear * - hf hlast p2; omega) (by clear * - ha hb hf hi hlast p0; omega)))))
  rcases le_total (i+c) (a+b+d+e) with d0|d0
  · rcases le_total (e) (c+d+f+g) with d1|d1
    · exact row0 (by clear * - d1; omega) (by clear * - d0; omega)
    · rcases le_total (i+c+d+e+f+g) (6*l+a+b) with d2|d2
      · exact row1 (by clear * - d1 hc he hr; omega) (by clear * - d1 ha hb he hf hg hi hr; omega) (by clear * - d2; omega)
      · exact row3 (by clear * - d1; omega) (by clear * - d2 he hr; omega) (by clear * - d1 ha hb hd hf hg hr; omega)
  · exact row2 (by clear * - d0 ha hb hc hf hg hi hr; omega) (by clear * - d0 hc; omega) (by clear * - d0 hc hf hg hr; omega)

set_option maxHeartbeats 6000000 in
lemma path514 {w : Word} {l h a b c d e f g u v i : ℕ}
    (hr : Ratio l h) (ha : Bounds l h a) (hb : Bounds l h b)
    (hc : Bounds l h c) (hd : Bounds l h d) (he : Bounds l h e)
    (hf : Bounds l h f) (hg : Bounds l h g) (hu : Bounds l h u)
    (hv : Bounds l h v)
    (hlast : v ≤ 3*l) (hi : i ≤ l)
    (hw : Interval w i (i+h+l)) :
    Feasible (w ++ part a b ++ part c d ++ part e f ++ part g u ++ part v (2*l)) := by
  unfold Ratio Bounds at *
  have row0 (p0 : f+g ≤ 2*l+u+v) (p1 : i+c+d ≤ 2*l+a+b)
      (p2 : i+c+d+e+f+g ≤ 4*l+a+b+u+v) : Feasible (w ++ part a b ++ part c d ++ part e f ++ part g u ++ part v (2*l)) := by
    have a0 := one (b:=a) hw (by clear * - ha hi; omega) b
    have a1 := pack3 (l:=l) (a:=c) (b:=d) (c:=e) (d:=f) (e:=g) a0 hc.1 hd.1 hf.1 hg.1 (toUpK (upOne (by clear * - p1; omega))) (toDown (downOne (by clear * - hr; omega) (by clear * - ha hb; omega))) u
    have a2 := one (b:=v) a1 (toDown (downPack (by clear * - hr; omega) (by clear * - p0; omega) (upOne (by clear * - p2; omega)) (downOne (by clear * - hd he p0; omega) (by clear * - ha hb hc hd p0; omega)))) (2*l)
    exact finish a2 (toZero (downOne (by clear * - hr; omega) (upPack (by clear * - he hlast; omega) (downOne (by clear * - hc hlast; omega) (by clear * - ha hb hc hd he hr hv; omega)) (upOne (by clear * - hf hg hlast hu p1; omega)))))
  have row1 (p0 : e+f ≤ 2*l+c+d) (p1 : u+v ≤ 4*l)
      (p2 : i+c+u+v ≤ 2*l+a+b+d+e+f+g) (p3 : e+f+g+u+v ≤ 6*l+c+d) : Feasible (w ++ part a b ++ part c d ++ part e f ++ part g u ++ part v (2*l)) := by
    have a0 := one (b:=a) hw (by clear * - ha hi; omega) b
    have a1 := one (b:=c) a0 (toDown (downOne (by clear * - hr; omega) (by clear * - ha hb; omega))) d
    have a2 := pack3 (l:=l) (a:=e) (b:=f) (c:=g) (d:=u) (e:=v) a1 he.1 hf.1 hu.1 hv.1 (toUpK (upOne (downOne (by clear * - p0; omega) (by clear * - ha hb p0; omega)))) (toDown (downOne (by clear * - hr; omega) (upOne (by clear * - ha hb hc hd he hf hg hi hr; omega)))) (2*l)
    exact finish a2 (toZero (downPack (by clear * - hr; omega) (by clear * - p1; omega) (upOne (downOne (by clear * - p3; omega) (by clear * - ha hb p3; omega))) (downOne (by clear * - he hf p1; omega) (upOne (by clear * - p2; omega)))))
  have row2 (p0 : d+e ≤ 2*l+f+g) (p1 : a+b ≤ 3*l+h+i)
      (p2 : a+b+g ≤ l+h+i+c+d+e+f+u+v) (p3 : a+b+c+d+e ≤ 5*l+h+i+f+g) : Feasible (w ++ part a b ++ part c d ++ part e f ++ part g u ++ part v (2*l)) := by
    have a0 := pack3 (l:=l) (a:=a) (b:=b) (c:=c) (d:=d) (e:=e) hw ha.1 hb.1 hd.1 he.1 (by clear * - p1; omega) (by clear * - ha hi; omega) f
    have a1 := one (b:=g) a0 (toDown (downPack (by clear * - hr; omega) (by clear * - p0; omega) (by clear * - p3; omega) (by clear * - ha hb hc hi p0; omega))) u
    have a2 := one (b:=v) a1 (toDown (downOne (by clear * - hr; omega) (upPack (by clear * - hc hd he hf hg hr hu; omega) (by clear * - ha hb hc hd he hf hg hi hr; omega) (by clear * - p2; omega)))) (2*l)
    exact finish a2 (toZero (downOne (by clear * - hr; omega) (upOne (downPack (by clear * - hg hlast; omega) (by clear * - hlast hu p0; omega) (by clear * - hlast hu p3; omega) (by clear * - ha hb hc hi hlast hu p0; omega)))))
  have row3 (p0 : e ≤ l+f+g) (p1 : i+c ≤ l+a+b)
      (p2 : i+c+g ≤ a+b+d+e+f+u+v) (p3 : i+c+d+e ≤ 2*l+a+b+f+g) : Feasible (w ++ part a b ++ part c d ++ part e f ++ part g u ++ part v (2*l)) := by
    have a0 := one (b:=a) hw (by clear * - ha hi; omega) b
    have a1 := pack2 (l:=l) (a:=c) (b:=d) (c:=e) a0 hc.1 he.1 (toUpK (upOne (by clear * - p1; omega))) (toDown (downOne (by clear * - hr; omega) (by clear * - ha hb; omega))) f
    have a2 := one (b:=g) a1 (toDown (downPack (by clear * - hr; omega) (by clear * - p0; omega) (upOne (by clear * - p3; omega)) (downOne (by clear * - hc p0; omega) (by clear * - ha hc hd p0; omega)))) u
    have a3 := one (b:=v) a2 (toDown (downOne (by clear * - hr; omega) (upPack (by clear * - hd he hf hg hr hu hv; omega) (downOne (by clear * - hc hd he hf hg hr hu; omega) (by clear * - ha hb hc hd he hf hg hr hu; omega)) (upOne (by clear * - p2; omega))))) (2*l)
    exact finish a3 (toZero (downOne (by clear * - hr; omega) (upOne (downPack (by clear * - hg hlast; omega) (by clear * - hlast hu p0; omega) (upOne (by clear * - hlast hu p3; omega)) (downOne (by clear * - hd hlast hu p0; omega) (by clear * - ha hb hd hlast hu p0; omega))))))
  have row4 (p0 : g ≤ e+f+u+v) (p1 : e ≤ c+d+f+g)
      (p2 : i+c ≤ a+b+d+e) (p3 : i+c+g ≤ a+b+d+e+f+u+v) : Feasible (w ++ part a b ++ part c d ++ part e f ++ part g u ++ part v (2*l)) := by
    have a0 := one (b:=a) hw (by clear * - ha hi; omega) b
    have a1 := one (b:=c) a0 (toDown (downOne (by clear * - hr; omega) (by clear * - ha hb; omega))) d
    have a2 := one (b:=e) a1 (toDown (downOne (by clear * - hr; omega) (upOne (by clear * - p2; omega)))) f
    have a3 := one (b:=g) a2 (toDown (downOne (by clear * - hr; omega) (upOne (downOne (by clear * - p1; omega) (by clear * - ha hb p1; omega))))) u
    have a4 := one (b:=v) a3 (toDown (downOne (by clear * - hr; omega) (upOne (downOne (by clear * - p0; omega) (upOne (by clear * - p3; omega)))))) (2*l)
    exact finish a4 (toZero (downOne (by clear * - hr; omega) (upOne (downOne (by clear * - hg hlast; omega) (upOne (downOne (by clear * - hlast hu p1; omega) (by clear * - ha hb hlast hu p1; omega)))))))
  have row5 (p0 : g ≤ l+e+f) (p1 : i+c ≤ a+b+d+e)
      (p2 : i+c+g ≤ l+a+b+d+e+f) (p3 : e+v ≤ 2*l+c+d+f+g+u)
      (p4 : g+u+v ≤ 4*l+e+f) (p5 : i+c+g+u+v ≤ 4*l+a+b+d+e+f) : Feasible (w ++ part a b ++ part c d ++ part e f ++ part g u ++ part v (2*l)) := by
    have a0 := one (b:=a) hw (by clear * - ha hi; omega) b
    have a1 := one (b:=c) a0 (toDown (downOne (by clear * - hr; omega) (by clear * - ha hb; omega))) d
    have a2 := one (b:=e) a1 (toDown (downOne (by clear * - hr; omega) (upOne (by clear * - p1; omega)))) f
    have a3 := pack2 (l:=l) (a:=g) (b:=u) (c:=v) a2 hg.1 hv.1 (toUpK (upOne (downOne (by clear * - p0; omega) (upOne (by clear * - p2; omega))))) (toDown (downOne (by clear * - hr; omega) (upOne (downOne (by clear * - hc hd he hf hg hr hu; omega) (by clear * - ha hb hc hd he hf hg hr hu; omega))))) (2*l)
    exact finish a3 (toZero (downPack (by clear * - hr; omega) (by clear * - hlast; omega) (upOne (downOne (by clear * - p4; omega) (upOne (by clear * - p5; omega)))) (downOne (by clear * - hg hlast; omega) (upOne (downOne (by clear * - p3; omega) (by clear * - ha hb p3; omega))))))
  rcases le_total (f+g) (2*l+u+v) with d0|d0
  · rcases le_total (i+c+d) (2*l+a+b) with d1|d1
    · rcases le_total (i+c+d+e+f+g) (4*l+a+b+u+v) with d2|d2
      · exact row0 (by clear * - d0; omega) (by clear * - d1; omega) (by clear * - d2; omega)
      · rcases le_total (e) (c+d+f+g) with d3|d3
        · exact row4 (by clear * - d0 hf; omega) (by clear * - d3; omega) (by clear * - d1 hd; omega) (by clear * - d0 d1 hd hf; omega)
        · exact row5 (by clear * - d3; omega) (by clear * - d1 hd; omega) (by clear * - d3 hi; omega) (by clear * - d2 ha hb he hi hr hu; omega) (by clear * - d3 hc hd hf hlast hr hu; omega) (by clear * - d2 d3 hd he hf hi hr; omega)
    · rcases le_total (i+c) (a+b+d+e) with d2|d2
      · exact row4 (by clear * - d0 hf; omega) (by clear * - d1 ha hb he hf hg hi hr; omega) (by clear * - d2; omega) (by clear * - d0 d2 hf; omega)
      · exact row2 (by clear * - d2 ha hb hc hf hg hi hr; omega) (by clear * - d2 hc; omega) (by clear * - d1 hg; omega) (by clear * - d2 hc hf hg hr; omega)
  · rcases le_total (i+c) (a+b+d+e) with d1|d1
    · rcases le_total (i+c+g) (a+b+d+e+f+u+v) with d2|d2
      · rcases le_total (g) (e+f+u+v) with d3|d3
        · exact row4 (by clear * - d3; omega) (by clear * - d0 hc hd he hr hv; omega) (by clear * - d1; omega) (by clear * - d2; omega)
        · rcases le_total (e+f+g+u+v) (6*l+c+d) with d4|d4
          · exact row1 (by clear * - d3 hc hd hg hr hu; omega) (by clear * - d3 he hg hr; omega) (by clear * - d0 d1; omega) (by clear * - d4; omega)
          · exact row3 (by clear * - d3; omega) (by clear * - d2 d3 d4 ha hb hg hi hr; omega) (by clear * - d2; omega) (by clear * - d3 d4 hf hg hi hr; omega)
      · exact row1 (by clear * - d2 hb hd hg hi hr hu; omega) (by clear * - d0 d1 d2 hg hr; omega) (by clear * - d0 d1; omega) (by clear * - d2 ha hb hd hg hi hr; omega)
    · exact row2 (by clear * - d0 d1 ha hc hi hr hv; omega) (by clear * - d1 hc; omega) (by clear * - d1 hd hg; omega) (by clear * - d0 d1 hc hr; omega)

end HalfZero.Nine

namespace HalfZero.Nine
open Four

set_option maxHeartbeats 6000000 in
lemma path420 {w : Word} {l h a b c d e f g u i : ℕ}
    (hr : Ratio l h) (ha : Bounds l h a) (hb : Bounds l h b)
    (hc : Bounds l h c) (hd : Bounds l h d) (he : Bounds l h e)
    (hf : Bounds l h f) (hg : Bounds l h g) (hu : Bounds l h u) (hi : i ≤ l)
    (hw : Interval w i (i+h)) :
    Wide l h (w ++ part a b) ∨
    Wide l h (w ++ part a b ++ part c d) ∨
    Wide l h (w ++ part a b ++ part c d ++ part e f) ∨
    Wide l h (w ++ part a b ++ part c d ++ part e f ++ part g u) := by
  unfold Ratio Bounds at *
  have row0 (p0 : h+i ≤ a+b) : Wide l h (w ++ part a b) := by
    have a0 := one (b:=a) hw (by clear * - ha hi; omega) b
    exact wide a0 (toDown (downOne (by clear * - hr; omega) (by clear * - ha hb; omega))) (toBoth (bothOne (by clear * - p0; omega) (by clear * - hr; omega)))
  have row1 (p0 : h ≤ c+d) (p1 : a ≤ i+b+c+d)
      (p2 : i+c ≤ l+a+b+d) : Wide l h (w ++ part a b ++ part c d) := by
    have a0 := one (b:=a) hw (by clear * - ha hi; omega) b
    have a1 := one (b:=c) a0 (toDown (downOne (by clear * - hr; omega) (by clear * - ha hb hc; omega))) d
    exact wide a1 (toDown (downOne (by clear * - hr; omega) (upOne (by clear * - p2; omega)))) (toBoth (bothOne (downOne (by clear * - p0; omega) (by clear * - p1; omega)) (bothOne (by clear * - ha hb hd hi hr; omega) (by clear * - hr; omega))))
  have row2 (p0 : a ≤ l+h+i) (p1 : c ≤ 2*l+d)
      (p2 : a ≤ i+b+c+d) (p3 : 2*a ≤ 2*l+h+2*i+2*d)
      (p4 : a+b+c ≤ 3*l+h+i+d) : Wide l h (w ++ part a b ++ part c d) := by
    have a0 := pack2 (l:=l) (a:=a) (b:=b) (c:=c) hw ha.1 hc.1 (by clear * - p0; omega) (by clear * - ha hi; omega) d
    exact wide a0 (toDown (downPack (by clear * - hr; omega) (by clear * - p1; omega) (by clear * - p4; omega) (by clear * - ha hb hi p1; omega))) (toBoth (bothPack (by clear * - hb hc hd hr; omega) (by clear * - ha hb hc hd hi hr; omega) (by clear * - p2; omega) (by clear * - hd hr; omega) (by clear * - ha hd hi hr; omega) (by clear * - hb hd hr p0; omega) (by clear * - hd hr p0; omega) (by clear * - hr; omega) (by clear * - p3; omega) (by clear * - hb hd hi hr; omega) (by clear * - ha hb hd hi hr; omega) (by clear * - hr; omega)))
  have row3 (p0 : a+b ≤ 2*l+h+i) (p1 : d+e ≤ 3*l+f)
      (p2 : a+b ≤ i+c+d+e+f) (p3 : 2*a+2*b ≤ 4*l+h+2*i+2*f)
      (p4 : a+b+c+d+e ≤ 5*l+h+i+f) : Wide l h (w ++ part a b ++ part c d ++ part e f) := by
    have a0 := pack3 (l:=l) (a:=a) (b:=b) (c:=c) (d:=d) (e:=e) hw ha.1 hb.1 hd.1 he.1 (by clear * - p0; omega) (by clear * - ha hi; omega) f
    exact wide a0 (toDown (downPack (by clear * - hr; omega) (by clear * - p1; omega) (by clear * - p4; omega) (by clear * - ha hb hc hi p1; omega))) (toBoth (bothPack (by clear * - hc hd he hr; omega) (by clear * - ha hb hc hd hi hr; omega) (by clear * - p2; omega) (by clear * - hc hr; omega) (by clear * - ha hb hi hr; omega) (by clear * - hc hf hr p0; omega) (by clear * - hf hr p0; omega) (by clear * - hr; omega) (by clear * - p3; omega) (by clear * - ha hb hc hi hr; omega) (by clear * - ha hb hc hi hr; omega) (by clear * - hr; omega)))
  have row4 (p0 : h ≤ e+f) (p1 : e ≤ l+c+d+f)
      (p2 : i+c ≤ a+b+d+e) (p3 : h+i+c ≤ a+b+d+e+f)
      (p4 : a+e ≤ l+h+i+b+c+d+f) : Wide l h (w ++ part a b ++ part c d ++ part e f) := by
    have a0 := one (b:=a) hw (by clear * - ha hi; omega) b
    have a1 := one (b:=c) a0 (toDown (downOne (by clear * - hr; omega) (by clear * - ha hb hc; omega))) d
    have a2 := one (b:=e) a1 (toDown (downOne (by clear * - hr; omega) (upOne (by clear * - p2; omega)))) f
    exact wide a2 (toDown (downOne (by clear * - hr; omega) (upOne (downOne (by clear * - p1; omega) (by clear * - p4; omega))))) (toBoth (bothOne (downOne (by clear * - p0; omega) (upOne (by clear * - p3; omega))) (bothOne (downOne (by clear * - hd hf hr; omega) (by clear * - ha hb hc hd hf hr; omega)) (bothOne (by clear * - ha hb hd hi hr; omega) (by clear * - hr; omega)))))
  have row5 (p0 : h ≤ g+u) (p1 : d+e ≤ 2*l+f+g)
      (p2 : a+b ≤ 2*l+h+i) (p3 : h+d+e ≤ 2*l+f+g+u)
      (p4 : a+b+g ≤ l+h+i+c+d+e+f+u) (p5 : a+b+c+d+e ≤ 4*l+i+f+g+u)
      (p6 : a+b+c+d+e ≤ 4*l+h+i+f+g) : Wide l h (w ++ part a b ++ part c d ++ part e f ++ part g u) := by
    have a0 := pack3 (l:=l) (a:=a) (b:=b) (c:=c) (d:=d) (e:=e) hw ha.1 hb.1 hd.1 he.1 (by clear * - p2; omega) (by clear * - ha hi; omega) f
    have a1 := one (b:=g) a0 (toDown (downPack (by clear * - hr; omega) (by clear * - p1; omega) (by clear * - p6; omega) (by clear * - ha hb hc hi p1; omega))) u
    exact wide a1 (toDown (downOne (by clear * - hr; omega) (upPack (by clear * - hc hd he hf hg hr; omega) (by clear * - ha hb hc hd he hg hi hr; omega) (by clear * - p4; omega)))) (toBoth (bothOne (downPack (by clear * - p0; omega) (by clear * - p3; omega) (by clear * - p5; omega) (by clear * - ha hb hc hi p3; omega)) (bothPack (by clear * - hc hd he hr; omega) (by clear * - ha hb hc hd hi hr; omega) (by clear * - hc hd hf hr hu p2; omega) (by clear * - hc hr; omega) (by clear * - ha hb hi hr; omega) (by clear * - hf hr hu p2; omega) (by clear * - hf hr p2; omega) (by clear * - hr; omega) (by clear * - hf hr hu p2; omega) (by clear * - ha hb hc hi hr; omega) (by clear * - ha hb hc hi hr; omega) (by clear * - hr; omega))))
  have row6 (p0 : h ≤ g+u) (p1 : e ≤ c+d+f+g)
      (p2 : g ≤ l+e+f+u) (p3 : i+c ≤ a+b+d+e)
      (p4 : h+e ≤ c+d+f+g+u) (p5 : a+e ≤ i+b+c+d+f+g+u)
      (p6 : a+e ≤ h+i+b+c+d+f+g) (p7 : i+c+g ≤ l+a+b+d+e+f+u) : Wide l h (w ++ part a b ++ part c d ++ part e f ++ part g u) := by
    have a0 := one (b:=a) hw (by clear * - ha hi; omega) b
    have a1 := one (b:=c) a0 (toDown (downOne (by clear * - hr; omega) (by clear * - ha hb hc; omega))) d
    have a2 := one (b:=e) a1 (toDown (downOne (by clear * - hr; omega) (upOne (by clear * - p3; omega)))) f
    have a3 := one (b:=g) a2 (toDown (downOne (by clear * - hr; omega) (upOne (downOne (by clear * - p1; omega) (by clear * - p6; omega))))) u
    exact wide a3 (toDown (downOne (by clear * - hr; omega) (upOne (downOne (by clear * - p2; omega) (upOne (by clear * - p7; omega)))))) (toBoth (bothOne (downOne (by clear * - p0; omega) (upOne (downOne (by clear * - p4; omega) (by clear * - p5; omega)))) (bothOne (downOne (by clear * - hf hr hu; omega) (upOne (by clear * - hf hr hu p3; omega))) (bothOne (downOne (by clear * - hd hf hr; omega) (by clear * - ha hb hc hd hf hr; omega)) (bothOne (by clear * - ha hb hd hi hr; omega) (by clear * - hr; omega))))))
  have row7 (p0 : e ≤ l+c+d) (p1 : g ≤ 2*l+u)
      (p2 : h+e ≤ c+d+f+g+u) (p3 : i+c ≤ a+b+d+e+f)
      (p4 : a+e ≤ l+h+i+b+c+d) (p5 : a+e ≤ i+b+c+d+f+g+u)
      (p6 : e+f+g ≤ 3*l+c+d+u) (p7 : h+i+c ≤ a+b+d+e+f+g+u)
      (p8 : i+c+g ≤ l+a+b+d+e+f+u) (p9 : h+2*e ≤ 2*l+2*c+2*d+2*u)
      (p10 : a+e+f+g ≤ 3*l+h+i+b+c+d+u) (p11 : h+2*i+2*c ≤ 2*a+2*b+2*d+2*e+2*f+2*u)
      (p12 : 2*a+2*e ≤ 2*l+h+2*i+2*b+2*c+2*d+2*u) : Wide l h (w ++ part a b ++ part c d ++ part e f ++ part g u) := by
    have a0 := one (b:=a) hw (by clear * - ha hi; omega) b
    have a1 := one (b:=c) a0 (toDown (downOne (by clear * - hr; omega) (by clear * - ha hb hc; omega))) d
    have a2 := pack2 (l:=l) (a:=e) (b:=f) (c:=g) a1 he.1 hg.1 (toUpK (upOne (downOne (by clear * - p0; omega) (by clear * - p4; omega)))) (toDown (downOne (by clear * - hr; omega) (upOne (by clear * - p3; omega)))) u
    exact wide a2 (toDown (downPack (by clear * - hr; omega) (by clear * - p1; omega) (upOne (downOne (by clear * - p6; omega) (by clear * - p10; omega))) (downOne (by clear * - he p1; omega) (upOne (by clear * - p8; omega))))) (toBoth (bothPack (by clear * - hf hg hr hu; omega) (by clear * - he hf hg hr p7; omega) (by clear * - p2 p5; omega) (by clear * - hr hu; omega) (by clear * - ha hb hc hd he hf hi hr hu; omega) (by clear * - hf hr hu p0 p4; omega) (by clear * - hr hu p0 p4; omega) (by clear * - ha hb hc hd hi hr; omega) (by clear * - p12 p9; omega) (by clear * - ha hb hc hd he hf hi hr hu; omega) (by clear * - he hf hr p11; omega) (by clear * - ha hb hc hd hf hi hr; omega)))
  rcases le_total (h+i) (a+b) with d0|d0
  · exact Or.inl (row0 (by clear * - d0; omega))
  · rcases le_total (h) (c+d) with d1|d1
    · rcases le_total (i+c) (l+a+b+d) with d2|d2
      · exact Or.inr (Or.inl (row1 (by clear * - d1; omega) (by clear * - d0 d1; omega) (by clear * - d2; omega)))
      · rcases le_total (d+e) (3*l+f) with d3|d3
        · rcases le_total (a+b+c+d+e) (5*l+h+i+f) with d4|d4
          · exact Or.inr (Or.inr (Or.inl (row3 (by clear * - d0; omega) (by clear * - d3; omega) (by clear * - d2; omega) (by clear * - d2 d4; omega) (by clear * - d4; omega))))
          · rcases le_total (h+i+c) (a+b+d+e+f) with d5|d5
            · exact Or.inr (Or.inr (Or.inl (row4 (by clear * - d2 d5; omega) (by clear * - d1 he hf; omega) (by clear * - d4 d5 hc; omega) (by clear * - d5; omega) (by clear * - d2 he; omega))))
            · rcases le_total (i+c+g) (l+a+b+d+e+f+u) with d6|d6
              · rcases le_total (g) (2*l+u) with d7|d7
                · exact Or.inr (Or.inr (Or.inr (row7 (by clear * - d2 ha hb hd he hi hr; omega) (by clear * - d7; omega) (by clear * - d2 ha hb hd he hf hg hi hr hu; omega) (by clear * - d4 hc hf hr; omega) (by clear * - d5; omega) (by clear * - d0 hb hc hd he hf hg hr hu; omega) (by clear * - d5 ha hb hd hg hi hr hu; omega) (by clear * - d4 hc hf hg hr hu; omega) (by clear * - d6; omega) (by clear * - d2 ha hb hd he hi hr hu; omega) (by clear * - d5 d7; omega) (by clear * - d4 hc hf hr hu; omega) (by clear * - d0 hb hc hd he hr hu; omega))))
                · rcases le_total (i+c) (a+b+d+e) with d8|d8
                  · exact Or.inr (Or.inr (Or.inr (row6 (by clear * - d7 hr hu; omega) (by clear * - d1 he hf hg; omega) (by clear * - d2 d6; omega) (by clear * - d8; omega) (by clear * - d2 ha hb hd he hf hg hi hr hu; omega) (by clear * - d0 hb hc hd he hf hg hr hu; omega) (by clear * - d5; omega) (by clear * - d6; omega))))
                  · exact Or.inr (Or.inr (Or.inr (row5 (by clear * - d7 hr hu; omega) (by clear * - d3 hg; omega) (by clear * - d0; omega) (by clear * - d3 d7 hr hu; omega) (by clear * - d2 hg; omega) (by clear * - d7 d8 hc hf hr hu; omega) (by clear * - d5 d7 hc hf hr hu; omega))))
              · exact Or.inr (Or.inr (Or.inr (row5 (by clear * - d6 ha hb hc hd he hf hi hr hu; omega) (by clear * - d3 hg; omega) (by clear * - d0; omega) (by clear * - d6 hb hc hf hi hr hu; omega) (by clear * - d2 hg; omega) (by clear * - d6 hc hf hr hu; omega) (by clear * - d6 hc hf hr; omega))))
        · rcases le_total (h+i+c) (a+b+d+e+f) with d4|d4
          · exact Or.inr (Or.inr (Or.inl (row4 (by clear * - d2 d4; omega) (by clear * - d1 he hf; omega) (by clear * - d3 ha hb hc hf hi hr; omega) (by clear * - d4; omega) (by clear * - d2 he; omega))))
          · rcases le_total (h) (g+u) with d5|d5
            · rcases le_total (i+c+g) (l+a+b+d+e+f+u) with d6|d6
              · exact Or.inr (Or.inr (Or.inr (row6 (by clear * - d5; omega) (by clear * - d1 he hf hg; omega) (by clear * - d2 d6; omega) (by clear * - d3 ha hb hc hf hi hr; omega) (by clear * - d2 ha hb hd he hf hg hi hr hu; omega) (by clear * - d4 d5; omega) (by clear * - d4; omega) (by clear * - d6; omega))))
              · exact Or.inr (Or.inr (Or.inr (row5 (by clear * - d5; omega) (by clear * - d6 ha hc hf hi hr; omega) (by clear * - d0; omega) (by clear * - d6 ha hc hf hi hr hu; omega) (by clear * - d2 hg; omega) (by clear * - d6 hc hf hr hu; omega) (by clear * - d6 hc hf hr; omega))))
            · exact Or.inr (Or.inr (Or.inr (row7 (by clear * - d2 ha hb hd he hi hr; omega) (by clear * - d5 hr hu; omega) (by clear * - d2 ha hb hd he hf hg hi hr hu; omega) (by clear * - d3 ha hc hf hi hr; omega) (by clear * - d4; omega) (by clear * - d0 hb hc hd he hf hg hr hu; omega) (by clear * - d4 ha hb hd hg hi hr hu; omega) (by clear * - d3 ha hb hc hf hi hr hu; omega) (by clear * - d3 d5 ha hb hc hf hi hr; omega) (by clear * - d2 ha hb hd he hi hr hu; omega) (by clear * - d2 d3 hb hd he hg hr hu; omega) (by clear * - d3 ha hc hf hi hr hu; omega) (by clear * - d0 hb hc hd he hr hu; omega))))
    · exact Or.inr (Or.inl (row2 (by clear * - d0; omega) (by clear * - d1 hd hr; omega) (by clear * - d0 hb hd hr; omega) (by clear * - d0 hd hr; omega) (by clear * - d0 d1 hr; omega)))

set_option maxHeartbeats 6000000 in
lemma path124 {w : Word} {l h a i : ℕ}
    (hr : Ratio l h) (ha : Bounds l h a) (hi : i ≤ l)
    (hw : Interval w i (i+h)) :
    Feasible (w ++ part a (h+l)) := by
  unfold Ratio Bounds at *
  have row0 : Feasible (w ++ part a (h+l)) := by
    have a0 := one (b:=a) hw (by clear * - ha hi; omega) (h+l)
    exact finish a0 (toZero (downOne (by clear * - hr; omega) (by clear * - ha hr; omega)))
  exact row0

set_option maxHeartbeats 6000000 in
lemma path224 {w : Word} {l h a b c i : ℕ}
    (_hr : Ratio l h) (ha : Bounds l h a) (hb : Bounds l h b)
    (hc : Bounds l h c) (hi : i ≤ l)
    (hw : Interval w i (i+h)) :
    Feasible (w ++ part a b ++ part c (h+l)) := by
  unfold Ratio Bounds at *
  have row0 : Feasible (w ++ part a b ++ part c (h+l)) := by
    have a0 := one (b:=a) hw (by clear * - ha hi; omega) b
    have a1 := one (b:=c) a0 (toDown (downOne (by clear * - _hr; omega) (by clear * - ha hb hc; omega))) (h+l)
    exact finish a1 (toZero (downOne (by clear * - _hr; omega) (upOne (by clear * - ha hb hc hi; omega))))
  exact row0

set_option maxHeartbeats 6000000 in
lemma path324 {w : Word} {l h a b c d e i : ℕ}
    (_hr : Ratio l h) (ha : Bounds l h a) (hb : Bounds l h b)
    (hc : Bounds l h c) (hd : Bounds l h d) (he : Bounds l h e) (hi : i ≤ l)
    (hw : Interval w i (i+h)) :
    Feasible (w ++ part a b ++ part c d ++ part e (h+l)) := by
  unfold Ratio Bounds at *
  have row0 (p0 : i+c ≤ a+b+d+e) : Feasible (w ++ part a b ++ part c d ++ part e (h+l)) := by
    have a0 := one (b:=a) hw (by clear * - ha hi; omega) b
    have a1 := one (b:=c) a0 (toDown (downOne (by clear * - _hr; omega) (by clear * - ha hb hc; omega))) d
    have a2 := one (b:=e) a1 (toDown (downOne (by clear * - _hr; omega) (upOne (by clear * - p0; omega)))) (h+l)
    exact finish a2 (toZero (downOne (by clear * - _hr; omega) (upOne (downOne (by clear * - hc he; omega) (by clear * - ha hb hc hd he; omega)))))
  have row1 (p0 : a+b ≤ 2*l+h+i) (p1 : d+e ≤ 3*l+h)
      (p2 : a+b+c+d+e ≤ 5*l+2*h+i) : Feasible (w ++ part a b ++ part c d ++ part e (h+l)) := by
    have a0 := pack3 (l:=l) (a:=a) (b:=b) (c:=c) (d:=d) (e:=e) hw ha.1 hb.1 hd.1 he.1 (by clear * - p0; omega) (by clear * - ha hi; omega) (h+l)
    exact finish a0 (toZero (downPack (by clear * - _hr; omega) (by clear * - p1; omega) (by clear * - p2; omega) (by clear * - ha hb hc hi p1; omega)))
  rcases le_total (i+c) (a+b+d+e) with d0|d0
  · exact row0 (by clear * - d0; omega)
  · exact row1 (by clear * - d0 hc; omega) (by clear * - d0 hc hi; omega) (by clear * - d0 hc; omega)

set_option maxHeartbeats 6000000 in
lemma path424 {w : Word} {l h a b c d e f g i : ℕ}
    (hr : Ratio l h) (ha : Bounds l h a) (hb : Bounds l h b)
    (hc : Bounds l h c) (hd : Bounds l h d) (he : Bounds l h e)
    (hf : Bounds l h f) (hg : Bounds l h g) (hi : i ≤ l)
    (hw : Interval w i (i+h)) :
    Feasible (w ++ part a b ++ part c d ++ part e f ++ part g (h+l)) := by
  unfold Ratio Bounds at *
  have row0 (p0 : f+g ≤ 3*l+h) (p1 : i+c+d ≤ 2*l+a+b)
      (p2 : i+c+d+e+f+g ≤ 5*l+h+a+b) : Feasible (w ++ part a b ++ part c d ++ part e f ++ part g (h+l)) := by
    have a0 := one (b:=a) hw (by clear * - ha hi; omega) b
    have a1 := pack3 (l:=l) (a:=c) (b:=d) (c:=e) (d:=f) (e:=g) a0 hc.1 hd.1 hf.1 hg.1 (toUpK (upOne (by clear * - p1; omega))) (toDown (downOne (by clear * - hr; omega) (by clear * - ha hb hc; omega))) (h+l)
    exact finish a1 (toZero (downPack (by clear * - hr; omega) (by clear * - p0; omega) (upOne (by clear * - p2; omega)) (downOne (by clear * - hc hd p0; omega) (by clear * - ha hb hc hd he p0; omega))))
  have row1 (p0 : d+e ≤ 2*l+f+g) (p1 : a+b ≤ 2*l+h+i)
      (p2 : a+b+c+d+e ≤ 4*l+h+i+f+g) : Feasible (w ++ part a b ++ part c d ++ part e f ++ part g (h+l)) := by
    have a0 := pack3 (l:=l) (a:=a) (b:=b) (c:=c) (d:=d) (e:=e) hw ha.1 hb.1 hd.1 he.1 (by clear * - p1; omega) (by clear * - ha hi; omega) f
    have a1 := one (b:=g) a0 (toDown (downPack (by clear * - hr; omega) (by clear * - p0; omega) (by clear * - p2; omega) (by clear * - ha hb hc hi p0; omega))) (h+l)
    exact finish a1 (toZero (downOne (by clear * - hr; omega) (upPack (by clear * - hc hg; omega) (by clear * - ha hb hg hi; omega) (by clear * - hc hd hf hg p1; omega))))
  have row2 (p0 : e ≤ l+f+g) (p1 : i+c ≤ l+a+b)
      (p2 : i+c+d+e ≤ 2*l+a+b+f+g) : Feasible (w ++ part a b ++ part c d ++ part e f ++ part g (h+l)) := by
    have a0 := one (b:=a) hw (by clear * - ha hi; omega) b
    have a1 := pack2 (l:=l) (a:=c) (b:=d) (c:=e) a0 hc.1 he.1 (toUpK (upOne (by clear * - p1; omega))) (toDown (downOne (by clear * - hr; omega) (by clear * - ha hb hc; omega))) f
    have a2 := one (b:=g) a1 (toDown (downPack (by clear * - hr; omega) (by clear * - p0; omega) (upOne (by clear * - p2; omega)) (downOne (by clear * - hc p0; omega) (by clear * - ha hb hc hd p0; omega)))) (h+l)
    exact finish a2 (toZero (downOne (by clear * - hr; omega) (upPack (by clear * - hd hg; omega) (downOne (by clear * - hc hg; omega) (by clear * - ha hb hc hd hg; omega)) (upOne (by clear * - hd hf hg p1; omega)))))
  have row3 (p0 : c ≤ l+d+e) (p1 : a ≤ l+h+i)
      (p2 : a+e ≤ h+i+b+c+d+f+g) (p3 : a+b+c ≤ 2*l+h+i+d+e) : Feasible (w ++ part a b ++ part c d ++ part e f ++ part g (h+l)) := by
    have a0 := pack2 (l:=l) (a:=a) (b:=b) (c:=c) hw ha.1 hc.1 (by clear * - p1; omega) (by clear * - ha hi; omega) d
    have a1 := one (b:=e) a0 (toDown (downPack (by clear * - hr; omega) (by clear * - p0; omega) (by clear * - p3; omega) (by clear * - ha hb hi p0; omega))) f
    have a2 := one (b:=g) a1 (toDown (downOne (by clear * - hr; omega) (upPack (by clear * - hb hc hd he hf hg hr; omega) (by clear * - ha hb hc hd he hf hg hi hr; omega) (by clear * - p2; omega)))) (h+l)
    exact finish a2 (toZero (downOne (by clear * - hr; omega) (upOne (downPack (by clear * - he hg; omega) (by clear * - hf hg p0; omega) (by clear * - hf hg p3; omega) (by clear * - ha hb hf hg hi p0; omega)))))
  have row4 (p0 : e ≤ l+c+d) (p1 : i+c ≤ a+b+d+e+f)
      (p2 : a+e ≤ l+h+i+b+c+d) (p3 : e+f+g ≤ 3*l+h+c+d)
      (p4 : i+c+g ≤ l+h+a+b+d+e+f) (p5 : a+e+f+g ≤ 3*l+2*h+i+b+c+d) : Feasible (w ++ part a b ++ part c d ++ part e f ++ part g (h+l)) := by
    have a0 := one (b:=a) hw (by clear * - ha hi; omega) b
    have a1 := one (b:=c) a0 (toDown (downOne (by clear * - hr; omega) (by clear * - ha hb hc; omega))) d
    have a2 := pack2 (l:=l) (a:=e) (b:=f) (c:=g) a1 he.1 hg.1 (toUpK (upOne (downOne (by clear * - p0; omega) (by clear * - p2; omega)))) (toDown (downOne (by clear * - hr; omega) (upOne (by clear * - p1; omega)))) (h+l)
    exact finish a2 (toZero (downPack (by clear * - hr; omega) (by clear * - hg; omega) (upOne (downOne (by clear * - p3; omega) (by clear * - p5; omega))) (downOne (by clear * - he hg; omega) (upOne (by clear * - p4; omega)))))
  rcases le_total (e) (l+f+g) with d0|d0
  · rcases le_total (i+c) (l+a+b) with d1|d1
    · rcases le_total (i+c+d+e) (2*l+a+b+f+g) with d2|d2
      · exact row2 (by clear * - d0; omega) (by clear * - d1; omega) (by clear * - d2; omega)
      · rcases le_total (e) (l+c+d) with d3|d3
        · rcases le_total (e+f+g) (3*l+h+c+d) with d4|d4
          · exact row4 (by clear * - d3; omega) (by clear * - d1 hd; omega) (by clear * - d0 d2 he; omega) (by clear * - d4; omega) (by clear * - d1 he hf hg; omega) (by clear * - d2 he; omega)
          · exact row3 (by clear * - d1 d2 d4 hc; omega) (by clear * - d2 d4 he; omega) (by clear * - d0 ha hb hc hd; omega) (by clear * - d2 d4 ha hb hc hd hr; omega)
        · exact row3 (by clear * - d3; omega) (by clear * - d2 d3 hb he hf hg hr; omega) (by clear * - d0 ha hb hc hd; omega) (by clear * - d2 d3 he hg hr; omega)
    · rcases le_total (c) (l+d+e) with d2|d2
      · exact row3 (by clear * - d2; omega) (by clear * - d1 hc; omega) (by clear * - d0 d1; omega) (by clear * - d1 d2 hc; omega)
      · rcases le_total (a+b+c+d+e) (4*l+h+i+f+g) with d3|d3
        · exact row1 (by clear * - d2 hc hf hg hr; omega) (by clear * - d1 hc; omega) (by clear * - d3; omega)
        · exact row4 (by clear * - d2; omega) (by clear * - d3 hc hf hg hr; omega) (by clear * - d1 he; omega) (by clear * - d1 d2 d3 hc hr; omega) (by clear * - d3 hc; omega) (by clear * - d1 d2 hb hc hd hf hg hr; omega)
  · rcases le_total (i+c+d) (2*l+a+b) with d1|d1
    · rcases le_total (i+c+d+e+f+g) (5*l+h+a+b) with d2|d2
      · exact row0 (by clear * - d0 he; omega) (by clear * - d1; omega) (by clear * - d2; omega)
      · rcases le_total (a) (l+h+i) with d3|d3
        · rcases le_total (a+b+c) (2*l+h+i+d+e) with d4|d4
          · exact row3 (by clear * - d0 hc hd hf hg hr; omega) (by clear * - d3; omega) (by clear * - d2 he; omega) (by clear * - d4; omega)
          · exact row4 (by clear * - d0 d2 d4 he hr; omega) (by clear * - d0 ha hb hc hf hg hi hr; omega) (by clear * - d0 d2 hb he hr; omega) (by clear * - d0 d2 d4 he hr; omega) (by clear * - d0 d1; omega) (by clear * - d0 d2 hb he hr; omega)
        · exact row4 (by clear * - d0 d2 d3 hb he hr; omega) (by clear * - d0 ha hb hc hf hg hi hr; omega) (by clear * - d0 d2 hb he hr; omega) (by clear * - d0 d2 d3 he hr; omega) (by clear * - d0 d1; omega) (by clear * - d0 d2 hb he hr; omega)
    · rcases le_total (a) (l+h+i) with d2|d2
      · exact row3 (by clear * - d0 hc hd hf hg hr; omega) (by clear * - d2; omega) (by clear * - d1 he; omega) (by clear * - d0 d1 hc hf hg hr; omega)
      · exact row4 (by clear * - d1 d2 he; omega) (by clear * - d0 ha hc hd hf hg hi hr; omega) (by clear * - d1 he; omega) (by clear * - d0 d1 ha hb he hi hr; omega) (by clear * - d0 hc hf hi; omega) (by clear * - d0 d1 he; omega)

end HalfZero.Nine

namespace HalfZero.Nine
open Four

variable {l h a b c d e f g i j x y : ℕ} {w u v : Word} {s : List ℕ}

def Within (l h : ℕ) (s : List ℕ) := ∀ a ∈ s, Bounds l h a

lemma Within.cons (ha : Bounds l h a) (hs : Within l h s) : Within l h (a::s) := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl|ht
  · exact ha
  · exact hs t ht

lemma Within.split (hs : Within l h (a::s)) : Bounds l h a ∧ Within l h s :=
  ⟨hs _ List.mem_cons_self,fun t ht => hs t (List.mem_cons_of_mem _ ht)⟩

def Tail (l h : ℕ) : List ℕ → Prop
  | [] => True
  | [t] => t ≤ 3*l
  | [t,_] => t ≤ 3*l
  | t::e::c::_ => t ≤ 3*l ∧ (h ≤ t+l ∨ h ≤ t+e ∨ c ≤ 4*l)

lemma Tail.drop {p : List ℕ} (ht : Tail l h (s ++ p)) : Tail l h s := by
  rcases s with _|⟨t,_|⟨e,_|⟨c,s⟩⟩⟩
  · trivial
  · cases p with
    | nil => exact ht
    | cons x r =>
      cases r with
      | nil => exact ht
      | cons y r => exact And.left (show t ≤ 3*l ∧ _ from ht)
  · cases p with
    | nil => exact ht
    | cons x r => exact And.left (show t ≤ 3*l ∧ _ from ht)
  · exact ht

set_option maxHeartbeats 1500000 in
lemma narrowAux (fuel : ℕ) {s : List ℕ} {w : Word} (hr : Ratio l h) (hw : Strong l h w) (hs : Within l h s)
    (ho : s.length%2 = 1) (ht : Tail l h s.reverse) (hfuel : s.length ≤ fuel) :
    Feasible (w ++ half s ++ z (2*l)) := by
  induction fuel generalizing s w with
  | zero => omega
  | succ fuel ih =>
    rcases s with _|⟨a,s⟩
    · simp at ho
    obtain ⟨ha,hs⟩ := hs.split
    rcases s with _|⟨b,s⟩
    · have ht' : a ≤ 3*l := ht
      rcases hw with hw|⟨i,hi,hw⟩
      · simpa [half,afterMarks,part,List.append_assoc] using path104 hr ha ht' hw
      · simpa [half,afterMarks,part,List.append_assoc] using path114 hr ha ht' hi hw
    obtain ⟨hb,hs⟩ := hs.split
    rcases s with _|⟨c,s⟩
    · simp at ho
    obtain ⟨hc,hs⟩ := hs.split
    rcases s with _|⟨d,s⟩
    · have ht' : c ≤ 3*l := And.left (show c ≤ 3*l ∧ _ from ht)
      rcases hw with hw|⟨i,hi,hw⟩
      · simpa [half,afterMarks,part,List.append_assoc] using path204 hr ha hb hc ht' hw
      · simpa [half,afterMarks,part,List.append_assoc] using path214 hr ha hb hc ht' hi hw
    obtain ⟨hd,hs⟩ := hs.split
    rcases s with _|⟨e,s⟩
    · simp at ho
    obtain ⟨he,hs⟩ := hs.split
    rcases s with _|⟨f,s⟩
    · have ht' : e ≤ 3*l := And.left (show e ≤ 3*l ∧ _ from ht)
      have hh : h ≤ e+l ∨ h ≤ e+d ∨ c ≤ 4*l := And.right (show e ≤ 3*l ∧ _ from ht)
      rcases hw with hw|⟨i,hi,hw⟩
      · rcases hh with hh|hh|hh
        · simpa [half,afterMarks,part,List.append_assoc] using path301 hr ha hb hc hd he ht' hh hw
        · simpa [half,afterMarks,part,List.append_assoc] using path302 hr ha hb hc hd he ht' hh hw
        · simpa [half,afterMarks,part,List.append_assoc] using path303 hr ha hb hc hd he ht' hh hw
      · rcases hh with hh|hh|hh
        · simpa [half,afterMarks,part,List.append_assoc] using path311 hr ha hb hc hd he ht' hh hi hw
        · simpa [half,afterMarks,part,List.append_assoc] using path312 hr ha hb hc hd he ht' hh hi hw
        · simpa [half,afterMarks,part,List.append_assoc] using path313 hr ha hb hc hd he ht' hh hi hw
    obtain ⟨hf,hs⟩ := hs.split
    rcases s with _|⟨g,s⟩
    · simp at ho
    obtain ⟨hg,hs⟩ := hs.split
    rcases s with _|⟨u,s⟩
    · have ht' : g ≤ 3*l := And.left (show g ≤ 3*l ∧ _ from ht)
      rcases hw with hw|⟨i,hi,hw⟩
      · simpa [half,afterMarks,part,List.append_assoc] using path404 hr ha hb hc hd he hf hg ht' hw
      · simpa [half,afterMarks,part,List.append_assoc] using path414 hr ha hb hc hd he hf hg ht' hi hw
    obtain ⟨hu,hs⟩ := hs.split
    rcases s with _|⟨v,s⟩
    · simp at ho
    obtain ⟨hv,hs⟩ := hs.split
    rcases s with _|⟨y,s⟩
    · have ht' : v ≤ 3*l := And.left (show v ≤ 3*l ∧ _ from ht)
      rcases hw with hw|⟨i,hi,hw⟩
      · simpa [half,afterMarks,part,List.append_assoc] using path504 hr ha hb hc hd he hf hg hu hv ht' hw
      · simpa [half,afterMarks,part,List.append_assoc] using path514 hr ha hb hc hd he hf hg hu hv ht' hi hw
    obtain ⟨hy,hs⟩ := hs.split
    have hnext : Strong l h (w ++ part a b) ∨
      Strong l h (w ++ part a b ++ part c d) ∨
      Strong l h (w ++ part a b ++ part c d ++ part e f) ∨
      Strong l h (w ++ part a b ++ part c d ++ part e f ++ part g u) ∨
      Strong l h (w ++ part a b ++ part c d ++ part e f ++ part g u ++ part v y) := by
      rcases hw with hw|⟨i,hi,hw⟩
      · exact path500 hr ha hb hc hd he hf hg hu hv hy hw
      · exact path510 hr ha hb hc hd he hf hg hu hv hy hi hw
    rcases hnext with hx|hx|hx|hx|hx
    · have hsub : Within l h (c::d::e::f::g::u::v::y::s) := (Within.cons hc (Within.cons hd (Within.cons he (Within.cons hf (Within.cons hg (Within.cons hu (Within.cons hv (Within.cons hy hs))))))))
      have ho' : (c::d::e::f::g::u::v::y::s).length%2 = 1 := by simp only [List.length_cons] at ho ⊢; omega
      have ht' : Tail l h (c::d::e::f::g::u::v::y::s).reverse := by
        apply Tail.drop (p:=[b,a])
        simpa [List.reverse_cons,List.append_assoc] using ht
      have htDone := ih hx hsub ho' ht' (by simp only [List.length_cons] at hfuel ⊢; omega)
      simpa [half,afterMarks,part,List.append_assoc] using htDone
    · have hsub : Within l h (e::f::g::u::v::y::s) := (Within.cons he (Within.cons hf (Within.cons hg (Within.cons hu (Within.cons hv (Within.cons hy hs))))))
      have ho' : (e::f::g::u::v::y::s).length%2 = 1 := by simp only [List.length_cons] at ho ⊢; omega
      have ht' : Tail l h (e::f::g::u::v::y::s).reverse := by
        apply Tail.drop (p:=[d,c,b,a])
        simpa [List.reverse_cons,List.append_assoc] using ht
      have htDone := ih hx hsub ho' ht' (by simp only [List.length_cons] at hfuel ⊢; omega)
      simpa [half,afterMarks,part,List.append_assoc] using htDone
    · have hsub : Within l h (g::u::v::y::s) := (Within.cons hg (Within.cons hu (Within.cons hv (Within.cons hy hs))))
      have ho' : (g::u::v::y::s).length%2 = 1 := by simp only [List.length_cons] at ho ⊢; omega
      have ht' : Tail l h (g::u::v::y::s).reverse := by
        apply Tail.drop (p:=[f,e,d,c,b,a])
        simpa [List.reverse_cons,List.append_assoc] using ht
      have htDone := ih hx hsub ho' ht' (by simp only [List.length_cons] at hfuel ⊢; omega)
      simpa [half,afterMarks,part,List.append_assoc] using htDone
    · have hsub : Within l h (v::y::s) := (Within.cons hv (Within.cons hy hs))
      have ho' : (v::y::s).length%2 = 1 := by simp only [List.length_cons] at ho ⊢; omega
      have ht' : Tail l h (v::y::s).reverse := by
        apply Tail.drop (p:=[u,g,f,e,d,c,b,a])
        simpa [List.reverse_cons,List.append_assoc] using ht
      have htDone := ih hx hsub ho' ht' (by simp only [List.length_cons] at hfuel ⊢; omega)
      simpa [half,afterMarks,part,List.append_assoc] using htDone
    · have hsub : Within l h (s) := hs
      have ho' : (s).length%2 = 1 := by simp only [List.length_cons] at ho ⊢; omega
      have ht' : Tail l h (s).reverse := by
        apply Tail.drop (p:=[y,v,u,g,f,e,d,c,b,a])
        simpa [List.reverse_cons,List.append_assoc] using ht
      have htDone := ih hx hsub ho' ht' (by simp only [List.length_cons] at hfuel ⊢; omega)
      simpa [half,afterMarks,part,List.append_assoc] using htDone

theorem narrow {s : List ℕ} {w : Word} (hr : Ratio l h) (hw : Strong l h w) (hs : Within l h s)
    (ho : s.length%2 = 1) (ht : Tail l h s.reverse) :
    Feasible (w ++ half s ++ z (2*l)) :=
  narrowAux s.length hr hw hs ho ht le_rfl

set_option maxHeartbeats 1500000 in
lemma roomAux (fuel : ℕ) {s : List ℕ} {w : Word} (hr : Ratio l h) (hw : Wide l h w) (hs : Within l h s)
    (ho : s.length%2 = 1) (hfuel : s.length ≤ fuel) :
    Feasible (w ++ half s ++ z (h+l)) := by
  induction fuel generalizing s w with
  | zero => omega
  | succ fuel ih =>
    rcases s with _|⟨a,s⟩
    · simp at ho
    obtain ⟨ha,hs⟩ := hs.split
    rcases s with _|⟨b,s⟩
    ·
      rcases hw with ⟨i,hi,hw⟩
      · simpa [half,afterMarks,part,List.append_assoc] using path124 hr ha hi hw
    obtain ⟨hb,hs⟩ := hs.split
    rcases s with _|⟨c,s⟩
    · simp at ho
    obtain ⟨hc,hs⟩ := hs.split
    rcases s with _|⟨d,s⟩
    ·
      rcases hw with ⟨i,hi,hw⟩
      · simpa [half,afterMarks,part,List.append_assoc] using path224 hr ha hb hc hi hw
    obtain ⟨hd,hs⟩ := hs.split
    rcases s with _|⟨e,s⟩
    · simp at ho
    obtain ⟨he,hs⟩ := hs.split
    rcases s with _|⟨f,s⟩
    ·
      rcases hw with ⟨i,hi,hw⟩
      · simpa [half,afterMarks,part,List.append_assoc] using path324 hr ha hb hc hd he hi hw
    obtain ⟨hf,hs⟩ := hs.split
    rcases s with _|⟨g,s⟩
    · simp at ho
    obtain ⟨hg,hs⟩ := hs.split
    rcases s with _|⟨u,s⟩
    ·
      rcases hw with ⟨i,hi,hw⟩
      · simpa [half,afterMarks,part,List.append_assoc] using path424 hr ha hb hc hd he hf hg hi hw
    obtain ⟨hu,hs⟩ := hs.split
    have hnext : Wide l h (w ++ part a b) ∨
      Wide l h (w ++ part a b ++ part c d) ∨
      Wide l h (w ++ part a b ++ part c d ++ part e f) ∨
      Wide l h (w ++ part a b ++ part c d ++ part e f ++ part g u) := by
      obtain ⟨i,hi,hw⟩ := hw
      exact path420 hr ha hb hc hd he hf hg hu hi hw
    rcases hnext with hx|hx|hx|hx
    · have hsub : Within l h (c::d::e::f::g::u::s) := (Within.cons hc (Within.cons hd (Within.cons he (Within.cons hf (Within.cons hg (Within.cons hu hs))))))
      have ho' : (c::d::e::f::g::u::s).length%2 = 1 := by simp only [List.length_cons] at ho ⊢; omega
      have htDone := ih hx hsub ho' (by simp only [List.length_cons] at hfuel ⊢; omega)
      simpa [half,afterMarks,part,List.append_assoc] using htDone
    · have hsub : Within l h (e::f::g::u::s) := (Within.cons he (Within.cons hf (Within.cons hg (Within.cons hu hs))))
      have ho' : (e::f::g::u::s).length%2 = 1 := by simp only [List.length_cons] at ho ⊢; omega
      have htDone := ih hx hsub ho' (by simp only [List.length_cons] at hfuel ⊢; omega)
      simpa [half,afterMarks,part,List.append_assoc] using htDone
    · have hsub : Within l h (g::u::s) := (Within.cons hg (Within.cons hu hs))
      have ho' : (g::u::s).length%2 = 1 := by simp only [List.length_cons] at ho ⊢; omega
      have htDone := ih hx hsub ho' (by simp only [List.length_cons] at hfuel ⊢; omega)
      simpa [half,afterMarks,part,List.append_assoc] using htDone
    · have hsub : Within l h (s) := hs
      have ho' : (s).length%2 = 1 := by simp only [List.length_cons] at ho ⊢; omega
      have htDone := ih hx hsub ho' (by simp only [List.length_cons] at hfuel ⊢; omega)
      simpa [half,afterMarks,part,List.append_assoc] using htDone

theorem room {s : List ℕ} {w : Word} (hr : Ratio l h) (hw : Wide l h w) (hs : Within l h s)
    (ho : s.length%2 = 1) :
    Feasible (w ++ half s ++ z (h+l)) :=
  roomAux s.length hr hw hs ho le_rfl

end HalfZero.Nine

namespace HalfZero.Nine
open Four Midpoint

variable {l h a b c d e f g i j x y n : ℕ} {w u v : Word} {s : List ℕ}

lemma trim (hw : Mix u v (z n ++ w)) :
    ∃ r t i j, Mix r t w ∧ i+j = n ∧ u = z i ++ r ∧ v = z j ++ t := by
  induction n generalizing u v with
  | zero => exact ⟨_,_,0,0,hw,rfl,rfl,rfl⟩
  | succ n ih =>
    change Mix u v (0::(z n ++ w)) at hw
    cases hw with
    | left hw =>
      obtain ⟨r,t,i,j,hr,hij,rfl,rfl⟩ := ih hw
      exact ⟨r,t,i+1,j,hr,by omega,rfl,rfl⟩
    | right hw =>
      obtain ⟨r,t,i,j,hr,hij,rfl,rfl⟩ := ih hw
      exact ⟨r,t,i,j+1,hr,by omega,rfl,rfl⟩

lemma tail_store (hw : Feasible (w ++ z n)) : ∃ q ≤ n, Store w q := by
  obtain ⟨t,ht⟩ := square_mix ((feasible_iff _).mp hw)
  rw [expand_append,double_z] at ht
  have hh := ht.rev
  rw [List.reverse_append,rev_z] at hh
  obtain ⟨r,s,i,j,hr,hij,he,hf⟩ := trim hh
  have heq := congrArg List.reverse (he.symm.trans hf)
  simp only [List.reverse_append,rev_z] at heq
  have hs := hr.rev
  rw [List.reverse_reverse] at hs
  rcases le_total i j with hu|hu
  · have eq : r.reverse = s.reverse ++ z (2*(n-i)) := by
      suffices hh : r.reverse ++ z i = (s.reverse ++ z (2*(n-i))) ++ z i from
        List.append_cancel_right hh
      rw [heq,List.append_assoc,← z_add,show 2*(n-i)+i = j from by omega]
    rw [eq] at hs
    exact ⟨n-i,by omega,_,hs⟩
  · have eq : s.reverse = r.reverse ++ z (2*(n-j)) := by
      suffices hh : s.reverse ++ z j = (r.reverse ++ z (2*(n-j))) ++ z j from
        List.append_cancel_right hh
      rw [← heq,List.append_assoc,← z_add,show 2*(n-j)+j = i from by omega]
    rw [eq] at hs
    exact ⟨n-j,by omega,_,hs.flip⟩

lemma meet_store (hw : Store w n) (hv : Store v n) : Feasible (w ++ v.reverse) := by
  obtain ⟨r,hr⟩ := hw
  obtain ⟨s,hs⟩ := hv
  have h := hr.app hs.rev.flip
  rw [List.reverse_append,rev_z,List.append_assoc] at h
  apply (feasible_iff _).mpr
  rw [expand_append,expand_rev]
  exact h.square

lemma meet (hw : Feasible (w ++ z n)) (hv : Interval v 0 j) (hn : n ≤ j) :
    Feasible (w ++ v.reverse) := by
  obtain ⟨q,hq,hw⟩ := tail_store hw
  exact meet_store hw (hv.2 q (Nat.zero_le _) (hq.trans hn))

lemma after_rev (s : List ℕ) : (afterMarks s).reverse = marks s.reverse := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    change (([1] ++ z a) ++ afterMarks s).reverse = _
    rw [List.reverse_append,ih,List.reverse_append,rev_z]
    simp only [List.reverse_cons,List.reverse_nil,List.nil_append,join_marks]
    simp [marks]

lemma half_split (p q r : List ℕ) :
    half (p ++ q ++ r.reverse) = afterMarks p ++ half q ++ (afterMarks r).reverse := by
  rw [after_rev]
  simp only [half,afterMarks,List.flatMap_append,List.append_assoc]
  rw [marks_after]
  rfl

end HalfZero.Nine

namespace HalfZero.Nine
open Four Midpoint

variable {l h a b c d e f g i j x y n D : ℕ} {w u v : Word} {s p q : List ℕ}

def Ring (s : List ℕ) := Rot Feasible (marks s)

lemma Ring.swap (hh : Ring (q++p)) : Ring (p++q) := by
  unfold Ring at *
  rw [join_marks] at hh ⊢
  exact rot_swap hh

lemma Ring.turn (hh : Ring (s++[a])) : Ring (a::s) := Ring.swap (p:=[a]) hh

lemma Ring.back (hh : Ring s.reverse) : Ring s := by
  unfold Ring at *
  rw [← after_rev] at hh
  obtain ⟨x,y,hxy,ht⟩ := hh
  have hh : Rot Feasible (afterMarks s) :=
    ⟨y.reverse,x.reverse,by simpa using congrArg List.reverse hxy,
      by simpa using rev_feasible (y++x) ht⟩
  rcases s with _ | ⟨a,s⟩
  · exact hh
  change Rot Feasible ((z a ++ [1]) ++ marks s)
  rw [List.append_assoc,marks_after,← List.append_assoc]
  apply rot_swap
  simpa [afterMarks,List.append_assoc] using hh

lemma Ring.mirror (hh : Ring (a::s.reverse)) : Ring (a::s) := by
  apply Ring.back
  rw [List.reverse_cons]
  exact Ring.swap (q:=[a]) hh

lemma seam (hd : D = x+y) (hw : Feasible (z x ++ half s ++ z y)) : Ring (D::s) := by
  subst D
  exact Four.turn x y s hw

lemma two (ha : a ≤ D) : Ring [D,a] := by
  have hh := finish (one (interval_start D) (b:=a) (by omega) 0) (by omega)
  apply seam (x:=D) (y:=0) rfl
  simpa [part,half,afterMarks,List.append_assoc] using hh

lemma four (ha : a ≤ D) (hc : c ≤ D) : Ring [D,a,b,c] := by
  have hx := one (interval_start (a-c)) (b:=a) (by omega) b
  have hh := finish (one hx (b:=c) (by omega) (D-(a-c))) (by omega)
  apply seam (x:=a-c) (y:=D-(a-c)) (by omega)
  simpa [part,half,afterMarks,List.append_assoc] using hh

lemma three_pairs (ha : a ≤ D+b+c) (he : e ≤ D+c+d)
    (hc : c ≤ a+b+d+e) (ht : a+e ≤ D+b+c+d) : Ring [D,a,b,c,d,e] := by
  have hx := one (interval_start (a-b-c)) (b:=a) (by omega) b
  have hy := one hx (b:=c) (by omega) d
  have hh := finish (one hy (b:=e) (by omega) (D-(a-b-c))) (by omega)
  apply seam (x:=a-b-c) (y:=D-(a-b-c)) (by omega)
  simpa [part,half,afterMarks,List.append_assoc] using hh

lemma opposite_large (ht : 2*D ≤ 9*l) (ha : l ≤ a) (hb : l ≤ b)
    (hd : l ≤ d) (hc : c ≤ D) (hu : a+b+d+e < c) (h : a ≤ e) :
    Ring [D,a,b,c,d,e] := by
  have hx := one (interval_start b) (b:=c) (by omega) d
  have hy := pack2 (l:=a) (a:=e) (b:=D) (c:=a) hx h le_rfl (by omega) (by omega) 0
  have hh := finish hy (by unfold lower; omega)
  apply Ring.turn
  apply Ring.turn
  apply seam (x:=b) (y:=0) rfl
  simpa [part,half,afterMarks,List.append_assoc] using hh

lemma six (ht : 2*D ≤ 9*l) (ha : l ≤ a ∧ a ≤ D) (hb : l ≤ b ∧ b ≤ D)
    (hc : l ≤ c ∧ c ≤ D) (hd : l ≤ d ∧ d ≤ D) (he : l ≤ e ∧ e ≤ D) :
    Ring [D,a,b,c,d,e] := by
  by_cases hu : c ≤ a+b+d+e
  · by_cases hf : a+e ≤ D+b+c+d
    · exact three_pairs (by omega) (by omega) hu hf
    apply Ring.turn
    exact three_pairs (by omega) (by omega) (by omega) (by omega)
  rcases le_total a e with h|h
  · exact opposite_large ht ha.1 hb.1 hd.1 hc.2 (by omega) h
  apply Ring.mirror
  exact opposite_large (b:=d) (d:=b) ht he.1 hd.1 hb.1 hc.2 (by omega) h

end HalfZero.Nine

namespace HalfZero.Nine
open Four

variable {l h a b c d e f g i j x y n D : ℕ} {w u v : Word} {s p q : List ℕ}

/- The two sides of the cut are built facing in opposite directions. -/
def side (x : ℕ) (s : List ℕ) := z x ++ afterMarks s

lemma side_pair (x a b : ℕ) : side x [a,b] = z x ++ part a b := by
  simp [side,afterMarks,part,List.append_assoc]

lemma side_empty (x : ℕ) : side x [] = z x := List.append_nil _

lemma wrap (he : D = x+y) (hw : Feasible (side x p ++ half s ++ z (h+l)))
    (hv : Interval (side y q) 0 (h+l)) :
    Ring (D::(p ++ s ++ q.reverse)) := by
  have hh := meet hw hv le_rfl
  apply seam he
  rw [half_split]
  simpa only [side,List.reverse_append,rev_z,List.append_assoc] using hh

lemma start_wide (hx : h ≤ x) : Wide l h (side x []) := by
  rw [side_empty]
  exact ⟨0,Nat.zero_le _,shorten (interval_start x) le_rfl (by omega) (by omega)⟩

lemma pair_wide (ht : a ≤ x+b+l) (hb : h ≤ a+b) (hh : h ≤ x+2*b) :
    Wide l h (side x [a,b]) := by
  rw [side_pair]
  exact wide (one (interval_start x) (b:=a) (by omega) b) (by omega) (by omega)

lemma pair_full (ht : a ≤ x+b) (hb : h+l ≤ a+b) :
    Interval (side x [a,b]) 0 (h+l) := by
  rw [side_pair]
  exact shorten (one (interval_start x) (b:=a) (by omega) b) (by omega) (by omega) (by omega)

lemma tripleStart (hr : Ratio l h) (hd : Bounds l h d) (_he : Bounds l h e)
    (hf : Bounds l h f) (hx : Bounds l h x) (ht : 4*l < d) (_hs : f+e < h)
    (ha : f ≤ a) :
    let D := h+2*l
    let k := min D d + min f x
    ∀ y, Interval (z a ++ part D f ++ part e d ++ part x y)
      (lower (D+f) e (d+x) k 0 a - y) (upper (D+f) e (d+x) 0 a + y) := by
  intro D k y
  unfold Bounds Ratio at *
  apply triple (interval_start a)
  · unfold D
    omega
  · omega

set_option maxHeartbeats 600000 in
lemma triple_wide (hr : Ratio l h) (hd : Bounds l h d) (he : Bounds l h e)
    (hf : Bounds l h f) (hx : Bounds l h x) (hy : Bounds l h y)
    (ht : 4*l < d) (hs : f+e < h) (ha : f ≤ a) (hg : x+e+l < d) :
    Wide l h (side a [h+2*l,f,e,d,x,y]) := by
  have hm := tripleStart hr hd he hf hx ht hs ha y
  have hh : side a [h+2*l,f,e,d,x,y] =
      z a ++ part (h+2*l) f ++ part e d ++ part x y := by
    simp [part,side,afterMarks,List.append_assoc]
  rw [hh]
  unfold Ratio Bounds at *
  refine wide hm (toDown (downPack ?_ ?_ ?_ ?_)) (toBoth (bothPack ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_))
  all_goals omega

lemma triple_end (hr : Ratio l h) (hd : Bounds l h d) (he : Bounds l h e)
    (hf : Bounds l h f) (hx : Bounds l h x) (ht : 4*l < d) (hs : f+e < h)
    (ha : f ≤ a) (hg : x+e+l < d) :
    Feasible (side a [] ++ half [h+2*l,f,e,d,x] ++ z (h+l)) := by
  have hm := tripleStart hr hd he hf hx ht hs ha (h+l)
  unfold Ratio Bounds at *
  have hh := finish hm (toZero (downPack (by omega) (by omega) (by omega) (by omega)))
  simpa [side,part,half,afterMarks,List.append_assoc] using hh

end HalfZero.Nine

namespace HalfZero.Nine
open Four

variable {l h a b c d e f g i j x y n D : ℕ} {w u v : Word} {s p q : List ℕ}

lemma Within.rev (hs : Within l h s) : Within l h s.reverse :=
  fun i hi => hs i (List.mem_reverse.mp hi)

lemma Within.snoc (hs : Within l h s) (ha : Bounds l h a) : Within l h (s++[a]) := by
  intro i hi
  simp only [List.mem_append,List.mem_singleton] at hi
  rcases hi with hi|rfl
  · exact hs i hi
  · exact ha

lemma Within.triple (hs : Within l h s) (ha : Bounds l h a) (hb : Bounds l h b)
    (hc : Bounds l h c) : Within l h (a::b::c::s) := .cons ha (.cons hb (.cons hc hs))

lemma across (hr : Ratio l h) (he : D = x+y)
    (ha : Wide l h (side x p)) (hb : Interval (side y q) 0 (h+l))
    (hs : Within l h s) (ho : s.length%2 = 1) :
    Ring (D::(p ++ s ++ q.reverse)) := wrap he (room hr ha hs ho) hb

def High (l a b : ℕ) := b+2*l < a
def Small (l h a b c : ℕ) := a+b < h ∧ 4*l < c

lemma first_side (hr : Ratio l h) (ha : Bounds l h a) (hb : Bounds l h b)
    (hc : Bounds l h c) (hs : Within l h s) (ho : s.length%2 = 0) :
    Ring ((h+2*l)::a::b::c::s) ∨ High l a b ∨ Small l h a b c := by
  by_cases hh : a ≤ 3*l
  · by_cases ht : h ≤ a+b ∨ c ≤ 4*l
    · left
      apply Ring.mirror
      apply seam (x:=h) (y:=2*l) rfl
      have hw : Strong l h (z h) := Or.inl (interval_start h)
      apply narrow hr hw (hs.triple ha hb hc).rev
      · simp only [List.length_reverse,List.length_cons]; omega
      · rw [List.reverse_reverse]
        exact ⟨hh,Or.inr ht⟩
    exact Or.inr (Or.inr ⟨by omega,by omega⟩)
  by_cases hx : High l a b
  · exact Or.inr (Or.inl hx)
  have hy : Interval (side (2*l) [a,b]) 0 (h+l) := by
    unfold High Ratio Bounds at *
    exact pair_full (by omega) (by omega)
  have h₀ : Wide l h (side h []) := start_wide le_rfl
  have hh := across hr (D:=h+2*l) rfl h₀ hy (Within.cons hc hs).rev
    (by simp only [List.length_reverse,List.length_cons]; omega)
  left
  apply Ring.mirror
  simpa [List.reverse_cons,List.append_assoc] using hh

lemma high_high (hr : Ratio l h) (ha : Bounds l h a) (hb : Bounds l h b)
    (hc : Bounds l h c) (hd : Bounds l h d) (he : Bounds l h e)
    (hf : Bounds l h f) (hs : Within l h s) (ho : s.length%2 = 1)
    (h₁ : High l a b) (h₂ : High l f e) :
    Ring ((h+2*l)::a::b::c::(s++[d,e,f])) := by
  have hu := (Within.cons hb (Within.cons hc ((hs.snoc hd).snoc he)))
  have hv := (Within.cons hd (hs.rev.snoc hc))
  have hr' := hr
  simp only [High,Ratio,Bounds] at ha hb hc hd he hf h₁ h₂ hr'
  by_cases hm : h+2*l+h ≤ a+f
  · have hw : Wide l h (side (a-(h+2*l-f)) []) := start_wide (by omega)
    have ht : Interval (side (h+2*l-f) [h+2*l,f]) 0 (h+l) :=
      pair_full (by omega) (by omega)
    have hh := across hr (D:=a) (by omega) hw ht hu (by simp; omega)
    apply Ring.turn
    simpa [List.append_assoc] using hh
  have hw : Wide l h (side (h+2*l-(a-b)) [f,e]) :=
    pair_wide (by omega) (by omega) (by omega)
  have ht : Interval (side (a-b) [a,b]) 0 (h+l) := pair_full (by omega) (by omega)
  have hh := across hr (D:=h+2*l) (by omega) hw ht hv (by simp; omega)
  apply Ring.mirror
  simpa [List.append_assoc,List.reverse_cons] using hh

lemma small_high (hr : Ratio l h) (ha : Bounds l h a) (hb : Bounds l h b)
    (hd : Bounds l h d) (he : Bounds l h e)
    (hf : Bounds l h f) (hs : Within l h s) (ho : s.length%2 = 1)
    (h₁ : Small l h a b c) (h₂ : High l f e) :
    Ring ((h+2*l)::a::b::c::(s++[d,e,f])) := by
  have hu := Within.cons he (Within.cons hd hs.rev)
  have hr' := hr
  simp only [Small,High,Ratio,Bounds] at ha hb hd he hf h₁ h₂ hr'
  have hw : Wide l h (side a [h+2*l,f]) := pair_wide (by omega) (by omega) (by omega)
  have ht : Interval (side 0 [b,c]) 0 (h+l) := pair_full (by omega) (by omega)
  have hh := across hr (D:=a) rfl hw ht hu (by simp; omega)
  apply Ring.turn
  apply Ring.mirror
  simpa [List.append_assoc,List.reverse_cons] using hh

end HalfZero.Nine

namespace HalfZero.Nine
open Four

variable {l h a b c d e f g i j x y n D : ℕ} {s p q : List ℕ}

lemma Within.peel (hs : Within l h (s++[x])) : Within l h s ∧ Bounds l h x :=
  ⟨fun i hi => hs i (by simp [hi]),hs x (by simp)⟩

lemma small_small (hr : Ratio l h) (ha : Bounds l h a) (hb : Bounds l h b)
    (hc : Bounds l h c) (hd : Bounds l h d) (he : Bounds l h e)
    (hf : Bounds l h f) (hs : Within l h s) (ho : s.length%2 = 1)
    (h₁ : Small l h a b c) (h₂ : Small l h f e d) (haf : f ≤ a) :
    Ring ((h+2*l)::a::b::c::(s++[d,e,f])) := by
  have ht : Interval (side 0 [b,c]) 0 (h+l) := by
    unfold Small Ratio Bounds at *
    exact pair_full (by omega) (by omega)
  induction s using List.reverseRecOn with
  | nil => simp at ho
  | append_singleton s x _ =>
    obtain ⟨hs,hx⟩ := hs.peel
    by_cases hg : d ≤ x+e+l
    · have hw : Wide l h (side e [d,x]) := by
        unfold Small Ratio Bounds at *
        exact pair_wide (by omega) (by omega) (by omega)
      have hk : Interval (side 0 [f,h+2*l]) 0 (h+l) := by
        unfold Ratio Bounds at *
        exact pair_full (by omega) (by omega)
      have hu := ((hs.rev.snoc hc).snoc hb).snoc ha
      have hh := across hr (D:=e) rfl hw hk hu (by simp at ho ⊢; omega)
      have hv : Ring (f::e::d::x::(s.reverse++[c,b,a,h+2*l])) := by
        apply Ring.turn
        simpa [List.append_assoc] using hh
      apply Ring.back
      simpa [List.append_assoc,List.reverse_cons] using hv
    apply Ring.turn
    apply Ring.mirror
    induction s using List.reverseRecOn with
    | nil =>
      have hw := triple_end hr hd he hf hx h₂.2 h₂.1 haf (lt_of_not_ge hg)
      have hh := wrap (D:=a) rfl hw ht
      simpa [List.append_assoc,List.reverse_cons] using hh
    | append_singleton s y _ =>
      obtain ⟨hs,hy⟩ := hs.peel
      have hw := triple_wide hr hd he hf hx hy h₂.2 h₂.1 haf (lt_of_not_ge hg)
      have hh := across hr (D:=a) rfl hw ht hs.rev (by simp at ho ⊢; omega)
      simpa [List.append_assoc,List.reverse_cons] using hh

lemma flip_sides (hh : Ring (D::f::e::d::(s.reverse++[c,b,a]))) :
    Ring (D::a::b::c::(s++[d,e,f])) := by
  apply Ring.mirror
  simpa [List.append_assoc,List.reverse_cons] using hh

lemma both_sides (hr : Ratio l h) (ha : Bounds l h a) (hb : Bounds l h b)
    (hc : Bounds l h c) (hd : Bounds l h d) (he : Bounds l h e)
    (hf : Bounds l h f) (hs : Within l h s) (ho : s.length%2 = 1) :
    Ring ((h+2*l)::a::b::c::(s++[d,e,f])) := by
  have hv : s.reverse.length%2 = 1 := by simpa using ho
  have left := first_side hr ha hb hc (s:=s++[d,e,f])
    (by simpa [List.append_assoc] using ((hs.snoc hd).snoc he).snoc hf) (by simp; omega)
  have right := first_side hr hf he hd (s:=s.reverse++[c,b,a])
    (by simpa [List.append_assoc] using ((hs.rev.snoc hc).snoc hb).snoc ha) (by simp; omega)
  rcases left with hh | hh
  · exact hh
  rcases right with hk | hk
  · exact flip_sides hk
  rcases hh with hh | hh <;> rcases hk with hk | hk
  · exact high_high hr ha hb hc hd he hf hs ho hh hk
  · exact flip_sides (small_high hr hf he hc hb ha hs.rev hv hk hh)
  · exact small_high hr ha hb hd he hf hs ho hh hk
  rcases le_total f a with ht|ht
  · exact small_small hr ha hb hc hd he hf hs ho hh hk ht
  · exact flip_sides (small_small hr hf he hd hc hb ha hs.rev hv hk hh ht)

end HalfZero.Nine

namespace HalfZero.Nine
open Midpoint Offset OMA.S_shuffle_square_two_cuts

variable {l h a b c d e f g i j x y n D : ℕ} {s p q : List ℕ}

lemma at_max (hr : Ratio l h) (hs : Within l h s) (ho : s.length%2 = 1) :
    Ring ((h+2*l)::s) := by
  rcases s with _|⟨a,s⟩
  · simp at ho
  obtain ⟨ha,hs⟩ := hs.split
  rcases s with _|⟨b,s⟩
  · exact two ha.2
  obtain ⟨hb,hs⟩ := hs.split
  rcases s with _|⟨c,s⟩
  · simp at ho
  obtain ⟨hc,hs⟩ := hs.split
  have hh := hs.rev
  rw [← List.reverse_reverse s] at ho ⊢
  generalize s.reverse = t at hh ho ⊢
  rcases t with _|⟨f,t⟩
  · exact four ha.2 hc.2
  obtain ⟨hf,hh⟩ := hh.split
  rcases t with _|⟨e,t⟩
  · simp at ho
  obtain ⟨he,hh⟩ := hh.split
  rcases t with _|⟨d,t⟩
  · exact six (l:=l) (by unfold Ratio at hr; omega) ha hb hc he hf
  obtain ⟨hd,hh⟩ := hh.split
  have hh' := both_sides hr ha hb hc hd he hf hh.rev (by simp at ho ⊢; omega)
  simpa [List.reverse_cons,List.append_assoc] using hh'

theorem circular (g : List ℕ) (l : ℕ) (hu : ∀ i ∈ g, l ≤ i ∧ 2*i ≤ 9*l)
    (he : Even g.length) : Rot Feasible (marks g) := by
  by_cases hn : g = []
  · subst g
    exact ⟨[],[],rfl,all_zero 0⟩
  obtain ⟨d,hd,hmax⟩ := maximum g hn
  have hu' := hu d hd
  by_cases h₀ : d ≤ 4*l
  · exact Four.circular g l (fun i hi => ⟨(hu i hi).1,(hmax i hi).trans h₀⟩) he
  let h := d-2*l
  have hr : Ratio l h := by unfold Ratio h; omega
  have hD : d = h+2*l := by unfold h; omega
  obtain ⟨p,q,rfl⟩ := List.append_of_mem hd
  change Ring (p++d::q)
  apply Ring.swap
  rw [List.cons_append,hD]
  apply at_max hr
  · intro i hi
    have hh : i ∈ p++d::q := by simp at hi ⊢; tauto
    exact ⟨(hu i hh).1,(hmax i hh).trans hD.le⟩
  · rw [Nat.even_iff] at he
    simp only [List.length_append,List.length_cons] at he ⊢
    omega

theorem circular_word (w : Word) (g : List ℕ) (l : ℕ)
    (hw : Rot (fun u => u = marks g) w)
    (hu : ∀ i ∈ g, l ≤ i ∧ 2*i ≤ 9*l) (he : Even (w.count 1)) :
    Rot Feasible w := by
  obtain ⟨a,b,rfl,hg⟩ := hw
  change b ++ a = marks g at hg
  have ho : Even g.length := by
    rw [← marks_sum,← hg,List.count_append,Nat.add_comm,← List.count_append]
    exact he
  have hh := circular g l hu ho
  rw [← hg] at hh
  exact rot_swap hh

theorem strict (g : List ℕ) (l : ℕ) (hl : 0 < l)
    (hu : ∀ i ∈ g, l ≤ i ∧ 2*i < 9*l)
    (ho : Even g.length) (hz : Even ((marks g).count 0)) :
    Rot IsShuffleSquare (marks g) := by
  refine rotate_back 7 (by decide) (fun i hi => hl.trans_le (hu i hi).1) hz ?_
  apply circular _ (7*l-1) _ (by simpa using ho)
  intro x hx
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  have := hu i hi
  unfold shave
  omega

theorem strict_word (w : Word) (g : List ℕ) (l : ℕ) (hl : 0 < l)
    (hw : Rot (fun u => u = marks g) w)
    (hu : ∀ i ∈ g, l ≤ i ∧ 2*i < 9*l) (he : ∀ i, Even (w.count i)) :
    Rot IsShuffleSquare w := by
  obtain ⟨a,b,rfl,hg⟩ := hw
  change b ++ a = marks g at hg
  have hc (i : Bit) : Even ((marks g).count i) := by
    rw [← hg,List.count_append,Nat.add_comm,← List.count_append]
    exact he i
  have hh := strict g l hl hu (by rw [← marks_sum]; exact hc 1) (hc 0)
  rw [← hg] at hh
  exact rot_swap hh

end HalfZero.Nine
