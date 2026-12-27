import OddOffset

/-! # Inserting fewer zeros than the repeat factor -/

namespace HalfZero.Noise
open Flex

variable {a b c u v w : Word} {d r t l : ℕ} {s e : Label} {L : Ledger}

/-- Insert exactly t extra zeros into w without changing the order. -/
inductive Extra : ℕ → Word → Word → Prop
  | start : Extra 0 [] []
  | keep (x : Bit) {t : ℕ} {w u : Word} : Extra t w u → Extra t (x::w) (x::u)
  | add {t : ℕ} {w u : Word} : Extra t w u → Extra (t+1) w (0::u)

lemma Extra.append (h : Extra t w u) (g : Extra r a b) :
    Extra (t+r) (w ++ a) (u ++ b) := by
  induction h with
  | start => simpa
  | keep x h ih => exact ih.keep x
  | add h ih => rw [Nat.add_right_comm]; exact ih.add

lemma Extra.rev (h : Extra t w u) : Extra t w.reverse u.reverse := by
  induction h with
  | start => exact .start
  | keep x h ih =>
    rw [List.reverse_cons,List.reverse_cons]
    exact ih.append (.keep x .start)
  | add h ih =>
    rw [List.reverse_cons]
    simpa only [List.append_nil] using ih.append (.add .start)

lemma Extra.split (h : Extra t w (a ++ b)) :
    ∃ i j p q, t = i+j ∧ w = p ++ q ∧ Extra i p a ∧ Extra j q b := by
  generalize he : a ++ b = u at h
  induction h generalizing a with
  | start =>
    obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp he
    exact ⟨0,0,[],[],rfl,rfl,.start,.start⟩
  | @keep x t w u h ih =>
    cases a with
    | nil =>
      rw [List.nil_append] at he
      subst b
      exact ⟨0,t,[],x::w,(Nat.zero_add _).symm,rfl,.start,h.keep x⟩
    | cons y a =>
      obtain ⟨hy,ht⟩ := List.cons.inj he
      subst y
      obtain ⟨i,j,p,q,rfl,rfl,hp,hq⟩ := ih ht
      exact ⟨i,j,x::p,q,rfl,rfl,hp.keep x,hq⟩
  | @add t w u h ih =>
    cases a with
    | nil =>
      rw [List.nil_append] at he
      subst b
      exact ⟨0,t+1,[],w,(Nat.zero_add _).symm,rfl,.start,h.add⟩
    | cons y a =>
      obtain ⟨hy,ht⟩ := List.cons.inj he
      subst y
      obtain ⟨i,j,p,q,rfl,rfl,hp,hq⟩ := ih ht
      exact ⟨i+1,j,p,q,by omega,rfl,hp.add,hq⟩

lemma Extra.three (h : Extra t w (a ++ b ++ c)) :
    ∃ i j k p q r, t = i+j+k ∧ w = p ++ q ++ r ∧
       Extra i p a ∧ Extra j q b ∧ Extra k r c := by
  obtain ⟨l,k,u,r,rfl,rfl,hu,hr⟩ := h.split
  obtain ⟨i,j,p,q,rfl,rfl,hp,hq⟩ := hu.split
  exact ⟨i,j,k,p,q,r,rfl,rfl,hp,hq,hr⟩

lemma Extra.restrict (h : Extra t w u) (g : Sweep s u e L) :
    ∃ M, Sweep s w e M ∧ ∀ p : Price, cheap p → total L p ≤ total M p + t := by
  induction h generalizing s L with
  | start => exact ⟨_,g,by simp⟩
  | @keep x t w u h ih =>
    obtain ⟨f,A,B,hA,hB,rfl⟩ := Sweep.cut (a:=[x]) (b:=u) g
    obtain ⟨C,hC,hc⟩ := ih hB
    refine ⟨_,hA.append hC,?_⟩
    intro p hp
    rw [total_append,total_append]
    specialize hc p hp
    omega
  | @add t w u h ih =>
    obtain ⟨f,A,B,hA,hB,rfl⟩ := Sweep.cut (a:=[0]) (b:=u) g
    rcases remove_last (w:=[]) (x:=0) hA with ⟨_,D,rfl,hD⟩|⟨he,_⟩
    · obtain ⟨C,hC,hc⟩ := ih hB
      refine ⟨_,hD.append hC,?_⟩
      intro p hp
      rw [total_append,total_append]
      have h₀ : total (f::D) p = revenue f p + total D p := rfl
      have := price_bounds f hp
      specialize hc p hp
      omega
    · contradiction

/-- All prices lose at most the same allowance t. -/
def Soft (t : ℕ) (w : Word) : Prop :=
  ∃ k L, Sweep (0,0) w (k,k) L ∧ ∀ p : Price, cheap p → -(t:ℤ) ≤ total L p

lemma Extra.soft (h : Extra t w u) (g : Feasible u) : Soft t w := by
  obtain ⟨k,L,hL,hp⟩ := copy g
  obtain ⟨M,hM,ht⟩ := h.restrict hL
  refine ⟨k,M,hM,?_⟩
  intro p h
  specialize hp p h
  specialize ht p h
  omega

lemma divide {x : ℤ} (hd : t < d) (h : -(t:ℤ) ≤ d*x) : 0 ≤ x := by
  by_contra! h'
  have hx : x ≤ -1 := by omega
  have hh := mul_le_mul_of_nonneg_left hx (Int.natCast_nonneg d)
  omega

lemma Soft.shrink (h : Soft t (stretch d w)) (hd : t < d) : Feasible w := by
  obtain ⟨k,L,hL,hp⟩ := h
  obtain ⟨M,hM,ht⟩ := hL.shrink
  apply hM.finish
  intro p hh
  apply divide hd
  rw [← ht]
  exact hp p hh

end HalfZero.Noise

namespace HalfZero.Noise
open Flex

variable {a b c u v w : Word} {d r t l n m i j : ℕ}

def SoftTrial (l : ℕ) (a b c : Word) (n m : ℕ) : Prop :=
  ∃ (x y : Label) (k : ℕ) (L M N : Ledger),
    Sweep (0,0) c x L ∧ Sweep x b y M ∧ Sweep y a (k,k) N ∧
    ∀ p, cheap p →
      -(l:ℤ) ≤ total (L ++ M ++ N) p +
        (n:ℤ)*max (revenue x p) (revenue (k,k) p) +
        (m:ℤ)*max (revenue y p) (revenue (0,0) p)

def SoftFlip (l : ℕ) (a b c : Word) (n m : ℕ) : Prop :=
  ∃ i j r t : ℕ, n = i+j ∧ m = r+t ∧
    Soft l ((z t ++ c) ++ (z i ++ b ++ z r) ++ (a ++ z j))

theorem SoftFlip.test (h : SoftFlip l a b c n m) : SoftTrial l a b c n m := by
  obtain ⟨i,j,r,t,rfl,rfl,ht⟩ := h
  obtain ⟨k,Y,g,hg⟩ := ht
  simp only [← List.append_assoc] at g
  obtain ⟨_,g₁,rfl⟩ := g.peel
  obtain ⟨y,_,N,g₂,hN,rfl⟩ := g₁.cut
  obtain ⟨_,g₃,rfl⟩ := g₂.peel
  obtain ⟨x,_,M,g₄,hM,rfl⟩ := g₃.cut
  obtain ⟨_,g₅,rfl⟩ := g₄.peel
  obtain ⟨_,_,L,g₆,hL,rfl⟩ := g₅.cut
  obtain ⟨rfl,rfl⟩ := g₆.just_zeros
  refine ⟨x,y,k,L,M,N,hL,hM,hN,?_⟩
  intro p hp
  have ha := hg p hp
  simp only [total_append,total_blank] at ha ⊢
  have t₁ := taxed i j (revenue x p) (revenue (k,k) p)
  have t₂ := taxed r t (revenue y p) (revenue (0,0) p)
  omega

theorem lower (hd : l < d)
    (h : SoftFlip l (stretch d a) (stretch d b) (stretch d c) (d*n) (d*m)) :
    Flip a b c n m := by
  obtain ⟨x,y,k,L,M,N,hL,hM,hN,hp⟩ := h.test
  obtain ⟨U,hu,tu⟩ := hL.shrink
  obtain ⟨V,hv,tv⟩ := hM.shrink
  obtain ⟨W,hw,tw⟩ := hN.shrink
  apply Trial.realize
  refine ⟨x,y,k,U,V,W,hu,hv,hw,?_⟩
  intro p h
  have g := hp p h
  simp only [total_append,tu,tv,tw,Nat.cast_mul,mul_assoc,← mul_add] at g
  simp only [total_append]
  exact divide hd g

lemma soft_average {i j r : ℕ} (ht : l < i+j+r) {t x y z : ℤ}
    (h : -(l:ℤ) ≤ (↑(i+j+r : ℕ) : ℤ)*t + i*x + j*y + r*z) :
    0 ≤ t+x ∨ 0 ≤ t+y ∨ 0 ≤ t+z := by
  by_contra! h'
  obtain ⟨hx,hy,hz⟩ := h'
  have hu : (i:ℤ)*(t+x) ≤ i*(-1 : ℤ) := mul_le_mul_of_nonneg_left (by omega) (by positivity)
  have hv : (j:ℤ)*(t+y) ≤ j*(-1 : ℤ) := mul_le_mul_of_nonneg_left (by omega) (by positivity)
  have hw : (r:ℤ)*(t+z) ≤ r*(-1 : ℤ) := mul_le_mul_of_nonneg_left (by omega) (by positivity)
  simp only [mul_add,mul_neg_one,Nat.cast_add,add_mul] at hu hv hw h
  omega

lemma one_block (hd : l < d) (he : d = i+j+r)
    (ht : Soft l ((z i ++ stretch d c) ++ z j ++ (stretch d a ++ z r))) :
    Backwards (a ++ [0] ++ c) := by
  obtain ⟨k,Y,g,hg⟩ := ht
  simp only [← List.append_assoc] at g
  obtain ⟨_,g₁,rfl⟩ := g.peel
  obtain ⟨x,_,M,g₂,hM,rfl⟩ := g₁.cut
  obtain ⟨_,g₃,rfl⟩ := g₂.peel
  obtain ⟨_,_,L,g₄,hL,rfl⟩ := g₃.cut
  obtain ⟨rfl,rfl⟩ := g₄.just_zeros
  obtain ⟨U,hu,h₁⟩ := hL.shrink
  obtain ⟨V,hv,h₂⟩ := hM.shrink
  let G : Option Bool → Label
    | none => (0,0)
    | some false => x
    | some true => (k,k)
  have pay : ∀ p : Price, cheap p → ∃ t, 0 ≤ total (V ++ U) p + revenue (G t) p := by
    intro p hp
    have e := hg p hp
    simp only [total_append,total_blank,h₁,h₂] at e
    have h' : -(l:ℤ) ≤ (↑(i+j+r : ℕ):ℤ)*total (V ++ U) p + i*revenue (0,0) p
        + j*revenue x p + r*revenue (k,k) p := by
      rw [← he,total_append,mul_add]
      omega
    rcases soft_average (l:=l) (by omega) h' with t|t|t
    · exact ⟨none,t⟩
    · exact ⟨some false,t⟩
    · exact ⟨some true,t⟩
  obtain ⟨t,tgood⟩ := last_offer (V ++ U) G (Or.inr ⟨none,rfl⟩) pay
  rcases t with _|(_|_)
  · refine ⟨a,[],[0] ++ c,by simp [List.append_assoc],?_⟩
    rw [List.append_nil]
    apply (((blank (0,0) 1).append hu).append hv).finish
    intro p _
    have := tgood p
    change 0 ≤ total (V ++ U) p + revenue (0,0) p at this
    simpa only [List.append_assoc,total_append,total_blank,Nat.cast_one,one_mul,add_assoc] using this
  · refine ⟨a,[0],c,rfl,?_⟩
    apply (hu.zero.append hv).finish
    intro p _
    have := tgood p
    change 0 ≤ total (V ++ U) p + revenue x p at this
    rw [total_append] at this ⊢
    change 0 ≤ total V p + (revenue x p + total U p)
    omega
  · refine ⟨a ++ [0],[],c,by simp,?_⟩
    rw [List.append_nil,← List.append_assoc]
    apply (hu.append hv).zero.finish
    intro p _
    have := tgood p
    change 0 ≤ total (V ++ U) p + revenue (k,k) p at this
    change 0 ≤ revenue (k,k) p + total (V ++ U) p
    omega

def SoftBack (l : ℕ) (w : Word) : Prop :=
  ∃ a b c, w = a ++ b ++ c ∧ Soft l (c ++ b ++ a)

theorem SoftBack.down (hd : l < d) (h : SoftBack l (stretch d w)) : Backwards w := by
  obtain ⟨a,b,c,he,ht⟩ := h
  rw [List.append_assoc] at he
  obtain ⟨p,q,e,i,j,he,hp,ha,hbc,hs⟩ := inner_cut he
  rcases List.append_eq_append_iff.mp hbc.symm with ⟨B,hb,hq⟩|⟨B,hb,hq⟩
  · obtain ⟨u,v,f,r,t,_,hv,hB,hc,hf⟩ := inner_cut hq
    have hg : SoftFlip l (stretch d p) (stretch d u) (stretch d v) (d*e) (d*f) := by
      refine ⟨j,i,r,t,by omega,hf,?_⟩
      rw [ha,hb,hB,hc] at ht
      simpa only [List.append_assoc] using ht
    rw [hp,hv]
    simpa only [List.append_assoc] using (lower hd hg).backwards
  · obtain ⟨r,t,rfl,rfl,hj⟩ := zero_split hb
    rw [ha,hq] at ht
    rw [hp]
    rcases (show e = 0 ∨ e = 1 from by omega) with rfl|rfl
    · have h₁ : i = 0 := by omega
      have h₂ : r = 0 := by omega
      have h₃ : t = 0 := by omega
      refine ⟨p,[],q,by rfl,?_⟩
      apply Soft.shrink (t:=l) (d:=d) _ hd
      simpa only [stretch_append,show stretch d [] = [] from rfl,h₁,h₂,h₃,
        show z 0 = [] from rfl,List.append_nil,List.nil_append] using ht
    · exact one_block (i:=t) (j:=r) (r:=i) hd (by omega) ht

lemma Extra.reorder (h : Extra l w u) (g : Backwards u) : SoftBack l w := by
  obtain ⟨a,b,c,rfl,ht⟩ := g
  obtain ⟨i,j,k,p,q,r,rfl,rfl,hp,hq,hr⟩ := h.three
  refine ⟨p,q,r,rfl,?_⟩
  rw [show i+j+k = k+j+i by omega]
  exact ((hr.append hq).append hp).soft ht

theorem reverse_pieces (hd : l < d) (h : Extra l (stretch d w) u)
    (g : Backwards u) : Backwards w := (h.reorder g).down hd

end HalfZero.Noise

namespace HalfZero.Noise
open Flex

variable {a b c u v w : Word} {d r t l n m i j : ℕ}

def SoftFront (l : ℕ) (a b c : Word) (n r t : ℕ) : Prop :=
  ∃ i j : ℕ, n = i+j ∧
    Soft l ((z j ++ b ++ z r) ++ (a ++ z i) ++ (z t ++ c))

def SoftBill (l : ℕ) (a b c : Word) (n r t : ℕ) : Prop :=
  ∃ (x y : Label) (k : ℕ) (L M N : Ledger),
    Sweep (0,0) b x L ∧ Sweep x a y M ∧ Sweep y c (k,k) N ∧
    ∀ p, cheap p →
      -(l:ℤ) ≤ total (L ++ M ++ N) p + (n:ℤ)*max (revenue y p) (revenue (0,0) p)
          + (r:ℤ)*revenue x p + (t:ℤ)*revenue y p

lemma SoftFront.test (h : SoftFront l a b c n r t) : SoftBill l a b c n r t := by
  obtain ⟨i,j,rfl,ht⟩ := h
  obtain ⟨k,Y,g,hg⟩ := ht
  simp only [← List.append_assoc] at g
  obtain ⟨y,_,N,g₁,hN,rfl⟩ := g.cut
  obtain ⟨_,g₂,rfl⟩ := g₁.peel
  obtain ⟨_,g₃,rfl⟩ := g₂.peel
  obtain ⟨x,_,M,g₄,hM,rfl⟩ := g₃.cut
  obtain ⟨_,g₅,rfl⟩ := g₄.peel
  obtain ⟨_,_,L,g₆,hL,rfl⟩ := g₅.cut
  obtain ⟨rfl,rfl⟩ := g₆.just_zeros
  refine ⟨x,y,k,L,M,N,hL,hM,hN,?_⟩
  intro p hp
  have ha := hg p hp
  simp only [total_append,total_blank] at ha ⊢
  have hu := taxed i j (revenue y p) (revenue (0,0) p)
  omega

def SoftPrefix (l : ℕ) (w : Word) : Prop :=
  ∃ a b c, w = a ++ b ++ c ∧ Soft l (b ++ a ++ c)

/-- Eliminating the positions of both cuts before shrinking permits
the full allowance up to one less than the dilation. -/
theorem SoftFront.down (hd : l < d) (he : d*m = r+t)
    (h : SoftFront l (stretch d a) (stretch d b) (stretch d c) (d*n) r t) :
    ∃ i j : ℕ, 2*m = i+j ∧ Front (stretch 2 a) (stretch 2 b) (stretch 2 c) (2*n) i j := by
  obtain ⟨x,y,k,L,M,N,hL,hM,hN,pay⟩ := h.test
  obtain ⟨U,hu,tu⟩ := hL.shrink
  obtain ⟨V,hv,tv⟩ := hM.shrink
  obtain ⟨W,hw,tw⟩ := hN.shrink
  have ha : Affordable (baseCost (U ++ V ++ W) n y) x y m := by
    intro p hp
    have g := pay p hp
    have tax := taxed r t (revenue x p) (revenue y p)
    rw [← he] at tax
    have h' : -(l:ℤ) ≤ total (L ++ M ++ N) p +
        (↑(d*n):ℤ)*max (revenue y p) (revenue (0,0) p) +
        (↑(d*m):ℤ)*max (revenue x p) (revenue y p) := by omega
    apply divide hd
    simp only [baseCost,total_append,tu,tv,tw,Nat.cast_mul,mul_assoc,← mul_add] at h' ⊢
    exact h'
  obtain ⟨i,j,hij,hh⟩ := pair_lengths _ _ _ _ _ ha
  obtain ⟨L',hL',tL⟩ := hu.grow 2
  obtain ⟨M',hM',tM⟩ := hv.grow 2
  obtain ⟨N',hN',tN⟩ := hw.grow 2
  refine ⟨i,j,hij,Bill.realize ⟨x,y,k,L',M',N',hL',hM',hN',?_⟩⟩
  intro p _
  simpa only [total_append,tL,tM,tN,Nat.cast_mul,Nat.cast_ofNat,mul_assoc,← mul_add] using hh p

lemma glide (hd : l < d)
    (he : d*m = r+t)
    (h : SoftFront l (stretch d a) (stretch d b) (stretch d c) (d*n) r t) :
    Prefix (stretch 2 (a ++ z n ++ b ++ z m ++ c)) := by
  obtain ⟨i,j,hij,g⟩ := h.down hd he
  simp only [stretch_append,stretch_gap]
  exact g.prefix hij

theorem SoftPrefix.down (hd : l < d)
    (h : SoftPrefix l (stretch d w)) : Prefix (stretch 2 w) := by
  obtain ⟨a,b,c,he,ht⟩ := h
  rw [List.append_assoc] at he
  obtain ⟨p,q,e,i,j,_,hp,ha,hbc,hsum⟩ := inner_cut he
  rcases List.append_eq_append_iff.mp hbc.symm with ⟨B,hb,hq⟩|⟨B,hb,hq⟩
  · obtain ⟨u,v,f,r,t,_,hv,hB,hc,hft⟩ := inner_cut hq
    have hg : SoftFront l (stretch d p) (stretch d u) (stretch d v) (d*e) r t := by
      refine ⟨i,j,hsum,?_⟩
      rw [ha,hb,hB,hc] at ht
      simpa only [List.append_assoc] using ht
    rw [hp,hv]
    simpa only [List.append_assoc] using glide hd hft hg
  · obtain ⟨r,t,rfl,rfl,hj⟩ := zero_split hb
    rw [ha,hq] at ht
    have hg : SoftFront l (stretch d p) (stretch d []) (stretch d q) (d*e) 0 0 := by
      refine ⟨i+t,r,by omega,?_⟩
      rw [z_add]
      simpa only [show stretch d [] = [] from rfl,show z 0 = [] from rfl,
        List.append_nil,List.nil_append,List.append_assoc] using ht
    rw [hp]
    simpa only [show z 0 = [] from rfl,List.append_nil] using
      glide (m:=0) hd (by simp) hg

lemma Extra.front (h : Extra l w u) (g : Prefix u) : SoftPrefix l w := by
  obtain ⟨a,b,c,rfl,ht⟩ := g
  obtain ⟨i,j,k,p,q,r,rfl,rfl,hp,hq,hr⟩ := h.three
  refine ⟨p,q,r,rfl,?_⟩
  rw [Nat.add_comm i j]
  exact ((hq.append hp).append hr).soft ht

/-- Both cuts may be anywhere, including in the extra letters. -/
theorem arbitrary (h : Extra l (stretch d w) u) (hd : l < d)
    (g : Blocks Feasible u) : Blocks Feasible (stretch 2 w) := by
  rw [classify] at g ⊢
  rcases g with h₁|h₂|h₃
  · exact Or.inl ((h.front h₁).down hd)
  · have hr := h.rev
    rw [← stretch_rev] at hr ⊢
    exact Or.inr (Or.inl ((hr.front h₂).down hd))
  · exact Or.inr (Or.inr ((reverse_pieces hd h h₃).grow 2))

end HalfZero.Noise

namespace HalfZero.Noise
open Flex Offset OMA.S_shuffle_square_two_cuts OMA.R_shuffle_square_two_cuts_R2

variable {a b c u v w : Word} {d r t l : ℕ}

lemma add_ones (w : Word) : Extra (w.count 1) w (trail w) := by
  induction w with
  | nil => exact .start
  | cons x w ih =>
    fin_cases x
    · change Extra ((0 :: w).count 1) (0 :: w) (0 :: trail w)
      simpa using ih.keep 0
    · change Extra ((1 :: w).count 1) (1 :: w) (1 :: 0 :: trail w)
      simpa using ih.add.keep 1

lemma marks_left (d : ℕ) (w : Word) : (stretch d w).count 1 = w.count 1 := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w x ih =>
    rw [stretch_append,List.count_append,List.count_append,ih]
    rcases (show x = 0 ∨ x = 1 from by fin_cases x <;> decide) with rfl|rfl
    · rw [stretch_zero,Window.z1]
      rfl
    · rw [stretch_first]

lemma size (w : Word) : w.length = w.count 0 + w.count 1 := by
  induction w with
  | nil => rfl
  | cons x w ih => fin_cases x <;> simp <;> omega

lemma length_even (d : ℕ) (h : ∀ i, Even (w.count i)) : Even (stretch d w).length := by
  rw [size,scale_count,marks_left]
  exact ((h 0).mul_left d).add (h 1)

lemma same_count (a b c : Word) (σ : Equiv.Perm (Fin 3)) (x : Bit) :
    (List.ofFn fun i => ![a,b,c] (σ i)).flatten.count x = (a ++ b ++ c).count x := by
  simp only [List.ofFn_succ,List.ofFn_zero,List.flatten_cons,List.flatten_nil,
    List.count_append,List.count_nil]
  have e := six_orders (σ 0) (σ 1) (σ 2) (σ.injective.ne (by decide))
      (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
  rcases e with ⟨i,j,k⟩|⟨i,j,k⟩|⟨i,j,k⟩|⟨i,j,k⟩|⟨i,j,k⟩|⟨i,j,k⟩ <;>
    simp [i,j,k,add_assoc,add_comm,add_left_comm]

/-- Every gap between ones in this word has at least one zero. -/
def spaced (d : ℕ) (w : Word) := trail (stretch d w)

lemma spacing (d : ℕ) (w : Word) : Extra (w.count 1) (stretch d w) (spaced d w) := by
  simpa only [marks_left,spaced] using add_ones (stretch d w)

/-- The price condition on one fixed word has an ordinary test on
a word in which every one is followed by a zero. -/
theorem fixed_word (h : ∀ i, Even (w.count i)) (hd : w.count 1 < d) :
    Feasible w ↔ IsShuffleSquare (spaced d w) := by
  constructor
  · intro hw
    exact trail_square _ (grow_feasible d hw) (length_even d h)
  · intro hw
    exact ((spacing d w).soft (feasible_of_square hw)).shrink hd

theorem aligned (h : ∀ i, Even (w.count i)) (hd : w.count 1 < d) :
    Blocks Feasible w ↔ Blocks (fun u => IsShuffleSquare (spaced d u)) w := by
  constructor <;> rintro ⟨a,b,c,rfl,σ,hf⟩
  · refine ⟨a,b,c,rfl,σ,(fixed_word ?_ ?_).mp hf⟩
    · intro i
      rw [same_count]
      exact h i
    · rwa [same_count]
  · refine ⟨a,b,c,rfl,σ,(fixed_word ?_ ?_).mpr hf⟩
    · intro i
      rw [same_count]
      exact h i
    · rwa [same_count]

theorem h1_aligned : H1 ↔ ∀ w : Word, (∀ i, Even (w.count i)) →
    Blocks (fun u => IsShuffleSquare (spaced (w.count 1+1) u)) w := by
  constructor
  · intro h w hw
    exact (aligned hw (Nat.lt_succ_self _)).mp (h w hw)
  · intro h w hw
    exact (aligned hw (Nat.lt_succ_self _)).mpr (h w hw)

lemma weaken (g : Blocks IsShuffleSquare u) : Blocks Feasible u := by
  obtain ⟨a,b,c,rfl,σ,hf⟩ := g
  exact ⟨a,b,c,rfl,σ,feasible_of_square hf⟩

/-- With arbitrary cuts in the spaced word, possibly through the
images of single symbols, the answer for even d is exactly the
price condition with arbitrary cuts after doubling the zeros. -/
theorem anywhere (h : ∀ i, Even (w.count i)) (hd : w.count 1 < d) (he : d%2 = 0) :
    Blocks Feasible (stretch 2 w) ↔ Blocks IsShuffleSquare (spaced d w) := by
  constructor
  · intro g
    have hh := (even_stretch w d (by omega) he).mpr g
    exact (both_squares hh (length_even d h)).1
  · intro g
    exact arbitrary (spacing d w) hd (weaken g)

end HalfZero.Noise

namespace HalfZero.Noise
open Flex Offset OMA.S_shuffle_square_two_cuts

variable {a b c u v w : Word} {d r t l n m i j : ℕ}

lemma drop_short {r t : ℕ} {a u v : ℤ} (hr : r+l < t) (hu : u-v ≤ 2)
    (h : -(l:ℤ) ≤ (↑(r+t : ℕ):ℤ)*a + r*u + t*v) : 0 ≤ a+v := by
  by_contra! hneg
  have hn : a+v ≤ -1 := by omega
  have ht : (r:ℤ)+l < t := by omega
  rw [Nat.cast_add] at h
  nlinarith [mul_le_mul_of_nonneg_left hu (Int.natCast_nonneg r),
    mul_le_mul_of_nonneg_left hn (show (0:ℤ) ≤ r+t by omega)]

lemma choose_end (hd : l < d) (he : d*m = r+t)
    (hu : m = 0 ∨ m = 1 ∧ (r+l < t ∨ t+l < r)) :
    ∃ i j : ℕ, m = i+j ∧ ∀ A u v : ℤ, u-v ≤ 2 → v-u ≤ 2 →
      -(l:ℤ) ≤ (d:ℤ)*A + r*u + t*v → 0 ≤ A + i*u + j*v := by
  rcases hu with h₀|⟨h₁,h₀|h₀⟩
  · rw [h₀,mul_zero] at he
    have hr : r = 0 := by omega
    have ht : t = 0 := by omega
    refine ⟨0,0,h₀,?_⟩
    intro A u v _ _ h
    simp [hr,ht] at h ⊢
    exact divide hd h
  · rw [h₁,mul_one] at he
    refine ⟨0,1,h₁,?_⟩
    intro A u v h₁ _ h
    rw [he] at h
    simpa using drop_short h₀ h₁ h
  · rw [h₁,mul_one,add_comm r t] at he
    refine ⟨1,0,h₁,?_⟩
    intro A u v _ h₁ h
    rw [he,add_right_comm] at h
    simpa using drop_short h₀ h₁ h

lemma SoftFront.integer (hd : l < d) (he : d*m = r+t)
    (hu : m = 0 ∨ m = 1 ∧ (r+l < t ∨ t+l < r))
    (h : SoftFront l (stretch d a) (stretch d b) (stretch d c) (d*n) r t) :
    Prefix (a ++ z n ++ b ++ z m ++ c) := by
  obtain ⟨i,j,hij,grid⟩ := choose_end hd he hu
  obtain ⟨x,y,k,L,M,N,hL,hM,hN,pay⟩ := h.test
  obtain ⟨U,hu,tu⟩ := hL.shrink
  obtain ⟨V,hv,tv⟩ := hM.shrink
  obtain ⟨W,hw,tw⟩ := hN.shrink
  refine Front.prefix (Bill.realize ⟨x,y,k,U,V,W,hu,hv,hw,?_⟩) hij
  intro p hp
  have g := pay p hp
  simp only [total_append,tu,tv,tw,Nat.cast_mul,mul_assoc,← mul_add] at g
  simp only [total_append]
  have hx := price_bounds x hp
  have hy := price_bounds y hp
  exact grid _ _ _ (by omega) (by omega) g

/-- Here x counts zeros in the exchanged prefix before stripping
the inserted zeros. Only the second cut is tested. -/
def Far (d l x : ℕ) : Prop :=
  ∀ n : ℕ, 2*x+l < 2*(d*n)+d ∨ 2*(d*n)+d+3*l < 2*x

lemma Extra.count (h : Extra l w u) : u.count 0 = w.count 0 + l := by
  induction h with
  | start => rfl
  | keep x h ih => fin_cases x <;> simp <;> omega
  | add h ih => simp; omega

lemma take_prefix (hd : l < d)
    (he : stretch d w = a ++ b ++ c) (ht : Soft l (b ++ a ++ c))
    (hz : ∀ n : ℕ, 2*((a ++ b).count 0)+l < 2*(d*n)+d ∨
      2*(d*n)+d+l < 2*((a ++ b).count 0)) : Prefix w := by
  rw [List.append_assoc] at he
  obtain ⟨p,q,e,i,j,_,hp,ha,hbc,hsum⟩ := inner_cut he
  rcases List.append_eq_append_iff.mp hbc.symm with ⟨B,hb,hq⟩|⟨B,hb,hq⟩
  · obtain ⟨u,v,f,r,t,hf,hv,hB,hc,hft⟩ := inner_cut hq
    have hg : SoftFront l (stretch d p) (stretch d u) (stretch d v) (d*e) r t := by
      refine ⟨i,j,hsum,?_⟩
      rw [ha,hb,hB,hc] at ht
      simpa only [List.append_assoc] using ht
    have hh : f = 0 ∨ f = 1 ∧ (r+l < t ∨ t+l < r) := by
      by_cases h₁ : f = 0
      · exact Or.inl h₁
      have h₂ : f = 1 := by omega
      rw [h₂,mul_one] at hft
      specialize hz (p.count 0 + e + u.count 0)
      rw [ha,hb,hB] at hz
      simp only [List.count_append,Window.z0,scale_count,mul_add] at hz
      omega
    rw [hp,hv]
    simpa only [List.append_assoc] using hg.integer hd hft hh
  · obtain ⟨r,t,rfl,rfl,hj⟩ := zero_split hb
    rw [ha,hq] at ht
    have hg : SoftFront l (stretch d p) (stretch d []) (stretch d q) (d*e) 0 0 := by
      refine ⟨i+t,r,by omega,?_⟩
      rw [z_add]
      simpa only [show stretch d [] = [] from rfl,show z 0 = [] from rfl,
        List.append_nil,List.nil_append,List.append_assoc] using ht
    rw [hp]
    simpa only [show z 0 = [] from rfl,List.append_nil] using
      hg.integer (m:=0) hd (by simp) (Or.inl rfl)

def SafeFront (d l : ℕ) (u : Word) : Prop :=
  ∃ a b c, u = a ++ b ++ c ∧ Far d l ((a ++ b).count 0) ∧ IsShuffleSquare (b ++ a ++ c)

theorem Extra.safe (h : Extra l (stretch d w) u) (hd : l < d)
    (g : SafeFront d l u) : Prefix w := by
  obtain ⟨a,b,c,rfl,ht,hu⟩ := g
  obtain ⟨i,j,k,p,q,r,he,hw,hp,hq,hr⟩ := h.three
  apply take_prefix hd hw
  · rw [he,Nat.add_comm i j]
    exact ((hq.append hp).append hr).soft (feasible_of_square hu)
  · intro n
    specialize ht n
    rw [(hp.append hq).count] at ht
    omega

end HalfZero.Noise

namespace HalfZero.Noise
open Flex Offset Pad OMA.S_shuffle_square_two_cuts OMA.R_shuffle_square_two_cuts_R2

variable {a b c u v w : Word} {d r t l n m i j : ℕ}

def Allowed (d l : ℕ) (u : Word) : Prop :=
  SafeFront d l u ∨ SafeFront d l u.reverse ∨ SquareBack u

theorem descend (h : Extra l (stretch d w) u) (hd : l < d)
    (g : Allowed d l u) : Blocks Feasible w := by
  rw [classify]
  rcases g with h₁|h₂|h₃
  · exact Or.inl (h.safe hd h₁)
  · have hr := h.rev
    rw [← stretch_rev] at hr
    exact Or.inr (Or.inl (hr.safe hd h₂))
  · exact Or.inr (Or.inr (reverse_pieces hd h h₃.price))

lemma apart (hd : 3*l < d) (hu : r ≤ l) : Far d l (d*m+r) := by
  intro n
  rcases le_or_gt m n with he|he
  · have := Nat.mul_le_mul_left d he
    omega
  · have hh := Nat.mul_le_mul_left d (show n+1 ≤ m by omega)
    rw [mul_add,mul_one] at hh
    omega

lemma lift_front (f : Word → Word) (hf : ∀ a b, f (a ++ b) = f a ++ f b)
    (hc : ∀ a, (f a).count 0 = d*a.count 0 + a.count 1)
    (hs : ∀ a, Feasible a → (∀ i, Even (a.count i)) → IsShuffleSquare (f a))
    (h : Prefix w) (he : ∀ i, Even (w.count i)) (hd : 3*w.count 1 < d) :
    SafeFront d (w.count 1) (f w) := by
  obtain ⟨a,b,c,rfl,ht⟩ := h
  refine ⟨f a,f b,f c,by rw [hf,hf],?_,?_⟩
  · rw [← hf,hc]
    apply apart hd
    simp only [List.count_append]
    omega
  · rw [← hf,← hf]
    apply hs _ ht
    intro i
    simpa [List.count_append,add_comm,add_assoc,add_left_comm] using he i

lemma spaced_cat (d : ℕ) (a b : Word) : spaced d (a ++ b) = spaced d a ++ spaced d b := by
  rw [spaced,stretch_append,trail_cat]
  rfl

theorem allowed_iff (he : ∀ i, Even (w.count i)) (hd : 3*w.count 1 < d) :
    Blocks Feasible w ↔ Allowed d (w.count 1) (spaced d w) := by
  refine ⟨?_,descend (spacing d w) (by omega)⟩
  rw [classify]
  rintro (h|h|h)
  · apply Or.inl
    refine lift_front (spaced d) (spaced_cat d) (fun a => (spacing d a).count.trans ?_) ?_ h he hd
    · rw [scale_count]
    · exact fun a ha hh => trail_square _ (grow_feasible d ha) (length_even d hh)
  · apply Or.inr
    apply Or.inl
    have hr : (spaced d w).reverse = lead (stretch d w.reverse) := by
      rw [spaced,← trail_rev,stretch_rev,List.reverse_reverse]
    rw [hr,show w.count 1 = w.reverse.count 1 by simp]
    refine lift_front (fun a => lead (stretch d a)) ?_ ?_ ?_ h ?_ ?_
    · intro a b
      rw [stretch_append,lead_cat]
    · intro a
      rw [← trail_rev,List.count_reverse,trail_count,List.length_reverse,size,scale_count,marks_left]
    · exact fun a ha hh => lead_square _ (grow_feasible d ha) (length_even d hh)
    · simpa using he
    · simpa using hd
  · apply Or.inr
    apply Or.inr
    obtain ⟨a,b,c,rfl,ht⟩ := h
    refine ⟨spaced d a,spaced d b,spaced d c,by rw [spaced_cat,spaced_cat],?_⟩
    rw [← spaced_cat,← spaced_cat]
    apply trail_square _ (grow_feasible d ht)
    apply length_even
    intro i
    simpa [List.count_append,add_comm,add_assoc,add_left_comm] using he i

theorem h1_isolated : H1 ↔ ∀ w : Word, (∀ i, Even (w.count i)) →
    ∀ d : ℕ, 3*w.count 1 < d → Allowed d (w.count 1) (spaced d w) := by
  constructor
  · intro h w hw d hd
    exact (allowed_iff hw hd).mp (h w hw)
  · intro h w hw
    exact (allowed_iff hw (Nat.lt_succ_self _)).mpr (h w hw _ (Nat.lt_succ_self _))

end HalfZero.Noise
