import R2H1
import RunReduction
import TwelveRuns

/-! # The uniform gap vector

For any balanced marking, the revenue from one zero in every gap controls
the absolute value of every price on the visited ranks. This allows a single
zero to be deleted, or the cuts in a doubled witness to be rounded.
-/

namespace HalfZero.Pad

open Flex Finset

/-- Add one zero before each one. -/
def lead (w : Word) : Word :=
  w.flatMap (fun x => if x = 0 then [0] else [0,1])

/-- Add one zero to each linear gap, including both ends. -/
def filled (w : Word) : Word := lead w ++ [0]

lemma lead_cat (a b : Word) : lead (a ++ b) = lead a ++ lead b := by simp [lead]

lemma lead_gap (n : ℕ) : lead (z n) = z n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [z_add,lead_cat,ih]
    rfl

lemma lead_rev (w : Word) : filled w.reverse = (filled w).reverse := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w x ih =>
    unfold filled at ih ⊢
    rw [List.reverse_append,lead_cat,lead_cat,List.reverse_append,List.reverse_append]
    simp only [List.append_assoc] at ih ⊢
    rcases (show x = 0 ∨ x = 1 from by fin_cases x <;> decide) with rfl|rfl
    · change [0] ++ (lead w.reverse ++ [0]) = [0] ++ [0] ++ (lead w).reverse
      rw [ih,List.reverse_append]
      rfl
    · change [0,1] ++ (lead w.reverse ++ [0]) = [0] ++ [1,0] ++ (lead w).reverse
      rw [ih,List.reverse_append]
      rfl

def balance (s : Label) (p : Price) : ℤ :=
  (∑ i ∈ range s.1, p i) - ∑ i ∈ range s.2, p i

def bill (s e : Label) (L M : Ledger) (p : Price) : ℤ :=
  total M p - total L p + balance s p - balance e p

/-- Propagate bounds on prices backwards through the marking. -/
def Controls (s e : Label) (p : Price) (b : ℤ) : Prop :=
  0 ≤ b ∧ ∀ d : ℤ, -d ≤ p e.1 → p e.2 ≤ d →
    (∀ i, s.1 ≤ i → i ≤ e.1 → -(b+d) ≤ p i) ∧
    (∀ i, s.2 ≤ i → i ≤ e.2 → p i ≤ b+d)

variable {s e f : Label} {L M N : Ledger} {p : Price} {x y : ℤ}
    {w a b c : Word} {k d : ℕ}

lemma Controls.weaken (h : Controls s e p x) (hxy : x ≤ y) :
    Controls s e p y := by
  refine ⟨le_trans h.1 hxy,?_⟩
  intro t hr hb
  obtain ⟨u,v⟩ := h.2 t hr hb
  exact ⟨fun i a b => le_trans (by omega) (u i a b),
    fun i a b => le_trans (v i a b) (by omega)⟩

lemma Controls.red (h : Controls s e p x) :
    Controls s (e.1+1,e.2) p (x + (revenue e p - p e.1)) := by
  unfold revenue
  refine ⟨by have := h.1; omega,?_⟩
  intro t hr hb
  change -t ≤ p (e.1+1) at hr
  change p e.2 ≤ t at hb
  let v := max (p e.1) (-p e.2) - p e.1
  obtain ⟨u,u'⟩ := h.2 (v+t) (by dsimp [v]; omega) (by dsimp [v]; omega)
  change (∀ i, s.1 ≤ i → i ≤ e.1+1 → -(x+v+t) ≤ p i) ∧
    (∀ i, s.2 ≤ i → i ≤ e.2 → p i ≤ x+v+t)
  rw [add_assoc]
  refine ⟨?_,u'⟩
  intro i hi he
  rcases Nat.eq_or_lt_of_le he with rfl|hlt
  · have := h.1
    dsimp [v]
    omega
  · exact u i hi (by omega)

lemma Controls.blue (h : Controls s e p x) :
    Controls s (e.1,e.2+1) p (x + (revenue e p + p e.2)) := by
  unfold revenue
  refine ⟨by have := h.1; omega,?_⟩
  intro t hr hb
  change -t ≤ p e.1 at hr
  change p (e.2+1) ≤ t at hb
  let v := max (p e.1) (-p e.2) + p e.2
  obtain ⟨u,u'⟩ := h.2 (v+t) (by dsimp [v]; omega) (by dsimp [v]; omega)
  change (∀ i, s.1 ≤ i → i ≤ e.1 → -(x+v+t) ≤ p i) ∧
    (∀ i, s.2 ≤ i → i ≤ e.2+1 → p i ≤ x+v+t)
  rw [add_assoc]
  refine ⟨u,?_⟩
  intro i hi he
  rcases Nat.eq_or_lt_of_le he with rfl|hlt
  · have := h.1
    dsimp [v]
    omega
  · exact u' i hi (by omega)

lemma extra (h : Sweep s w e L) :
    ∃ M, Sweep s (lead w) e M ∧ ∀ p : Price, Controls s e p (bill s e L M p) := by
  induction h with
  | start =>
    refine ⟨[],.start,?_⟩
    intro p
    have hz : bill s s [] [] p = 0 := by simp [bill]
    rw [hz]
    refine ⟨le_rfl,?_⟩
    intro t hr hb
    constructor
    · intro i a b
      rw [le_antisymm b a,zero_add]
      exact hr
    · intro i a b
      rw [le_antisymm b a,zero_add]
      exact hb
  | @first w e L _ ih =>
    obtain ⟨M,hm,hM⟩ := ih
    rw [lead_cat,show lead [1] = [0] ++ [1] from rfl,← List.append_assoc]
    refine ⟨_,hm.zero.first,?_⟩
    intro p
    apply (hM p).red.weaken
    change _ ≤ (revenue e p + total M p) - total L p + balance s p - balance (e.1+1,e.2) p
    simp only [bill,balance,sum_range_succ]
    omega
  | @second w e L _ ih =>
    obtain ⟨M,hm,hM⟩ := ih
    rw [lead_cat,show lead [1] = [0] ++ [1] from rfl,← List.append_assoc]
    refine ⟨_,hm.zero.second,?_⟩
    intro p
    apply (hM p).blue.weaken
    change _ ≤ (revenue e p + total M p) - total L p + balance s p - balance (e.1,e.2+1) p
    simp only [bill,balance,sum_range_succ]
    omega
  | @zero w e L _ ih =>
    obtain ⟨M,hm,hM⟩ := ih
    rw [lead_cat,show lead [0] = [0] from rfl]
    refine ⟨_,hm.zero,?_⟩
    intro p
    apply (hM p).weaken
    simp only [bill,total,List.map_cons,List.sum_cons]
    omega

lemma forward (h : Sweep s w e L) : s.1 ≤ e.1 ∧ s.2 ≤ e.2 := by
  induction h with
  | start => simp
  | first _ ih => exact ⟨le_trans ih.1 (Nat.le_succ _),ih.2⟩
  | second _ ih => exact ⟨ih.1,le_trans ih.2 (Nat.le_succ _)⟩
  | zero _ ih => exact ih

lemma Controls.join (h : Controls s e p x) (g : Controls e f p y)
    (ht : e.1 ≤ f.1 ∧ e.2 ≤ f.2) : Controls s f p (x+y) := by
  refine ⟨add_nonneg h.1 g.1,?_⟩
  intro t hr hb
  obtain ⟨u,v⟩ := g.2 t hr hb
  obtain ⟨a,b⟩ := h.2 (y+t) (u _ le_rfl ht.1) (v _ le_rfl ht.2)
  have := h.1
  constructor
  · intro i hi he
    rcases le_total i e.1 with h₁|h₁
    · have := a i hi h₁
      omega
    · have := u i h₁ he
      omega
  · intro i hi he
    rcases le_total i e.2 with h₁|h₁
    · have := b i hi h₁
      omega
    · have := v i h₁ he
      omega

/-- The extra contribution, including the final zero, controls every price. -/
theorem margin (h : Controls (0,0) (k,k) p x) :
    0 ≤ x + revenue (k,k) p ∧ ∀ i, i ≤ k →
      -(x + revenue (k,k) p) ≤ p i ∧ p i ≤ x + revenue (k,k) p := by
  have ha : -revenue (k,k) p ≤ p k := by unfold revenue; dsimp; omega
  have hb : p k ≤ revenue (k,k) p := le_max_left _ _
  obtain ⟨u,v⟩ := h.2 _ ha hb
  exact ⟨by have := h.1; omega,fun i hi => ⟨u i (Nat.zero_le i) hi,v i (Nat.zero_le i) hi⟩⟩

theorem uniform (h : Sweep (0,0) w (k,k) L) :
    ∃ M, Sweep (0,0) (filled w) (k,k) M ∧ ∀ p : Price,
      0 ≤ total M p - total L p ∧
        ∀ i, i ≤ k → -(total M p - total L p) ≤ p i ∧ p i ≤ total M p - total L p := by
  obtain ⟨N,hN,b⟩ := extra h
  refine ⟨_,hN.zero,?_⟩
  intro p
  have ht := margin (b p)
  have he : total ((k,k)::N) p - total L p = bill (0,0) (k,k) L N p + revenue (k,k) p := by
    change (revenue (k,k) p + total N p) - total L p = _
    simp only [bill,balance,sub_self]
    omega
  rw [he]
  exact ht

end HalfZero.Pad

namespace HalfZero.Pad

open Flex

def Erase (v w : Word) : Prop := ∃ a b : Word, v = a ++ [0] ++ b ∧ w = a ++ b

def Robust (v : Word) : Prop := Feasible v ∧ ∀ w, Erase v w → Feasible w

variable {a b c u v w : Word}

theorem robust (h : Feasible w) : Robust (filled w) := by
  obtain ⟨k,L,t,ht⟩ := copy h
  obtain ⟨M,g,hg⟩ := uniform t
  constructor
  · apply g.finish
    intro p hp
    have := (hg p).1
    have := ht p hp
    omega
  · rintro _ ⟨a,b,he,rfl⟩
    rw [he] at g
    obtain ⟨x,U,V,hU,hV,rfl⟩ := g.cut
    obtain ⟨_,Y,rfl,hY⟩|⟨ha,_⟩ := remove_last hU
    · apply (hY.append hV).finish
      intro p hp
      obtain ⟨h₁,h₂⟩ := forward hV
      have hh := (hg p).2 x.1 h₁
      have hj := (hg p).2 x.2 h₂
      have hh' : revenue x p ≤ total (V ++ x::Y) p - total L p :=
        max_le hh.2 (by omega)
      have := ht p hp
      simp only [total_append] at hh' ⊢
      change revenue x p ≤ total V p + (revenue x p + total Y p) - total L p at hh'
      omega
    · contradiction

lemma Erase.left (h : Erase a b) (c : Word) : Erase (a ++ c) (b ++ c) := by
  obtain ⟨u,v,rfl,rfl⟩ := h
  exact ⟨u,v ++ c,by simp [List.append_assoc],by simp [List.append_assoc]⟩

lemma Erase.right (h : Erase a b) (c : Word) : Erase (c ++ a) (c ++ b) := by
  obtain ⟨u,v,rfl,rfl⟩ := h
  exact ⟨c ++ u,v,by simp [List.append_assoc],by simp [List.append_assoc]⟩

lemma Erase.split (h : Erase (a ++ b) w) :
    (∃ x, Erase a x ∧ w = x ++ b) ∨ ∃ y, Erase b y ∧ w = a ++ y := by
  obtain ⟨p,q,e,rfl⟩ := h
  rw [List.append_assoc] at e
  rcases List.append_eq_append_iff.mp e with ⟨s,hs,hs'⟩|⟨s,hs,hs'⟩
  · refine Or.inr ⟨s ++ q,?_,by rw [hs,List.append_assoc]⟩
    exact ⟨s,q,by simpa only [List.append_assoc] using hs',rfl⟩
  · cases s with
    | nil =>
      simp only [List.append_nil,List.nil_append] at hs hs'
      exact Or.inr ⟨q,⟨[],q,hs'.symm,rfl⟩,by rw [hs]⟩
    | cons x s =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj hs'
      exact Or.inl ⟨p ++ s,⟨p,s,by rw [hs,List.append_assoc]; rfl,rfl⟩,
        by simp [List.append_assoc]⟩

lemma Erase.three (h : Erase (a ++ b ++ c) w) :
    ∃ x y z, w = x ++ y ++ z ∧ Erase (b ++ a ++ c) (y ++ x ++ z) ∧
      Erase (c ++ b ++ a) (z ++ y ++ x) := by
  rcases h.split with ⟨v,hv,rfl⟩|⟨z,hz,rfl⟩
  · rcases hv.split with ⟨x,hx,rfl⟩|⟨y,hy,rfl⟩
    · exact ⟨x,b,c,rfl,(hx.right b).left c,hx.right (c ++ b)⟩
    · exact ⟨a,y,c,rfl,(hy.left a).left c,(hy.right c).left a⟩
  · exact ⟨a,b,z,rfl,hz.right (b ++ a),(hz.left b).left a⟩

end HalfZero.Pad

namespace HalfZero.Pad

open Flex

variable {a b c u v w : Word} {n m r t : ℕ}

/-- Only an exact tie needs the additional allowance. -/
lemma offset (hm : m ≤ 1) (he : 2*m = r+t) :
    ∃ i j : ℕ, m = i+j ∧ ∀ x y b s : ℤ,
      x ≤ 1 → y ≤ 1 → 0 ≤ s → -x ≤ s → 0 ≤ 2*b + r*x + t*y →
      0 ≤ b+s + i*x + j*y := by
  have hc : (m = 0 ∧ r = 0 ∧ t = 0) ∨ (m = 1 ∧ r = 0 ∧ t = 2) ∨
      (m = 1 ∧ r = 2 ∧ t = 0) ∨ (m = 1 ∧ r = 1 ∧ t = 1) := by omega
  rcases hc with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact ⟨0,0,rfl,by simp; omega⟩
  · exact ⟨0,1,rfl,by simp; omega⟩
  · exact ⟨1,0,rfl,by simp; omega⟩
  · exact ⟨1,0,rfl,by simp; omega⟩

lemma interpose (hm : m ≤ 1) (he : 2*m = r+t)
    (h : Front (stretch 2 a) (stretch 2 b) (stretch 2 c) (2*n) r t) :
    Prefix (filled (a ++ z n ++ b ++ z m ++ c)) := by
  obtain ⟨i,j,hij,step⟩ := offset hm he
  obtain ⟨x,y,k,L,M,N,hL,hM,hN,pay⟩ := h.test
  obtain ⟨U,hu,tu⟩ := hL.shrink
  obtain ⟨V,hv,tv⟩ := hM.shrink
  obtain ⟨W,hw,tw⟩ := hN.shrink
  obtain ⟨U',hu',bu⟩ := extra hu
  obtain ⟨V',hv',bv⟩ := extra hv
  obtain ⟨W',hw',bw⟩ := extra hw
  have f : Front (lead a) (lead b) (filled c) n i j := by
    refine Bill.realize ⟨x,y,k,U',V',(k,k)::W',hu',hv',hw'.zero,?_⟩
    intro p hp
    have bill₁ := ((bu p).join (bv p) (forward hv)).join (bw p) (forward hw)
    let s := bill (0,0) x U U' p + bill x y V V' p + bill y (k,k) W W' p + revenue (k,k) p
    have hb : 0 ≤ s ∧ ∀ a, a ≤ k → -s ≤ p a ∧ p a ≤ s := margin bill₁
    have hx : x.1 ≤ k := le_trans (forward hv).1 (forward hw).1
    have hh : -revenue x p ≤ s := by
      have := (hb.2 x.1 hx).1
      unfold revenue
      omega
    let B := total (U ++ V ++ W) p + (n:ℤ)*max (revenue y p) (revenue (0,0) p)
    have hB : 0 ≤ 2*B + r*revenue x p + t*revenue y p := by
      have hh' := pay p hp
      dsimp only [B]
      simp only [total_append,tu,tv,tw,Nat.cast_mul,Nat.cast_ofNat,mul_assoc,← mul_add] at hh' ⊢
      exact hh'
    have hstep := step (revenue x p) (revenue y p) B s (price_bounds x hp).2
      (price_bounds y hp).2 hb.1 hh hB
    dsimp only [B,s,bill] at hstep
    have h0 : balance (0,0) p = 0 := by simp [balance]
    have hk : balance (k,k) p = 0 := by simp [balance]
    have eq : total ((k,k)::W') p = revenue (k,k) p + total W' p := rfl
    simp only [total_append,eq,h0,hk] at hstep ⊢
    omega
  simpa only [filled,lead_cat,lead_gap,List.append_assoc] using f.prefix hij

theorem round_prefix (h : Prefix (stretch 2 w)) : Prefix (filled w) := by
  obtain ⟨a,b,c,he,ht⟩ := h
  rw [List.append_assoc] at he
  obtain ⟨p,q,e,i,j,_,hp,ha,hbc,hsum⟩ := inner_cut he
  rcases List.append_eq_append_iff.mp hbc.symm with ⟨B,hb,hq⟩|⟨B,hb,hq⟩
  · obtain ⟨u,v,f,r,t,hf,hv,hB,hc,hft⟩ := inner_cut hq
    have hg : Front (stretch 2 p) (stretch 2 u) (stretch 2 v) (2*e) r t := by
      refine ⟨i,j,hsum,?_⟩
      rw [ha,hb,hB,hc] at ht
      simpa only [List.append_assoc] using ht
    rw [hp,hv]
    simpa only [List.append_assoc] using interpose hf hft hg
  · obtain ⟨r,t,rfl,rfl,hj⟩ := zero_split hb
    rw [ha,hq] at ht
    have hg : Front (stretch 2 p) (stretch 2 []) (stretch 2 q) (2*e) 0 0 := by
      refine ⟨i+t,r,by omega,?_⟩
      rw [z_add]
      simpa only [show stretch 2 [] = [] from rfl,show z 0 = [] from rfl,
        List.append_nil,List.nil_append,List.append_assoc] using ht
    rw [hp]
    simpa only [show z 0 = [] from rfl,List.append_nil] using
      interpose (m:=0) (by decide) (by simp) hg

end HalfZero.Pad

namespace HalfZero.Pad

open Flex

variable {a b c u v w : Word} {d : ℕ}

lemma Erase.rev (h : Erase v w) : Erase v.reverse w.reverse := by
  obtain ⟨a,b,rfl,rfl⟩ := h
  exact ⟨b.reverse,a.reverse,by simp [List.append_assoc],List.reverse_append⟩

lemma Erase.front (e : Erase (filled v) w) (h : Prefix v) : Prefix w := by
  obtain ⟨a,b,c,rfl,ht⟩ := h
  have he : Erase (lead a ++ lead b ++ filled c) w := by
    simpa only [filled,lead_cat,List.append_assoc] using e
  obtain ⟨x,y,z,hw,hg,_⟩ := he.three
  refine ⟨x,y,z,hw,(robust ht).2 _ ?_⟩
  simpa only [filled,lead_cat,List.append_assoc] using hg

lemma outer_fill (h : Backwards v) :
    ∃ a b c, filled v = a ++ b ++ c ∧ (Robust (c ++ b ++ a) ∨ Robust (b ++ a ++ c)) := by
  obtain ⟨a,b,c,rfl,ht⟩ := h
  by_cases h0 : b = []
  · subst b
    simp only [List.append_nil] at ht ⊢
    exact ⟨lead a,lead c,[0],by simp [filled,lead_cat],
      Or.inr (by simpa only [filled,lead_cat] using robust ht)⟩
  obtain ⟨t,he⟩ : ∃ t, lead b = [0] ++ t := by
    cases b with
    | nil => contradiction
    | cons x a =>
      rcases (show x = 0 ∨ x = 1 from by fin_cases x <;> decide) with rfl|rfl
      · exact ⟨lead a,rfl⟩
      · exact ⟨[1] ++ lead a,rfl⟩
  refine ⟨filled a,t,filled c,?_,Or.inl ?_⟩
  · simp only [filled,lead_cat,he,List.append_assoc]
  · simpa only [filled,lead_cat,he,List.append_assoc] using robust ht

theorem delete (h : Blocks Feasible v) (e : Erase (filled v) w) : Blocks Feasible w := by
  rw [classify] at h ⊢
  rcases h with g|g|g
  · exact Or.inl (e.front g)
  · have hr := e.rev
    rw [← lead_rev] at hr
    exact Or.inr (Or.inl (hr.front g))
  · obtain ⟨a,b,c,hv,ht⟩ := outer_fill g
    rw [hv] at e
    obtain ⟨x,y,z,hw,hf,hg⟩ := e.three
    rcases ht with ht|ht
    · exact Or.inr (Or.inr ⟨x,y,z,hw,ht.2 _ hg⟩)
    · exact Or.inl ⟨x,y,z,hw,ht.2 _ hf⟩

/-- The input cuts in the stretched word may even divide the copies of a
single zero. One added uniform layer restores integrality of both cuts. -/
theorem fill (hd : 0 < d) (h : Blocks Feasible (stretch d v)) :
    Blocks Feasible (filled v) := by
  have h' : Blocks Feasible (stretch 2 v) := rescale hd (Or.inr (by decide)) h
  rw [classify,← stretch_rev] at h'
  rw [classify,← lead_rev]
  rcases h' with g|g|g
  · exact Or.inl (round_prefix g)
  · exact Or.inr (Or.inl (round_prefix g))
  · obtain ⟨a,b,c,hv,ht⟩ := outer_fill (shrink (by decide) g)
    rcases ht with ht|ht
    · exact Or.inr (Or.inr ⟨a,b,c,hv,ht.1⟩)
    · exact Or.inl ⟨a,b,c,hv,ht.1⟩

end HalfZero.Pad

namespace HalfZero.Pad

open Flex Strips OMA.R_shuffle_square_two_cuts_R2

lemma lead_marks (g : List ℕ) :
    lead (marks g) = marks (g.map Nat.succ) := by
  induction g with
  | nil => rfl
  | cons x g ih =>
    change lead ((z x ++ [1]) ++ marks g) =
      (z (x+1) ++ [1]) ++ marks (g.map Nat.succ)
    rw [lead_cat,lead_cat,lead_gap,ih,z_add]
    simp only [show lead [1] = z 1 ++ [1] from rfl,List.append_assoc]

lemma fill_line (g : List ℕ) (hg : g ≠ []) :
    filled (line g) = line (g.map Nat.succ) := by
  have hh : g.map Nat.succ ≠ [] := by simp [hg]
  have he := lead_marks g
  rw [marks_line _ hg,marks_line _ hh,lead_cat] at he
  suffices hh' : filled (line g) ++ [1] = line (g.map Nat.succ) ++ [1] from
    List.append_cancel_right hh'
  simpa only [filled,show lead [1] = [0] ++ [1] from rfl,List.append_assoc] using he

lemma all_pos (g : List ℕ) (hg : g.count 0 = 0) : ∃ t : List ℕ, g = t.map Nat.succ := by
  induction g with
  | nil => exact ⟨[],rfl⟩
  | cons x g ih =>
    cases x with
    | zero => simp at hg
    | succ x =>
      obtain ⟨t,rfl⟩ := ih (by simpa using hg)
      exact ⟨x :: t,rfl⟩

lemma one_hole (g : List ℕ) (hg : g ≠ []) (hh : g.count 0 ≤ 1) :
    ∃ a b : List ℕ, ∃ t, g = a.map Nat.succ ++ t :: b.map Nat.succ := by
  induction g with
  | nil => contradiction
  | cons x g ih =>
    by_cases h : g.count 0 = 0
    · obtain ⟨b,rfl⟩ := all_pos g h
      exact ⟨[],b,x,rfl⟩
    cases x with
    | zero =>
      simp at hh
      omega
    | succ x =>
      have hn : g ≠ [] := by rintro rfl; simp at h
      obtain ⟨a,b,t,rfl⟩ := ih hn (by simpa using hh)
      exact ⟨x::a,b,t,rfl⟩

lemma peel (g : List ℕ) (hg : g ≠ []) (hh : g.count 0 ≤ 1) :
    ∃ f : List ℕ, f.length = g.length ∧ Erase (filled (line f)) (line g) := by
  obtain ⟨a,b,t,rfl⟩ := one_hole g hg hh
  refine ⟨a ++ t::b,by simp,?_⟩
  rw [fill_line _ (by simp),List.map_append,List.map_cons,end_line _ (by simp),
    end_line _ (by simp)]
  simp only [line]
  rw [show t.succ = t+1 from rfl,z_add]
  refine ⟨marks (a.map Nat.succ) ++ z t,afterMarks (b.map Nat.succ),?_,?_⟩ <;>
    simp only [show z 1 = [0] from rfl,List.append_assoc]

lemma count_lead (w : Word) :
    (lead w).count 0 = w.count 0 + w.count 1 ∧
    (lead w).count 1 = w.count 1 := by
  induction w using List.reverseRecOn with
  | nil => simp [lead]
  | append_singleton w x ih =>
    rw [lead_cat]
    fin_cases x <;> simp [lead] at * <;> omega

lemma Erase.counts {v w : Word} (h : Erase (filled v) w) :
    w.count 0 = v.count 0 + v.count 1 ∧ w.count 1 = v.count 1 := by
  obtain ⟨a,b,he,rfl⟩ := h
  have hc := count_lead v
  have h0 := congrArg (List.count (0 : Bit)) he
  have h1 := congrArg (List.count (1 : Bit)) he
  simp only [filled,List.count_append] at h0 h1 ⊢
  simp at h0 h1
  omega

lemma read (w : Word) : ∃ g, g ≠ [] ∧ w = line g := by
  obtain ⟨g,t,hg,_⟩ := to_marks w
  refine ⟨g ++ [t],by simp,?_⟩
  rw [end_line _ (by simp)]
  simpa only [line,afterMarks,List.flatMap_nil,List.append_nil] using hg

/-- Descend until at least two linear gaps are empty. The mark count and
zero parity are invariant. -/
theorem descend (w : Word) (ho : Even (w.count 1)) (hz : Even (w.count 0))
    (hf : ¬ Blocks Feasible w) :
    ∃ g : List ℕ, 2 ≤ g.count 0 ∧ (line g).count 1 = w.count 1 ∧
      Even ((line g).count 0) ∧ (line g).count 0 ≤ w.count 0 ∧
      ¬ Blocks Feasible (line g) := by
  have hn : 0 < w.count 1 := by
    by_contra! h
    exact hf (h1_twelve w ho (by omega))
  obtain ⟨g,hg,rfl⟩ := read w
  by_cases hh : 2 ≤ g.count 0
  · exact ⟨g,hh,rfl,hz,le_rfl,hf⟩
  obtain ⟨f,_,he⟩ := peel g hg (by omega)
  obtain ⟨ha,hb⟩ := he.counts
  have hz' : Even ((line f).count 0) := by
    rw [Nat.even_iff] at hz ho ⊢
    omega
  have ho' : Even ((line f).count 1) := hb ▸ ho
  have hlt : (line f).count 0 < (line g).count 0 := by omega
  obtain ⟨p,hp,hc,hd,hu,ht⟩ := descend (line f) ho' hz' (fun h => hf (delete h he))
  exact ⟨p,hp,hc.trans hb.symm,hd,hu.trans hlt.le,ht⟩
termination_by w.count 0

/-- It suffices to prove the price assertion with two or more empty gaps. -/
theorem h1_sparse : H1 ↔
    ∀ g : List ℕ, 2 ≤ g.count 0 → Even ((line g).count 0) →
      Even ((line g).count 1) → Blocks Feasible (line g) := by
  constructor
  · intro h g _ hz ho
    apply h
    intro x
    fin_cases x
    · exact hz
    · exact ho
  · intro h w hw
    change Blocks Feasible w
    by_contra hf
    obtain ⟨g,hg,ho,hz,_,he⟩ := descend w (hw 1) (hw 0) hf
    exact he (h g hg hz (by rw [ho]; exact hw 1))

end HalfZero.Pad

namespace HalfZero.Pad

open Flex Strips OMA.R_shuffle_square_two_cuts_R2

/-- All restrictions here hold simultaneously. -/
theorem h1_remaining : H1 ↔
    ∀ g : List ℕ, 2 ≤ g.count 0 → 18 ≤ (line g).count 1 →
      13 ≤ Arcs.runCount (line g) →
      (line g).count 0 ≤ Runs.bound ((line g).count 1) →
      (∀ d, Even ((line g).count d)) → Blocks Feasible (line g) := by
  constructor
  · intro h g _ _ _ _ he
    exact h _ he
  intro h
  rw [Runs.h1_bounded]
  intro w he hn hb
  by_contra hf
  obtain ⟨g,hg,ho,hz,hl,ht⟩ := descend w (he 1) (he 0) hf
  have he' : ∀ d, Even ((line g).count d) := by
    intro d
    fin_cases d
    · exact hz
    · change Even ((line g).count 1)
      rw [ho]
      exact he 1
  by_cases hr : Arcs.runCount (line g) ≤ 12
  · exact ht (Arcs.h1_twelve_runs _ he' hr)
  exact ht (h g hg (by omega) (by omega) (by rw [ho]; exact hl.trans hb) he')

end HalfZero.Pad
