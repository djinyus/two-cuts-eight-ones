import Sixteen

namespace HalfZero.Runs
open OMA.S_shuffle_square_two_cuts

variable {ι : Type} {x y z : List ι} {d : ι → ℕ} {a : ι}

/-- A weight sum over occurrences, including multiplicity. -/
def load (f : ι → ℕ) (u : List ι) := (u.map f).sum

@[simp] lemma load_nil (f : ι → ℕ) : load f [] = 0 := rfl
@[simp] lemma load_cons (f : ι → ℕ) (i : ι) (u : List ι) :
    load f (i::u) = f i + load f u := rfl

@[simp] lemma load_append (f : ι → ℕ) (u v : List ι) :
    load f (u ++ v) = load f u + load f v := by
  simp [load]

lemma load_replicate (f : ι → ℕ) (i : ι) (n : ℕ) :
    load f (List.replicate n i) = n * f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ,load_cons,ih,Nat.succ_mul,add_comm]

lemma load_scale (f : ι → ℕ) (k : ℕ) (u : List ι) :
    load (fun a => k * f a) u = k * load f u := by
  induction u with
  | nil => simp
  | cons a u ih => rw [load_cons,load_cons,ih,Nat.mul_add]

lemma load_map {α : Type} (f : ι → ℕ) (g : α → ι) (u : List α) :
    load f (u.map g) = load (fun t => f (g t)) u := by
  simp [load,Function.comp_def]

/-- At each occurrence of a tag, insert a nonnegative multiple of
its increment. Different occurrences need not receive equal amounts. -/
inductive Boost (d : ι → ℕ) : List ι → List ι → Prop
  | nil : Boost d [] []
  | next {u v} (a : ι) (k : ℕ) : Boost d u v →
      Boost d (a::u) (List.replicate (1+d a*k) a ++ v)

lemma Boost.refl (d : ι → ℕ) (x : List ι) : Boost d x x := by
  induction x with
  | nil => exact .nil
  | cons a x ih => simpa using Boost.next a 0 ih

lemma Boost.app {u v : List ι} (h : Boost d x y) (t : Boost d u v) :
    Boost d (x++u) (y++v) := by
  induction h with
  | nil => exact t
  | next a k _ ih =>
    rw [List.cons_append,List.append_assoc]
    exact .next a k ih

lemma Boost.parts (h : Boost d (x++y) z) :
    ∃ u v, z = u ++ v ∧ Boost d x u ∧ Boost d y v := by
  induction x generalizing z with
  | nil => exact ⟨[],z,rfl,.nil,h⟩
  | cons a x ih =>
    rw [List.cons_append] at h
    cases h with
    | next _ k h =>
      obtain ⟨u,v,rfl,hu,hv⟩ := ih h
      exact ⟨_,v,(List.append_assoc _ u v).symm,.next a k hu,hv⟩

lemma Boost.block {n : ℕ} (h : Boost d (List.replicate n a) y) :
    ∃ k, y = List.replicate (n+d a*k) a := by
  induction n generalizing y with
  | zero =>
    cases h
    exact ⟨0,by simp⟩
  | succ n ih =>
    rw [List.replicate_succ] at h
    cases h with
    | next _ k h =>
      obtain ⟨j,rfl⟩ := ih h
      refine ⟨k+j,?_⟩
      rw [← List.replicate_add, Nat.mul_add]
      exact congrArg (fun t => List.replicate t a) (by omega)

/-- Inflate a tagged word by a prescribed number of copies per symbol. -/
def copies (d : ι → ℕ) (x : List ι) := x.flatMap (fun a => List.replicate (d a) a)

@[simp] lemma copies_cons (d : ι → ℕ) (a : ι) (x : List ι) :
    copies d (a::x) = List.replicate (d a) a ++ copies d x := rfl

lemma copies_append (d : ι → ℕ) (x y : List ι) :
    copies d (x++y) = copies d x ++ copies d y := by simp [copies]

lemma copies_block (d : ι → ℕ) (a : ι) (n : ℕ) :
    copies d (List.replicate n a) = List.replicate (d a*n) a := by
  induction n with
  | zero => simp [copies]
  | succ n ih =>
    rw [List.replicate_succ,copies_cons,ih,Nat.mul_succ,add_comm,List.replicate_add]

lemma load_copies (f d : ι → ℕ) (x : List ι) :
    load f (copies d x) = load (fun a => d a * f a) x := by
  induction x with
  | nil => rfl
  | cons a x ih => rw [copies_cons,load_append,load_replicate,ih,load_cons]

lemma Boost.pull (h : Boost d (copies d x) y) :
    ∃ z, Boost (fun _ => 1) x z ∧ y = copies d z := by
  induction x generalizing y with
  | nil =>
    change Boost d [] y at h
    cases h
    exact ⟨[],.nil,rfl⟩
  | cons a x ih =>
    rw [copies_cons] at h
    obtain ⟨u,v,rfl,hu,hv⟩ := h.parts
    obtain ⟨k,rfl⟩ := hu.block
    obtain ⟨w,hw,rfl⟩ := ih hv
    refine ⟨_,.next a k hw,?_⟩
    rw [copies_append,copies_block,one_mul,Nat.mul_add,Nat.mul_one]

end HalfZero.Runs

namespace HalfZero.Runs
open OMA.S_shuffle_square_two_cuts

variable {ι : Type} {x y z u v : List ι} {d : ι → ℕ} {a : ι}
    {c : ι → Bit}

/-- An interleaving with the original positions still tagged. -/
inductive Inter : List ι → List ι → List ι → Prop
  | start : Inter [] [] []
  | fst {a : ι} {x y z} : Inter x y z → Inter (a::x) y (a::z)
  | snd {a : ι} {x y z} : Inter x y z → Inter x (a::y) (a::z)

lemma Inter.swap (h : Inter x y z) : Inter y x z := by
  induction h with
  | start => exact .start
  | fst _ ih => exact .snd ih
  | snd _ ih => exact .fst ih

lemma Inter.weight (f : ι → ℕ) (h : Inter x y z) :
    load f z = load f x + load f y := by
  induction h with
  | start => rfl
  | fst _ ih => simp only [load_cons,ih]; omega
  | snd _ ih => simp only [load_cons,ih]; omega

lemma Inter.strip (h : Inter x y z) (u : List ι) : Inter (u++x) y (u++z) := by
  induction u with
  | nil => exact h
  | cons _ _ ih => exact .fst ih

lemma Inter.more (h : Inter x y z) (t : Boost d x u) (s : Boost d y v) :
    ∃ w, Boost d z w ∧ Inter u v w := by
  induction h generalizing u v with
  | start =>
    cases t
    cases s
    exact ⟨[],.nil,.start⟩
  | @fst a _ _ _ _ ih =>
    cases t with
    | next _ k t =>
      obtain ⟨w,hw,h'⟩ := ih t s
      exact ⟨_,.next a k hw,h'.strip _⟩
  | @snd a _ _ _ _ ih =>
    cases s with
    | next _ k s =>
      obtain ⟨w,hw,h'⟩ := ih t s
      exact ⟨_,.next a k hw,(h'.swap.strip _).swap⟩

lemma Inter.paint (h : Inter x y z) (c : ι → Bit) :
    Mix (x.map c) (y.map c) (z.map c) := by
  induction h with
  | start => exact .nil
  | fst _ ih => exact .left ih
  | snd _ ih => exact .right ih

lemma lift_mix {r b : Word} (h : Mix r b (z.map c)) :
    ∃ x y, Inter x y z ∧ x.map c = r ∧ y.map c = b := by
  induction z generalizing r b with
  | nil =>
    cases h
    exact ⟨[],[],.start,rfl,rfl⟩
  | cons a z ih =>
    rw [List.map_cons] at h
    cases h with
    | left ht =>
      obtain ⟨x,y,t,rfl,rfl⟩ := ih ht
      exact ⟨_,_,.fst t,rfl,rfl⟩
    | right ht =>
      obtain ⟨x,y,t,rfl,rfl⟩ := ih ht
      exact ⟨_,_,.snd t,rfl,rfl⟩

abbrev Edges (ι : Type) := List (ι × ι)

def Linked (c : ι → Bit) (w : List ι) (P : Edges ι) :=
  Inter (P.map Prod.fst) (P.map Prod.snd) w ∧ ∀ e ∈ P, c e.1 = c e.2

variable {P : Edges ι}

lemma bind_tags (h : x.map c = y.map c) :
    ∃ P : Edges ι, P.map Prod.fst = x ∧ P.map Prod.snd = y ∧
      ∀ e ∈ P, c e.1 = c e.2 := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => exact ⟨[],rfl,rfl,by simp⟩
    | cons => simp at h
  | cons a x ih =>
    cases y with
    | nil => simp at h
    | cons b y =>
      simp only [List.map_cons,List.cons.injEq] at h
      obtain ⟨Q,hx,hy,hQ⟩ := ih h.2
      refine ⟨(a,b)::Q,by simp [hx],by simp [hy],?_⟩
      intro e he
      rcases List.mem_cons.mp he with rfl|he
      · exact h.1
      · exact hQ _ he

lemma from_square (h : IsShuffleSquare (z.map c)) : ∃ P, Linked c z P := by
  obtain ⟨_,t⟩ := square_mix h
  obtain ⟨x,y,s,hx,hy⟩ := lift_mix t
  obtain ⟨P,rfl,rfl,tP⟩ := bind_tags (hx.trans hy.symm)
  exact ⟨P,s,tP⟩

lemma Linked.square (h : Linked c z P) : IsShuffleSquare (z.map c) := by
  have e : (P.map Prod.fst).map c = (P.map Prod.snd).map c := by
    rw [List.map_map,List.map_map]
    exact List.map_congr_left h.2
  have q := h.1.paint c
  rw [e] at q
  exact q.square

end HalfZero.Runs

namespace HalfZero.Runs
open OMA.S_shuffle_square_two_cuts

variable {ι : Type} {x y z : List ι} {d : ι → ℕ} {a b : ι}
    {c : ι → Bit} {P Q : Edges ι}

lemma Boost.trans (h : Boost d x y) (t : Boost d y z) : Boost d x z := by
  induction h generalizing z with
  | nil => exact t
  | next a k _ ih =>
    obtain ⟨u,v,rfl,hu,hv⟩ := t.parts
    obtain ⟨j,rfl⟩ := hu.block
    rw [add_assoc,← Nat.mul_add]
    exact .next a (k+j) (ih hv)

def cost (f : ι → ℕ) (e : ι × ι) := f e.1 + f e.2

lemma Linked.value (h : Linked c z P) (f : ι → ℕ) :
    load f z = load (cost f) P := by
  rw [h.1.weight f,load_map,load_map]
  clear h
  induction P with
  | nil => rfl
  | cons e P ih =>
    simp only [load_cons,cost] at *
    omega

/-- Duplicate both endpoints of one aligned pair in the same position
in the two strands. -/
lemma Linked.add (h : Linked c z P) (e : ι × ι) (he : e ∈ P)
    (hd : ∀ a b, c a = c b → d a = d b) :
    ∃ z' Q, Linked c z' Q ∧ Boost d z z' ∧ (∀ t ∈ P, t ∈ Q) ∧
      ∀ f, load f z' = load f z + d e.1 * cost f e := by
  have hc := h.2 _ he
  have hd' := hd _ _ hc
  obtain ⟨u,v,rfl⟩ := List.mem_iff_append.mp he
  let Q := u ++ List.replicate (1+d e.1) e ++ v
  have bst (g : ι × ι → ι) (hg : d (g e) = d e.1) :
      Boost d ((u ++ e::v).map g) (Q.map g) := by
    unfold Q
    rw [List.append_assoc,List.map_append,List.map_append,List.map_append,
      List.map_cons,List.map_replicate]
    apply (Boost.refl d _).app
    simpa only [hg,Nat.mul_one] using Boost.next (g e) 1 (Boost.refl d (v.map g))
  obtain ⟨z',ht,hi⟩ := h.1.more (bst Prod.fst rfl) (bst Prod.snd hd'.symm)
  have both (t : ι × ι) : t ∈ Q ↔ t ∈ u ++ e::v := by
    simp [Q,List.mem_replicate]
  have hq : Linked c z' Q := ⟨hi,fun t hm => h.2 t ((both t).mp hm)⟩
  refine ⟨z',Q,hq,ht,fun t hm => (both t).mpr hm,?_⟩
  intro f
  rw [h.value,hq.value]
  simp only [Q,load_append,load_cons,load_replicate,add_mul,one_mul]
  omega

lemma Linked.add_all (h : Linked c z P) (hd : ∀ a b, c a = c b → d a = d b)
    (q : Edges ι) (hq : ∀ e ∈ q, e ∈ P) :
    ∃ z', Boost d z z' ∧ IsShuffleSquare (z'.map c) ∧
      ∀ f, load f z' = load f z + load (fun e => d e.1 * cost f e) q := by
  induction q generalizing z P with
  | nil => exact ⟨z,.refl _ _,h.square,by simp⟩
  | cons e q ih =>
    obtain ⟨v,Q,hl,hb,hm,hw⟩ := h.add e (hq _ (by simp)) hd
    obtain ⟨u,ht,hu,hs⟩ := ih hl (fun t hq' => hm t (hq t (List.mem_cons_of_mem _ hq')))
    refine ⟨u,hb.trans ht,hu,?_⟩
    intro f
    rw [hs,hw,load_cons,add_assoc]

end HalfZero.Runs

namespace HalfZero.Runs
open Finset OMA.S_shuffle_square_two_cuts

variable {ι : Type} {x y : List ι} {P : Edges ι}
    {d v : ι → ℕ} {c : ι → Bit} {k : ℕ}

def Touch (P : Edges ι) (i j : ι) := (i,j) ∈ P ∨ (j,i) ∈ P

lemma load_le {α : Type} {f g : α → ℕ} {u : List α}
    (h : ∀ a ∈ u, f a ≤ g a) : load f u ≤ load g u := by
  induction u with
  | nil => exact le_rfl
  | cons a u ih =>
    exact Nat.add_le_add (h a (by simp)) (ih (fun t ht => h t (List.mem_cons_of_mem _ ht)))

variable [DecidableEq ι]

def hit (S : Finset ι) (a : ι) : ℕ := if a ∈ S then 1 else 0

def Follows (x : List ι) (p : ι → ℕ) :=
  ∀ S T : Finset ι, load (hit S) x ≤ load (hit T) x →
    ∑ i ∈ S, p i ≤ ∑ i ∈ T, p i

/-- It is enough to compare the sums within each color. -/
def Along (c : ι → Bit) (x : List ι) (p : ι → ℕ) :=
  ∀ S T : Finset ι, (∀ U : Finset ι, (∀ i ∈ U, ∀ j, c i = c j → j ∈ U) →
    load (hit (S ∩ U)) x ≤ load (hit (T ∩ U)) x) →
    ∑ i ∈ S, p i ≤ ∑ i ∈ T, p i

lemma load_hit (S : Finset ι) (x : List ι) :
    load (hit S) x = ∑ i ∈ S, x.count i := by
  classical
  induction x with
  | nil => simp
  | cons a x ih =>
    simp only [load_cons,ih,List.count_cons,beq_iff_eq,sum_add_distrib]
    simp [hit,add_comm]

lemma scale_test (h : ∀ a, d a * v a = k) (S : Finset ι) (x : List ι) :
    load (fun a => v a * hit S a) (copies d x) = k * load (hit S) x := by
  rw [load_copies,← load_scale]
  simp only [← mul_assoc,h]

lemma Linked.neighbors (h : Linked c (copies d x) P) (hk : 0 < k)
    (hdv : ∀ a, d a * v a = k) (hv : ∀ a b, c a = c b → v a = v b)
    {S T : Finset ι} (ht : ∀ a ∈ S, ∀ b, Touch P a b → b ∈ T) :
    load (hit S) x ≤ load (hit T) x := by
  apply Nat.le_of_mul_le_mul_left _ hk
  rw [← scale_test hdv,← scale_test hdv,h.value,h.value]
  apply load_le
  rintro ⟨a,b⟩ he
  have hc : v a = v b := hv _ _ (h.2 _ he)
  have f : a ∈ S → b ∈ T := fun ha => ht _ ha b (Or.inl he)
  have g : b ∈ S → a ∈ T := fun hb => ht _ hb a (Or.inr he)
  simp only [cost,hc,hit]
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
  · simp [ha,hb,f ha,g hb]
  · simp [ha,hb,f ha]
  · simp [ha,hb,g hb]
  · simp [ha,hb]

variable [Fintype ι]

abbrev Tokens (p : ι → ℕ) := Σ i : ι, Fin (p i)

omit [DecidableEq ι] in
lemma token_weight (p f : ι → ℕ) :
    ∑ i : Tokens p, f i.1 = ∑ i, p i * f i := by
  rw [Fintype.sum_sigma]
  simp

lemma token_hit (p : ι → ℕ) (S : Finset ι) :
    (univ.filter (fun t : Tokens p => t.1 ∈ S)).card = ∑ a ∈ S, p a := by
  have e := token_weight p (hit S)
  simp only [hit,mul_ite,mul_one,mul_zero] at e
  simpa only [sum_boole,Nat.cast_id,← sum_filter,filter_mem_eq_inter,univ_inter] using e

lemma lift_perm {p : ι → ℕ}
    (hp : ∀ S T : Finset ι, (∀ a ∈ S, ∀ b, Touch P a b → b ∈ T) →
      ∑ i ∈ S, p i ≤ ∑ i ∈ T, p i) :
    ∃ π : Equiv.Perm (Tokens p), ∀ i, Touch P i.1 (π i).1 := by
  classical
  let N := fun i : Tokens p => univ.filter (fun j : Tokens p => Touch P i.1 j.1)
  have hall (u : Finset (Tokens p)) : u.card ≤ (u.biUnion N).card := by
    let S := u.image Sigma.fst
    let T := univ.filter (fun b => ∃ a ∈ S, Touch P a b)
    have h := hp S T (fun a ha b hb => mem_filter.mpr ⟨mem_univ _,a,ha,hb⟩)
    rw [← token_hit,← token_hit] at h
    apply le_trans _ (le_trans h _)
    · apply card_le_card
      exact fun i hi => mem_filter.mpr ⟨mem_univ _,mem_image_of_mem _ hi⟩
    · apply card_le_card
      intro j hj
      obtain ⟨a,ha,hab⟩ := (mem_filter.mp (mem_filter.mp hj).2).2
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _,hab⟩⟩
  obtain ⟨f,hf,hm⟩ := (all_card_le_biUnion_card_iff_existsInjective' N).mp hall
  exact ⟨Equiv.ofBijective f ⟨hf,Finite.surjective_of_injective hf⟩,fun i => (mem_filter.mp (hm i)).2⟩

end HalfZero.Runs

namespace HalfZero.Runs
open Finset OMA.S_shuffle_square_two_cuts

variable {ι : Type} [DecidableEq ι] [Fintype ι] {x : List ι} {P : Edges ι}
    {d v p : ι → ℕ} {c : ι → Bit} {k : ℕ}

omit [DecidableEq ι] [Fintype ι] in
lemma total_list {α : Type} [Fintype α] (f : α → ℕ) :
    (univ.toList.map f).sum = ∑ a, f a := by
  simp

omit [DecidableEq ι] in
lemma choose_links (π : Equiv.Perm (Tokens p))
    (hπ : ∀ i, Touch P i.1 (π i).1) :
    ∃ Q : Edges ι, (∀ e ∈ Q, e ∈ P) ∧
      ∀ f, load (cost f) Q = 2 * ∑ a, p a * f a := by
  classical
  have he (i : Tokens p) : ∃ e ∈ P, ∀ f, cost f e = f i.1 + f (π i).1 := by
    rcases hπ i with h|h
    · exact ⟨_,h,fun _ => rfl⟩
    · exact ⟨_,h,fun _ => add_comm _ _⟩
  choose e hm hv using he
  refine ⟨univ.toList.map e,?_,?_⟩
  · intro j hj
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hj
    exact hm i
  intro f
  rw [load_map,load,total_list]
  simp only [hv,sum_add_distrib]
  have hs : ∑ i, f (π i).1 = ∑ i : Tokens p, f i.1 := Equiv.sum_comp π (fun i => f i.1)
  rw [hs,token_weight,two_mul]

/-- Every solution lifts by twice a vector respecting all subset
comparisons among the old run sizes. -/
theorem grow (h : IsShuffleSquare ((copies d x).map c)) (hk : 0 < k)
    (hdv : ∀ a, d a * v a = k) (hd : ∀ a b, c a = c b → d a = d b)
    (hv : ∀ a b, c a = c b → v a = v b)
    (hp : Along c x p) :
    ∃ y, Boost (fun _ => 1) x y ∧ IsShuffleSquare ((copies d y).map c) ∧
      ∀ i, y.count i = x.count i + 2*p i := by
  obtain ⟨P,hP⟩ := from_square h
  obtain ⟨π,hπ⟩ := lift_perm (P:=P) (p:=p)
    (by
      intro S T ht
      apply hp S T
      intro U hu
      apply hP.neighbors hk hdv hv
      intro a ha b hab
      have he : c a = c b := by
        rcases hab with hab|hab
        · exact hP.2 _ hab
        · exact (hP.2 _ hab).symm
      exact mem_inter.mpr ⟨ht a (mem_inter.mp ha).1 b hab,hu a (mem_inter.mp ha).2 b he⟩)
  obtain ⟨Q,hQ,hf⟩ := choose_links π hπ
  obtain ⟨z,ht,hz,hw⟩ := hP.add_all hd Q hQ
  obtain ⟨y,hb,rfl⟩ := ht.pull
  refine ⟨y,hb,hz,?_⟩
  intro i
  let f := hit ({i} : Finset ι)
  have he : load (fun e => d e.1 * cost (fun a => v a * f a) e) Q = k * load (cost f) Q := by
    rw [← load_scale,load,load]
    apply congrArg List.sum
    apply List.map_congr_left
    rintro ⟨a,b⟩ ha
    have e : d a = d b := hd _ _ (hP.2 _ (hQ _ ha))
    simp only [cost,mul_add,← mul_assoc,hdv,show d a * v b = k by rw [e,hdv]]
  have ha := hw (fun a => v a * f a)
  rw [he,hf] at ha
  have hf' : ∑ a, p a * f a = p i := by simp [f,hit]
  rw [hf'] at ha
  unfold f at ha
  rw [scale_test hdv,scale_test hdv] at ha
  simp only [load_hit,sum_singleton] at ha
  rw [← Nat.mul_add] at ha
  exact Nat.eq_of_mul_eq_mul_left hk ha

end HalfZero.Runs

namespace HalfZero.Runs
open Flex OMA.S_shuffle_square_two_cuts

variable {ι : Type} {z : List ι} {c : ι → Bit} {a b : Word}
    {x : Fin 3 → List ι} {d : ι → ℕ}

def join (x : Fin 3 → List ι) := (List.ofFn x).flatten

lemma join_eq (x : Fin 3 → List ι) : join x = x 0 ++ x 1 ++ x 2 := by
  simp only [join,List.ofFn_succ,List.ofFn_zero,List.flatten_cons,List.flatten_nil,
    List.append_nil,List.append_assoc]
  rfl

lemma weight_join (f : ι → ℕ) (x : Fin 3 → List ι) :
    load f (join x) = ∑ i, load f (x i) := by
  rw [join_eq]
  simp [load_append,Fin.sum_univ_succ]

lemma weight_turn (f : ι → ℕ) (x : Fin 3 → List ι) (σ : Equiv.Perm (Fin 3)) :
    load f (join (x ∘ σ)) = load f (join x) := by
  rw [weight_join,weight_join]
  exact Equiv.sum_comp σ (fun i => load f (x i))

lemma join_map (c : ι → Bit) (x : Fin 3 → List ι) :
    (join x).map c = join (fun i => (x i).map c) := by
  simp [join_eq]

lemma lift_append (h : z.map c = a ++ b) :
    ∃ x y, z = x ++ y ∧ a = x.map c ∧ b = y.map c := by
  refine ⟨z.take a.length,z.drop a.length,(List.take_append_drop _ _).symm,?_,?_⟩
  · rw [List.map_take,h,List.take_left]
  · rw [List.map_drop,h,List.drop_left]

lemma split_blocks {P : Word → Prop} (h : Blocks P (z.map c)) :
    ∃ (x : Fin 3 → List ι) (σ : Equiv.Perm (Fin 3)),
      z = join x ∧ P ((join (x ∘ σ)).map c) := by
  obtain ⟨a,b,t,h,σ,hp⟩ := h
  obtain ⟨u,v,rfl,ha,rfl⟩ := lift_append h
  obtain ⟨r,s,rfl,rfl,rfl⟩ := lift_append ha.symm
  let X := ![r,s,v]
  refine ⟨X,σ,by rw [join_eq]; rfl,?_⟩
  have e : (fun i => (X i).map c) = ![r.map c,s.map c,v.map c] := by
    funext i
    fin_cases i <;> rfl
  rw [join_map]
  change P (join ((fun i => (X i).map c) ∘ σ))
  rw [e]
  exact hp

lemma collect {P : Word → Prop} (σ : Equiv.Perm (Fin 3))
    (h : P ((join (x ∘ σ)).map c)) : Blocks P ((join x).map c) := by
  refine ⟨(x 0).map c,(x 1).map c,(x 2).map c,by simp [join_eq],σ,?_⟩
  have e : (fun i => (x i).map c) = ![(x 0).map c,(x 1).map c,(x 2).map c] := by
    funext i
    fin_cases i <;> rfl
  rw [join_map] at h
  change P (join ((fun i => (x i).map c) ∘ σ)) at h
  rw [e] at h
  exact h

lemma more_join (h : Boost d (join x) z) :
    ∃ y : Fin 3 → List ι, z = join y ∧ ∀ i, Boost d (x i) (y i) := by
  rw [join_eq] at h
  obtain ⟨u,v,rfl,hu,hv⟩ := h.parts
  obtain ⟨a,b,rfl,ha,hb⟩ := hu.parts
  refine ⟨![a,b,v],by rw [join_eq]; rfl,?_⟩
  intro i
  fin_cases i
  · exact ha
  · exact hb
  · exact hv

lemma join_more {y : Fin 3 → List ι} (h : ∀ i, Boost d (x i) (y i)) :
    Boost d (join x) (join y) := by
  rw [join_eq,join_eq]
  exact ((h 0).app (h 1)).app (h 2)

lemma back_turn (σ : Equiv.Perm (Fin 3)) (h : Boost d (join (x ∘ σ)) z) :
    ∃ y, Boost d (join x) (join y) ∧ z = join (y ∘ σ) := by
  obtain ⟨u,rfl,hu⟩ := more_join h
  refine ⟨u ∘ σ.symm,join_more ?_,?_⟩
  · intro i
    simpa only [Function.comp_apply,Equiv.apply_symm_apply] using hu (σ.symm i)
  · simp [Function.comp_def]

end HalfZero.Runs

namespace HalfZero.Runs
open Flex OMA.S_shuffle_square_two_cuts

variable {ι : Type} {x : List ι} {c : ι → Bit} {k : ℕ}

def layers (k : ℕ) (c : ι → Bit) (i : ι) := if c i = 0 then k else 1
def charge (k : ℕ) (c : ι → Bit) (i : ι) := if c i = 0 then 1 else k

def Accepts (k : ℕ) (w : Word) := IsShuffleSquare (stretch k w)

lemma copy_map (k : ℕ) (c : ι → Bit) (x : List ι) :
    (copies (layers k c) x).map c = stretch k (x.map c) := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    rw [copies_cons,List.map_append,List.map_replicate,ih,List.map_cons]
    unfold layers stretch
    rw [List.flatMap_cons]
    generalize c a = b
    fin_cases b <;> rfl

variable [DecidableEq ι] [Fintype ι] {p : ι → ℕ}

lemma grow_test (hk : 0 < k) (h : Accepts k (x.map c)) (hp : Along c x p) :
    ∃ y, Boost (fun _ => 1) x y ∧ Accepts k (y.map c) ∧
        ∀ i, y.count i = x.count i + 2*p i := by
  unfold Accepts at *
  rw [← copy_map] at h
  have he (a) : layers k c a * charge k c a = k := by
    unfold layers charge
    split <;> simp
  obtain ⟨y,hb,hs,hc⟩ := grow h hk he
    (by intro a b hab; simp [layers,hab]) (by intro a b hab; simp [charge,hab]) hp
  rw [copy_map] at hs
  exact ⟨_,hb,hs,hc⟩

omit [Fintype ι] in
lemma count_turn (x : Fin 3 → List ι) (σ : Equiv.Perm (Fin 3)) (i : ι) :
    (join (x ∘ σ)).count i = (join x).count i := by
  simpa only [load_hit,Finset.sum_singleton] using weight_turn (hit {i}) x σ

theorem grow_cuts (hk : 0 < k) (h : Blocks (Accepts k) (x.map c)) (hp : Along c x p) :
    ∃ y, Boost (fun _ => 1) x y ∧ Blocks (Accepts k) (y.map c) ∧
        ∀ i, y.count i = x.count i + 2*p i := by
  obtain ⟨u,σ,rfl,hu⟩ := split_blocks h
  have ht : Along c (join (u ∘ σ)) p := by
    intro S T he
    apply hp S T
    intro U hu
    simpa only [weight_turn] using he U hu
  obtain ⟨z,hb,hs,hz⟩ := grow_test hk hu ht
  obtain ⟨v,hv,rfl⟩ := back_turn σ hb
  refine ⟨_,hv,collect σ hs,?_⟩
  intro i
  simpa only [count_turn] using hz i

end HalfZero.Runs

namespace HalfZero.Runs
open Flex OMA.S_shuffle_square_two_cuts

variable {ι : Type} [DecidableEq ι] {s y : List ι} {a b p : ι → ℕ} {k : ℕ}

lemma outside {i : ι} (h : i ∉ s) : (copies a s).count i = 0 := by
  apply List.count_eq_zero.mpr
  intro hi
  obtain ⟨j,hj,hij⟩ := List.mem_flatMap.mp hi
  exact h ((List.mem_replicate.mp hij).2.symm ▸ hj)

lemma sizes (hs : s.Nodup) {i : ι} (hi : i ∈ s) :
    (copies a s).count i = a i := by
  induction s with
  | nil => simp at hi
  | cons j s ih =>
    obtain ⟨hj,hd⟩ := List.nodup_cons.mp hs
    rw [copies_cons,List.count_append,List.count_replicate]
    rcases List.mem_cons.mp hi with rfl|hi
    · simp [outside (a:=a) hj]
    · have h : j ≠ i := fun e => hj (e.symm ▸ hi)
      simp [h,ih hd hi]

omit [DecidableEq ι] in
lemma same_support {i : ι} (ht : Boost (fun _ => 1) s y) (hi : i ∈ y) : i ∈ s := by
  induction ht with
  | nil => simp at hi
  | next a k _ ih =>
    rcases List.mem_append.mp hi with hi|hi
    · exact List.mem_cons.mpr (Or.inl (List.mem_replicate.mp hi).2)
    · exact List.mem_cons_of_mem _ (ih hi)

lemma restored (hs : s.Nodup) (ht : Boost (fun _ => 1) (copies a s) y)
    (hy : ∀ i ∈ s, y.count i = b i) : y = copies b s := by
  induction s generalizing y with
  | nil =>
    change Boost _ [] y at ht
    cases ht
    rfl
  | cons j s ih =>
    obtain ⟨hj,hd⟩ := List.nodup_cons.mp hs
    rw [copies_cons] at ht
    obtain ⟨u,v,rfl,hu,hv⟩ := ht.parts
    obtain ⟨m,rfl⟩ := hu.block
    have hz : v.count j = 0 := by
      apply List.count_eq_zero.mpr
      exact fun he => (List.count_eq_zero.mp (outside (a:=a) hj)) (same_support hv he)
    have hm := hy j (by simp)
    simp only [List.count_append,List.count_replicate,beq_self_eq_true,if_true,hz,
      Nat.add_zero] at hm
    have hf : v = copies b s := by
      apply ih hd hv
      intro i hi
      have h : j ≠ i := fun e => hj (e.symm ▸ hi)
      simpa [List.count_replicate,h] using hy i (List.mem_cons_of_mem _ hi)
    rw [copies_cons,hm,hf]

/-- Every weak comparison of two subset sums that holds for a
also holds for p. In particular all ties are respected. -/
def Respects (a p : ι → ℕ) :=
  ∀ S T : Finset ι, ∑ i ∈ S, a i ≤ ∑ i ∈ T, a i →
    ∑ i ∈ S, p i ≤ ∑ i ∈ T, p i

lemma follows_of (hs : s.Nodup) (hu : ∀ i, i ∈ s) (h : Respects a p) :
    Follows (copies a s) p := by
  intro S T he
  rw [load_hit,load_hit] at he
  have t (i : ι) := sizes (a:=a) hs (hu i)
  simp only [t] at he
  exact h _ _ he

/-- Materialize a list of runs. A tag may have size zero. -/
def word (c : ι → Bit) (a : ι → ℕ) (s : List ι) := (copies a s).map c

variable [Fintype ι] {c : ι → Bit}

theorem extend (hs : s.Nodup) (hu : ∀ i, i ∈ s) (hk : 0 < k)
    (he : ∀ i, b i = a i + 2*p i) (hp : Respects a p)
    (h : Blocks (Accepts k) (word c a s)) :
    Blocks (Accepts k) (word c b s) := by
  have ht : Along c (copies a s) p := by
    intro S T ho
    apply follows_of hs hu hp S T
    simpa using ho Finset.univ (fun _ _ _ _ => Finset.mem_univ _)
  obtain ⟨z,hz,hb,hm⟩ := grow_cuts hk h ht
  have heq : z = copies b s := by
    refine restored hs hz ?_
    intro i hi
    rw [hm,he,sizes hs hi]
  rw [heq] at hb
  exact hb

theorem extend_price (hs : s.Nodup) (hu : ∀ i, i ∈ s)
    (he : ∀ i, b i = a i + 2*p i) (hp : Respects a p)
    (h : Blocks Feasible (word c a s)) :
    Blocks Feasible (word c b s) := by
  have hr : Feasible = Accepts 2 := by
    funext w
    exact propext ((feasible_iff _).trans (by rw [Accepts,double]))
  rw [hr] at h ⊢
  exact extend hs hu (by decide) he hp h

theorem extend_square (hs : s.Nodup) (hu : ∀ i, i ∈ s)
    (he : ∀ i, b i = a i + 2*p i) (hp : Respects a p)
    (h : Blocks IsShuffleSquare (word c a s)) :
    Blocks IsShuffleSquare (word c b s) := by
  have hr : IsShuffleSquare = Accepts 1 := by
    funext w
    rw [Accepts,stretch_one]
  rw [hr] at h ⊢
  exact extend hs hu (by decide) he hp h

end HalfZero.Runs

namespace HalfZero.Runs

variable {ι : Type} [Fintype ι]

/-- With n tagged runs the search can be restricted to individual
lengths strictly less than this number. -/
def cutoff (n : ℕ) := (n+2)^(n+1)

lemma in_box {x y C : ℕ} (hc : 0 < C) (h : x/C = y/C) : x ≤ y+(C-1) := by
  have hx := Nat.mod_add_div x C
  have hy := Nat.mod_add_div y C
  rw [h] at hx
  have := Nat.mod_lt x hc
  omega

lemma subtract_phases {r l w T C : ℕ} (hc : 0 < C) (h : l < r)
    (e : (l*w%T)/C = (r*w%T)/C) :
    let q := r-l
    let p := r*w/T - l*w/T
    q*w ≤ T*p+(C-1) ∧ T*p ≤ q*w+(C-1) := by
  have hl := Nat.mod_add_div (l*w) T
  have hr := Nat.mod_add_div (r*w) T
  have a := in_box hc e
  have b := in_box hc e.symm
  have h₁ := Nat.mul_le_mul_right w h.le
  have h₂ := Nat.mul_le_mul_left T (show l*w/T ≤ r*w/T from Nat.div_le_div_right h₁)
  dsimp only
  rw [Nat.sub_mul,Nat.mul_sub]
  omega

lemma pigeon (a : ι → ℕ) :
    let n := Fintype.card ι
    let C := (n+2)^n
    let T := cutoff n
    ∃ q : ℕ, 0 < q ∧ q ≤ C ∧ ∃ p : ι → ℕ, ∀ i,
      q * a i ≤ T * p i + (C-1) ∧ T * p i ≤ q * a i + (C-1) := by
  classical
  intro n C T
  have hc : 0 < C := by unfold C; positivity
  have ht : T = (n+2)*C := by unfold T cutoff C; rw [pow_succ']
  have ht' : 0 < T := by rw [ht]; positivity
  let f : Fin (C+1) → ι → Fin (n+2) := fun j i =>
    ⟨(j.val*a i % T)/C,by
      apply (Nat.div_lt_iff_lt_mul hc).mpr
      rw [← ht]
      exact Nat.mod_lt _ ht'⟩
  have small : Fintype.card (ι → Fin (n+2)) < Fintype.card (Fin (C+1)) := by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
    exact Nat.lt_succ_self C
  obtain ⟨l,r,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f small
  have take (l r : Fin (C+1)) (h : l < r) (g : f l = f r) :
      ∃ q : ℕ, 0 < q ∧ q ≤ C ∧ ∃ p : ι → ℕ, ∀ i,
        q * a i ≤ T * p i + (C-1) ∧ T * p i ≤ q * a i + (C-1) := by
    refine ⟨r.val-l.val,Nat.sub_pos_of_lt h,by omega,
      fun i => r.val*a i/T - l.val*a i/T,?_⟩
    intro i
    exact subtract_phases hc (show l.val < r.val from h) (congrArg Fin.val (congrFun g i))
  rcases lt_or_gt_of_ne hne with h|h
  · exact take l r h he
  · exact take r l h he.symm

end HalfZero.Runs

namespace HalfZero.Runs
open Finset

variable {ι : Type} [Fintype ι] {a p b : ι → ℕ} {D E q T : ℕ}

omit [Fintype ι] in
lemma subset_bound (h : ∀ i, q * a i ≤ D * p i + E) (S : Finset ι) :
    q * (∑ i ∈ S, a i) ≤ D * (∑ i ∈ S, p i) + S.card * E := by
  simpa only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul] using
    sum_le_sum (s:=S) (fun i _ => h i)

lemma ordered (hb : Fintype.card ι * E < D)
    (h : ∀ i, q*a i ≤ D*p i + E ∧ D*p i ≤ q*a i + E) : Respects a p := by
  classical
  intro S T he
  let U := S \ T
  let V := T \ S
  have hd : Disjoint U V := by
    exact disjoint_left.mpr fun i hu hv => (mem_sdiff.mp hu).2 (mem_sdiff.mp hv).1
  have hc : U.card + V.card ≤ Fintype.card ι := by
    rw [← card_union_of_disjoint hd]
    exact card_le_univ _
  have sub (f : ι → ℕ) :
      ∑ i ∈ S, f i ≤ ∑ i ∈ T, f i ↔ ∑ i ∈ U, f i ≤ ∑ i ∈ V, f i := by
    have x : (∑ i ∈ U, f i)+(∑ i ∈ S ∩ T, f i) = ∑ i ∈ S, f i :=
      by
        have hU : U = S \ (S ∩ T) := by ext; simp [U]
        rw [hU]
        exact sum_sdiff inter_subset_left
    have y : (∑ i ∈ V, f i)+(∑ i ∈ S ∩ T, f i) = ∑ i ∈ T, f i := by
      rw [inter_comm]
      have hV : V = T \ (T ∩ S) := by ext; simp [V]
      rw [hV]
      exact sum_sdiff inter_subset_left
    omega
  apply (sub p).mpr
  by_contra! hlt
  have h₁ := Nat.mul_le_mul_left q ((sub a).mp he)
  have h₂ := subset_bound (fun i => (h i).2) U
  have h₃ := subset_bound (fun i => (h i).1) V
  have h₄ := Nat.mul_le_mul_left D hlt
  have h₅ := Nat.mul_le_mul_right E hc
  rw [Nat.mul_succ] at h₄
  rw [Nat.add_mul] at h₅
  omega

omit [Fintype ι] in
lemma too_big {i : ι} (ha : T ≤ a i) (hq : 0 < q) (he : E < T)
    (h : ∀ j, q*a j ≤ T*p j + E) : 0 < p i := by
  have hv := h i
  have hu := Nat.mul_le_mul_right (a i) hq
  rw [Nat.one_mul] at hu
  by_contra! h₁
  rw [show p i = 0 by omega,Nat.mul_zero] at hv
  omega

lemma remainder {a p : ℕ} (he : E < D)
    (ht : T = D + 2*q)
    (h : q*a ≤ T*p + E ∧ T*p ≤ q*a + E) :
    a = (a-2*p) + 2*p ∧ (0 < a → 0 < a-2*p) ∧
      q*(a-2*p) ≤ D*p+E ∧ D*p ≤ q*(a-2*p)+E := by
  have hw : q*(2*p) = 2*q*p := by ring
  rw [ht,Nat.add_mul,← hw] at h
  have h₁ : 0 < p → 2*p < a := by
    intro hp
    have hz := Nat.mul_le_mul_left D hp
    rw [Nat.mul_one] at hz
    by_contra! hlt
    have hf := Nat.mul_le_mul_left q hlt
    omega
  have h₂ : 2*p ≤ a := by omega
  rw [Nat.mul_sub]
  have h₃ := Nat.mul_le_mul_left q h₂
  omega

/-- Subtract twice an integral direction, without changing support.
The smaller lengths still force every subset comparison of the
direction. -/
theorem smaller (a : ι → ℕ) (i : ι) (ha : cutoff (Fintype.card ι) ≤ a i) :
    ∃ b p : ι → ℕ, (∀ j, a j = b j + 2*p j) ∧
      (∀ j, 0 < a j → 0 < b j) ∧ b i < a i ∧ Respects b p := by
  let n := Fintype.card ι
  let C := (n+2)^n
  let T := cutoff n
  have h₀ : 0 < n := Fintype.card_pos_iff.mpr ⟨i⟩
  have hc : 0 < C := by unfold C; positivity
  have ht : T = n*C + 2*C := by unfold T cutoff C; rw [pow_succ',add_mul]
  obtain ⟨q,hq,hb,p,hp⟩ := pigeon a
  change q ≤ C at hb
  change ∀ j, q*a j ≤ T*p j+(C-1) ∧ T*p j ≤ q*a j+(C-1) at hp
  let D := T - 2*q
  have he : T = D+2*q := by unfold D; omega
  have hz : n*(C-1) < D := by
    have hu := Nat.mul_lt_mul_of_pos_left (show C-1 < C by omega) h₀
    unfold D
    omega
  have hd : C-1 < D := lt_of_le_of_lt (by simpa using Nat.mul_le_mul_right (C-1) h₀) hz
  have hw := too_big (T:=T) (i:=i) ha hq (by omega : C-1 < T) (fun j => (hp j).1)
  have hrem (j : ι) := remainder hd he (hp j)
  refine ⟨fun j => a j-2*p j,p,fun j => (hrem j).1,fun j => (hrem j).2.1,?_,?_⟩
  · have := (hrem i).1
    dsimp only
    omega
  · exact ordered hz (fun j => (hrem j).2.2)

end HalfZero.Runs

namespace HalfZero.Runs
open Finset Flex OMA.S_shuffle_square_two_cuts

variable {ι : Type} [Fintype ι] {s : List ι}

/-- A finite sequence of admissible run increments. -/
inductive Builds : (ι → ℕ) → (ι → ℕ) → Prop
  | self (a) : Builds a a
  | step {a b p w} (h : Builds a b) (hp : Respects b p)
      (hw : ∀ i, w i = b i + 2*p i) : Builds a w

/-- Compress every run while keeping its parity and preserving the
ability to reconstruct solutions. -/
theorem compress (a : ι → ℕ) :
    ∃ b : ι → ℕ, (∀ i, b i < cutoff (Fintype.card ι)) ∧
      (∀ i, b i ≤ a i ∧ b i%2 = a i%2 ∧ (0 < a i → 0 < b i)) ∧ Builds b a := by
  classical
  by_cases h : ∀ i, a i < cutoff (Fintype.card ι)
  · exact ⟨a,h,fun _ => ⟨le_rfl,rfl,id⟩,.self a⟩
  push Not at h
  obtain ⟨i,hi⟩ := h
  obtain ⟨b,p,he,hp,hb,hr⟩ := smaller a i hi
  have hlt : ∑ j, b j < ∑ j, a j := by
    refine sum_lt_sum (fun j _ => ?_) ⟨i,mem_univ _,hb⟩
    rw [he]
    omega
  obtain ⟨t,ht,hu,hv⟩ := compress b
  refine ⟨t,ht,?_,.step hv hr he⟩
  intro j
  obtain ⟨hm,hn,ho⟩ := hu j
  have hs := he j
  exact ⟨by omega,by omega,fun hj => ho (hp j hj)⟩
termination_by ∑ j, a j

variable [DecidableEq ι] {a b : ι → ℕ} {c : ι → Bit} {k : ℕ}

theorem Builds.transfer (h : Builds a b) (hs : s.Nodup) (hu : ∀ i, i ∈ s)
    (hk : 0 < k) (t : Blocks (Accepts k) (word c a s)) :
    Blocks (Accepts k) (word c b s) := by
  induction h with
  | self => exact t
  | step _ hp hw ih => exact extend hs hu hk hw hp ih

lemma Builds.price (h : Builds a b) (hs : s.Nodup) (hu : ∀ i, i ∈ s)
    (t : Blocks Feasible (word c a s)) : Blocks Feasible (word c b s) := by
  induction h with
  | self => exact t
  | step _ hp hw ih => exact extend_price hs hu hw hp ih

lemma Builds.square (h : Builds a b) (hs : s.Nodup) (hu : ∀ i, i ∈ s)
    (t : Blocks IsShuffleSquare (word c a s)) :
    Blocks IsShuffleSquare (word c b s) := by
  induction h with
  | self => exact t
  | step _ hp hw ih => exact extend_square hs hu hw hp ih

end HalfZero.Runs

namespace HalfZero.Runs
open Finset Flex OMA.S_shuffle_square_two_cuts

variable {ι J : Type} [DecidableEq ι] [Fintype ι] [Fintype J]
    {s : List ι} {c : ι → Bit} {a b : J → ℕ} {k : ℕ}

omit [Fintype ι] in
lemma along_one (g : J → ι) (hg : Function.Injective g)
    (hc : ∀ i t, c (g i) = c t → ∃ j, g j = t)
    (e : (J → ℕ) → ι → ℕ) (he : ∀ u i, e u (g i) = u i)
    (hfix : ∀ u v t, (∀ j, g j ≠ t) → e u t = e v t)
    (hs : s.Nodup) (hu : ∀ i, i ∈ s)
    {p : J → ℕ} (hp : Respects a p) (h : ∀ i, b i = a i + 2*p i) :
    ∃ r : ι → ℕ, (∀ i, e b i = e a i + 2*r i) ∧ Along c (copies (e a) s) r := by
  classical
  let r (i : ι) := (e b i - e a i)/2
  have rg (i : J) : r (g i) = p i := by
    unfold r
    rw [he,he,h]
    omega
  have ro (t : ι) (hf : ∀ j, g j ≠ t) : r t = 0 := by
    unfold r
    rw [hfix b a t hf]
    omega
  refine ⟨r,?_,?_⟩
  · intro i
    by_cases hi : ∃ j, g j = i
    · obtain ⟨j,rfl⟩ := hi
      rw [rg,he,he,h]
    · push Not at hi
      rw [ro i hi,hfix b a i hi]
      simp
  intro S T hf
  let U := univ.image g
  let src (A : Finset ι) := univ.filter (fun j => g j ∈ A)
  have cut (A : Finset ι) : A ∩ U = (src A).image g := by
    ext i
    simp only [U,src,mem_inter,mem_image,mem_univ,true_and,mem_filter]
    constructor
    · rintro ⟨hi,j,rfl⟩
      exact ⟨j,hi,rfl⟩
    · rintro ⟨j,hj,rfl⟩
      exact ⟨hj,j,rfl⟩
  have occ (A : Finset ι) :
      load (hit (A ∩ U)) (copies (e a) s) = ∑ j ∈ src A, a j := by
    rw [load_hit,cut,sum_image hg.injOn]
    exact sum_congr rfl fun j _ => (sizes hs (hu (g j))).trans (he a j)
  have total (A : Finset ι) : ∑ i ∈ A, r i = ∑ j ∈ src A, p j := by
    have r' : ∑ i ∈ A ∩ U, r i = ∑ i ∈ A, r i := by
      apply sum_subset inter_subset_left
      intro i hi hn
      apply ro
      rintro j rfl
      exact hn (mem_inter.mpr ⟨hi,mem_image_of_mem _ (mem_univ _)⟩)
    rw [← r',cut,sum_image hg.injOn]
    exact sum_congr rfl fun j _ => rg j
  have hU : ∀ i ∈ U, ∀ j, c i = c j → j ∈ U := by
    intro i hi j hij
    obtain ⟨u,_,rfl⟩ := mem_image.mp hi
    obtain ⟨v,rfl⟩ := hc u j hij
    exact mem_image_of_mem _ (mem_univ _)
  have hh := hf U hU
  rw [occ,occ] at hh
  rw [total,total]
  exact hp _ _ hh

theorem Builds.transfer_one (h : Builds a b) (g : J → ι) (hg : Function.Injective g)
    (hc : ∀ i t, c (g i) = c t → ∃ j, g j = t)
    (e : (J → ℕ) → ι → ℕ) (he : ∀ u i, e u (g i) = u i)
    (hfix : ∀ u v t, (∀ j, g j ≠ t) → e u t = e v t)
    (hs : s.Nodup) (hu : ∀ i, i ∈ s) (hk : 0 < k)
    (t : Blocks (Accepts k) (word c (e a) s)) :
    Blocks (Accepts k) (word c (e b) s) := by
  induction h with
  | self => exact t
  | @step b p w _ hp hw ih =>
    obtain ⟨r,hr,hf⟩ := along_one g hg hc e he hfix hs hu hp hw
    obtain ⟨z,hz,hb,hm⟩ := grow_cuts hk ih hf
    have heq : z = copies (e w) s := by
      refine restored (b:=e w) hs hz ?_
      intro i hi
      rw [hm,hr,sizes hs hi]
    rw [heq] at hb
    exact hb

end HalfZero.Runs

namespace HalfZero.Runs
open Flex OMA.S_shuffle_square_two_cuts

variable {ι : Type} {s : List ι}

/-- Read alternating zero and one runs, allowing empty runs. -/
def pairs (a b : ι → ℕ) (s : List ι) : Word :=
  s.flatMap fun i => z (a i) ++ run 1 (b i)

def tags (s : List ι) : List (ι × Bit) :=
  s.flatMap fun i => [(i,0),(i,1)]

def both (a b : ι → ℕ) (t : ι × Bit) := if t.2 = 0 then a t.1 else b t.1

lemma mem_tags (i : ι) (x : Bit) : (i,x) ∈ tags s ↔ i ∈ s := by
  induction s with
  | nil => simp [tags]
  | cons a s ih =>
    change (i,x) ∈ (a,0)::(a,1)::tags s ↔ _
    simp only [List.mem_cons,ih,Prod.mk.injEq]
    fin_cases x <;> simp

lemma unique_tags (hs : s.Nodup) : (tags s).Nodup := by
  induction s with
  | nil => exact List.nodup_nil
  | cons a s ih =>
    obtain ⟨ha,hs⟩ := List.nodup_cons.mp hs
    change ((a,0)::(a,1)::tags s).Nodup
    simp [List.nodup_cons,mem_tags,ha,ih hs]

lemma as_word (a b : ι → ℕ) (s : List ι) :
    pairs a b s = word Prod.snd (both a b) (tags s) := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    change z (a i) ++ run 1 (b i) ++ pairs a b s =
      word Prod.snd (both a b) ((i,0)::(i,1)::tags s)
    rw [ih]
    simp [word,copies_cons,List.map_replicate,both,z,run]

lemma pairs_first (a b : ι → ℕ) (s : List ι) :
    (pairs a b s).count 0 = load a s := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    change (z (a i) ++ run 1 (b i) ++ pairs a b s).count 0 = _
    simp [ih,z,run,List.count_replicate]

lemma pairs_second (a b : ι → ℕ) (s : List ι) :
    (pairs a b s).count 1 = load b s := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    change (z (a i) ++ run 1 (b i) ++ pairs a b s).count 1 = _
    simp [ih,z,run,List.count_replicate]

variable [DecidableEq ι] [Fintype ι] {a b a' b' : ι → ℕ} {k : ℕ}

theorem first_transfer (ha : Builds a a') (hs : s.Nodup) (hu : ∀ i, i ∈ s)
    (hk : 0 < k) (t : Blocks (Accepts k) (pairs a b s)) :
    Blocks (Accepts k) (pairs a' b s) := by
  rw [as_word] at t ⊢
  refine Builds.transfer_one ha (fun i => (i,(0 : Bit))) ?_ ?_ (fun u => both u b)
    (fun _ _ => rfl) ?_ (unique_tags hs) ?_ hk t
  · intro i j h
    exact (Prod.mk.inj h).1
  · rintro i ⟨j,x⟩ he
    exact ⟨j,Prod.ext rfl he⟩
  · rintro u v ⟨i,x⟩ h
    have hz : x ≠ 0 := by intro e; exact h i (Prod.ext rfl e.symm)
    simp [both,hz]
  · exact fun i => (mem_tags i.1 i.2).mpr (hu _)

theorem second_transfer (hb : Builds b b') (hs : s.Nodup) (hu : ∀ i, i ∈ s)
    (hk : 0 < k) (t : Blocks (Accepts k) (pairs a b s)) :
    Blocks (Accepts k) (pairs a b' s) := by
  rw [as_word] at t ⊢
  refine Builds.transfer_one hb (fun i => (i,(1 : Bit))) ?_ ?_ (both a)
    (fun _ _ => rfl) ?_ (unique_tags hs) ?_ hk t
  · intro i j h
    exact (Prod.mk.inj h).1
  · rintro i ⟨j,x⟩ he
    exact ⟨j,Prod.ext rfl he⟩
  · rintro u v ⟨i,x⟩ h
    fin_cases x
    · rfl
    · exact (h i rfl).elim
  · exact fun i => (mem_tags i.1 i.2).mpr (hu _)

end HalfZero.Runs

namespace HalfZero.Runs
open Flex OMA.S_shuffle_square_two_cuts

variable {ι : Type} {a b : ι → ℕ} {n : ℕ}

lemma load_parity (h : ∀ i, b i % 2 = a i % 2) (s : List ι) :
    load b s % 2 = load a s % 2 := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    rw [load_cons,load_cons,Nat.add_mod,Nat.add_mod (a i),h,ih]

lemma load_bound (h : ∀ i, b i < n) (s : List ι) : load b s ≤ s.length * (n-1) := by
  induction s with
  | nil => simp
  | cons i s ih =>
    rw [load_cons,List.length_cons,Nat.succ_mul]
    have := h i
    omega

lemma ordinary : Accepts 1 = IsShuffleSquare := by
  funext w
  rw [Accepts,stretch_one]

lemma relaxed : Accepts 2 = Feasible := by
  funext w
  rw [Accepts,double]
  exact propext (feasible_iff _).symm

/-- Two types of solution transfer simultaneously, after reducing
the run lengths of both letters independently. -/
theorem finite_pairs [Fintype ι] (a b : ι → ℕ) (s : List ι) (hn : s.Nodup)
    (hu : ∀ i, i ∈ s) :
    ∃ r t : ι → ℕ,
      (∀ i, r i < cutoff (Fintype.card ι) ∧ t i < cutoff (Fintype.card ι)) ∧
      (∀ i, r i ≤ a i ∧ r i%2 = a i%2 ∧ (0 < a i → 0 < r i)) ∧
      (∀ i, t i ≤ b i ∧ t i%2 = b i%2 ∧ (0 < b i → 0 < t i)) ∧
      (Blocks Feasible (pairs r t s) → Blocks Feasible (pairs a b s)) ∧
      (Blocks IsShuffleSquare (pairs r t s) → Blocks IsShuffleSquare (pairs a b s)) := by
  classical
  obtain ⟨r,hr,hra,h₁⟩ := compress a
  obtain ⟨t,ht,htb,h₂⟩ := compress b
  have aux (k : ℕ) (hk : 0 < k) (h : Blocks (Accepts k) (pairs r t s)) :
      Blocks (Accepts k) (pairs a b s) :=
    second_transfer h₂ hn hu hk (first_transfer h₁ hn hu hk h)
  refine ⟨r,t,fun i => ⟨hr i,ht i⟩,hra,htb,?_,?_⟩
  · simpa only [relaxed] using aux 2 (by decide)
  · simpa only [ordinary] using aux 1 (by decide)

def order (n : ℕ) : List (Option (Fin n)) := (List.finRange n).map some ++ [none]

lemma order_unique (n : ℕ) : (order n).Nodup := by
  have h := (List.nodup_finRange n).map (show Function.Injective (@some (Fin n)) from
    fun _ _ he => Option.some.inj he)
  simp [order,List.nodup_append,h]

lemma order_all (i : Option (Fin n)) : i ∈ order n := by
  cases i <;> simp [order,List.mem_finRange]

def gaps (g : List ℕ) (t : ℕ) : Option (Fin g.length) → ℕ
  | some i => g.get i
  | none => t

def single : Option (Fin n) → ℕ
  | some _ => 1
  | none => 0

lemma join_gaps (g : List ℕ) (t : ℕ) :
    pairs (gaps g t) single (order g.length) = marks g ++ z t := by
  have eq : (List.finRange g.length).map g.get = g := by
    rw [← List.ofFn_eq_map,List.ofFn_get]
  conv => rhs; lhs; arg 1; rw [← eq]
  simp only [pairs,order,List.flatMap_append,List.flatMap_map,List.flatMap_cons,
    List.flatMap_nil,marks,gaps,single,show run 1 0 = [] from rfl,List.append_nil]
  rfl

/-- Maximum length of the other letter needed at a fixed mark count. -/
def bound (n : ℕ) := (n+1)*(cutoff (n+1)-1)

/-- At a fixed number of ones any obstruction has a bounded representative.
The same representative works for the price test and the ordinary question. -/
theorem bounded (w : Word) :
    ∃ v : Word, v.count 1 = w.count 1 ∧ v.count 0 % 2 = w.count 0 % 2 ∧
      v.count 0 ≤ bound (w.count 1) ∧
      (Blocks Feasible v → Blocks Feasible w) ∧
      (Blocks IsShuffleSquare v → Blocks IsShuffleSquare w) := by
  obtain ⟨g,t,hw,hg⟩ := to_marks w
  rw [← join_gaps] at hw
  obtain ⟨r,hr,hp,ha⟩ := compress (gaps g t)
  let v := pairs r single (order g.length)
  have he : v.count 1 = w.count 1 := by
    unfold v
    rw [hw,pairs_second,pairs_second]
  have hz : v.count 0 % 2 = w.count 0 % 2 := by
    unfold v
    rw [hw,pairs_first,pairs_first]
    exact load_parity (fun i => (hp i).2.1) _
  have hb : v.count 0 ≤ bound (w.count 1) := by
    unfold v
    rw [pairs_first,← hg]
    have hh := load_bound hr (order g.length)
    simpa [order,bound] using hh
  have hs (k : ℕ) (hk : 0 < k) (h : Blocks (Accepts k) v) :
      Blocks (Accepts k) w := by
    rw [hw]
    exact first_transfer ha (order_unique _) order_all hk h
  refine ⟨v,he,hz,hb,?_,?_⟩
  · simpa only [relaxed] using hs 2 (by decide)
  · simpa only [ordinary] using hs 1 (by decide)

end HalfZero.Runs

namespace HalfZero.Runs
open Finset Flex

variable {ι : Type} [Fintype ι] {a b : ι → ℕ} {s : List ι}

lemma blow (ha : Respects a b) (hb : Respects b a) (hp : ∀ i, b i%2 = a i%2) :
    ∃ d : ℕ, d%2 = 1 ∧ Builds a (fun i => d * b i) := by
  classical
  let d := 2 * (∑ i, a i) + 1
  have hd : d%2 = 1 := by unfold d; omega
  have big (S : Finset ι) : ∑ i ∈ S, a i < d := by
    have hu : ∑ i ∈ S, a i ≤ ∑ i, a i := sum_le_sum_of_subset_of_nonneg (subset_univ S)
      (fun _ _ _ => Nat.zero_le _)
    unfold d
    omega
  let p := fun i => (d*b i - a i)/2
  have e (i : ι) : d*b i = a i + 2*p i := by
    have hi : a i ≤ d*b i := by
      by_cases h : b i = 0
      · have hz := hb {i} ∅ (by simp [h])
        simp at hz
        simp [hz]
      · have hu := big {i}
        rw [sum_singleton] at hu
        exact hu.le.trans (by simpa using Nat.mul_le_mul_left d (show 1 ≤ b i by omega))
    have hj : (d*b i)%2 = a i%2 := by rw [Nat.mul_mod,hd,one_mul,Nat.mod_mod,hp]
    unfold p
    omega
  have sc (S : Finset ι) :
      d * (∑ i ∈ S, b i) = (∑ i ∈ S, a i) + 2 * (∑ i ∈ S, p i) := by
    rw [mul_sum]
    simp only [e,sum_add_distrib,← mul_sum]
  have hr : Respects a p := by
    intro S T h
    have hs := sc S
    have ht := sc T
    rcases (ha S T h).eq_or_lt with he|hl
    · have hba := hb T S he.ge
      rw [he] at hs
      omega
    · have hv := Nat.mul_le_mul_left d hl
      rw [Nat.mul_succ] at hv
      have hh := big T
      omega
  exact ⟨d,hd,.step (.self a) hr e⟩

omit [Fintype ι] in
lemma stretch_pairs (d : ℕ) (a b : ι → ℕ) (s : List ι) :
    stretch d (pairs a b s) = pairs (fun i => d*a i) b s := by
  have hz (n : ℕ) : stretch d (run 1 n) = run 1 n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [run_add,stretch_append,ih]
      rfl
  induction s with
  | nil => rfl
  | cons i s ih =>
    change stretch d (z (a i) ++ run 1 (b i) ++ pairs a b s) =
      z (d*a i) ++ run 1 (b i) ++ pairs _ b s
    rw [stretch_append,stretch_append,stretch_gap,hz,ih]

/-- At fixed one-run lengths, the order with ties of all zero-run
subset sums and the individual parities determine the entire test
with arbitrary cuts, including cuts inside the runs. -/
theorem subset_order (ha : Respects a b) (hb : Respects b a)
    (hp : ∀ i, b i%2 = a i%2) (m : ι → ℕ) (hs : s.Nodup) (hu : ∀ i, i ∈ s) :
    Blocks Feasible (pairs a m s) ↔ Blocks Feasible (pairs b m s) := by
  classical
  have go {u v : ι → ℕ} (ht : Respects u v) (hw : Respects v u)
      (he : ∀ i, v i % 2 = u i % 2) (h : Blocks Feasible (pairs u m s)) :
      Blocks Feasible (pairs v m s) := by
    obtain ⟨d,hd,hr⟩ := blow ht hw he
    rw [← odd_stretch _ d hd,stretch_pairs,← relaxed]
    rw [← relaxed] at h
    exact first_transfer hr hs hu (by decide) h
  exact ⟨go ha hb hp,go hb ha (fun i => (hp i).symm)⟩

end HalfZero.Runs

namespace HalfZero.Runs
open OMA.S_shuffle_square_two_cuts OMA.R_shuffle_square_two_cuts_R2

/-- Each fixed mark count requires only finitely many zero counts.
This statement leaves the number of marks unbounded. -/
theorem h1_bounded : H1 ↔
    ∀ w : Word, (∀ d, Even (w.count d)) → 18 ≤ w.count 1 →
      w.count 0 ≤ bound (w.count 1) → Blocks Feasible w := by
  constructor
  · intro h w he _ _
    exact h w he
  intro h w he
  by_cases hn : w.count 1 ≤ 16
  · exact h1_sixteen w (he 1) hn
  obtain ⟨v,hv,hz,hb,ht,_⟩ := bounded w
  have he' : ∀ d, Even (v.count d) := by
    intro d
    fin_cases d
    · change Even (v.count 0)
      rw [Nat.even_iff,hz]
      exact Nat.even_iff.mp (he 0)
    · change Even (v.count 1)
      rw [hv]
      exact he 1
  obtain ⟨m,hm⟩ := he 1
  exact ht (h v he' (by omega) (by rwa [hv]))

end HalfZero.Runs
