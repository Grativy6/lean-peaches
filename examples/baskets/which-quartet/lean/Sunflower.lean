import Petals

namespace Sunflower
open Layouts ThreeMarks PrivateLabels Petals
set_option maxHeartbeats 24000000
set_option maxRecDepth 8192



def Flower (xs : List Nat) (d : Nat) :=
  ∃ core, weight core=d ∧ (∀ x, x∈xs → subset core x=true) ∧
    ∀ x y, x∈xs → y∈xs → x≠y → x &&& y=core

theorem bit_eq_law (m i : Nat) : subset (2^i) m = m.testBit i := by
  have h : subset (2^i) m=true ↔ m.testBit i=true := by
    constructor
    · intro e
      exact bit_law _ _ _ e (by simp)
    intro t
    unfold subset
    apply beq_iff_eq.mpr
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and,Nat.testBit_two_pow]
    by_cases u : i=j
    · subst j;simp [t]
    simp [u]
  exact Bool.eq_iff_iff.mpr h

theorem cardinal_law (x y : Nat) :
    weight (x ||| y) + weight (x &&& y) = weight x + weight y := by
  have f (i : Nat) :
      (subset (2^i) (x ||| y)).toNat + (subset (2^i) (x &&& y)).toNat =
        (subset (2^i) x).toNat + (subset (2^i) y).toNat := by
    rw [bit_eq_law,bit_eq_law,bit_eq_law,bit_eq_law,Nat.testBit_and,Nat.testBit_or]
    cases x.testBit i <;> cases y.testBit i <;> rfl
  have add {a b c d e g h j : Nat} (p : a+b=c+d) (q : e+g=h+j) :
      (a+e)+(b+g)=(c+h)+(d+j) := by omega
  exact add (add (add (add (add (add (add (add (add (add (f 0) (f 1)) (f 2)) (f 3)) (f 4)) (f 5)) (f 6)) (f 7)) (f 8)) (f 9)) (f 10)

theorem shrink_law (x y : Nat) (h : subset x y=true) :
    x ≤ y := by
  have e := beq_iff_eq.mp h
  exact e ▸ (Nat.and_le_right (n:=x) (m:=y))

theorem equal_law (x y : Nat) (small : y<2048) (inside : subset x y=true) (big : weight y≤weight x) :
    x=y := by
  by_cases e : x=y
  · exact e
  have z := grow_law _ _ (Nat.lt_of_le_of_lt (shrink_law x y inside) small) small inside e
  omega

theorem same_law (x y core d : Nat) (lo : x<2048) (hi : y<2048) (diff : x≠y)
    (cx : subset core x=true) (cy : subset core y=true)
    (wx : weight x=d+1) (wy : weight y=d+1) (wc : weight core=d) : x &&& y=core := by
  have mx := meet_law x y
  have my : subset (x &&& y) y=true := by rw [Nat.and_comm];exact meet_law _ _
  have s : x &&& y < 2048 := Nat.lt_of_le_of_lt Nat.and_le_left lo
  have c : subset core (x &&& y)=true := by
    unfold subset at *
    rw [←Nat.and_assoc,beq_iff_eq.mp cx]
    exact cy
  apply Eq.symm
  apply equal_law _ _ s c
  by_cases g : weight (x &&& y) ≤ d
  · omega
  have e := equal_law _ _ lo mx (by omega)
  have f := equal_law _ _ hi my (by omega)
  exact (diff (e.symm.trans f)).elim

theorem flower_law (xs : List Nat) (q : Nat) (b : Bounded xs) (m : Matters (pool xs) xs)
    (two : 2≤xs.length) (sizes : ∀ x,x∈xs → weight x=q+1)
    (cost : weight (pool xs)=xs.length+q) : Flower xs q := by
  cases xs with
  | nil => simp at two
  | cons x xs =>
    let core := x &&& pool xs
    have top := PrivateLabels.bounded_law _ b
    have under : subset core (pool (x::xs))=true :=
      trans_law (meet_law _ _) (left_law x _)
    have stay (ys : List Nat) (i : ys∈drops (x::xs)) : subset core (pool ys)=true := by
      rw [drops] at i
      rcases List.mem_cons.mp i with rfl|u
      · unfold core;rw [Nat.and_comm];exact meet_law _ _
      obtain ⟨t,_,rfl⟩ := List.mem_map.mp u
      exact trans_law (meet_law _ _) (left_law _ _)
    have all := shared_law _ b m (q+1) sizes (by omega) core under stay
    have sx := sizes x (by simp)
    have tail : Bounded xs := fun a h => b a (List.mem_cons_of_mem _ h)
    have ut := PrivateLabels.bounded_law xs tail
    have proper : pool xs ≠ pool (x::xs) := by
      intro eq
      apply m xs (by simp [drops])
      unfold view;rw [eq]
    have step := grow_law _ _ ut top (right_law _ _) proper
    have wid (a : Nat) (i : a∈xs) : q+1≤weight (a &&& pool (x::xs)) := by
      have j := List.mem_cons_of_mem x i
      rw [row_view_law _ _ j,sizes a j];exact Nat.le_refl _
    have ne : xs≠[] := by intro e;subst xs;simp at two
    have lower := price_law _ _ _ top (tail_law _ _ _ m) ne wid
    have eq : view (pool (x::xs)) xs=pool xs := beq_iff_eq.mp (right_law x _)
    rw [eq] at lower
    have card : weight (pool (x::xs)) + weight core=weight x + weight (pool xs) := cardinal_law _ _
    have wc : weight core=q := by rw [List.length_cons] at cost;omega
    refine ⟨core,wc,all,?_⟩
    intro a c ia ic neq
    exact same_law _ _ _ _ (b _ ia) (b _ ic) neq (all _ ia) (all _ ic) (sizes _ ia) (sizes _ ic) wc

theorem common_law (xs : List Nat) (q : Nat) (b : Bounded xs)
    (sizes : ∀ x,x∈xs → weight x=q+1)
    (core : Nat) (wc : weight core=q) (inside : ∀ x,x∈xs → subset core x=true) :
    weight (pool xs) ≤ xs.length+q := by
  induction xs with
  | nil =>
    have z : weight (pool [])=0 := by decide
    omega
  | cons x xs ih =>
    have sx := sizes x (by simp)
    cases xs with
    | nil => simp only [pool,Nat.or_zero,List.length_cons,List.length_nil];omega
    | cons y ys =>
      have tail {a : Nat} (h : a∈y::ys) := List.mem_cons_of_mem x h
      have upper := ih (fun a h => b a (tail h)) (fun a h => sizes a (tail h)) (fun a h => inside a (tail h))
      have cx := inside x (by simp)
      have cy := trans_law (inside y (by simp)) (row_law y (y::ys) (by simp))
      have s : subset core (x &&& pool (y::ys))=true := by
        unfold subset at *
        rw [←Nat.and_assoc,beq_iff_eq.mp cx]
        exact cy
      have small := Nat.lt_of_le_of_lt (Nat.and_le_left (m:=pool (y::ys))) (b x (by simp))
      have lower : q≤weight (x &&& pool (y::ys)) := by
        by_cases e : core=x &&& pool (y::ys)
        · rw [←e,wc]
          exact Nat.le_refl _
        have f := grow_law _ _ (Nat.lt_of_le_of_lt (shrink_law _ _ s) small) small s e
        omega
      have g := cardinal_law x (pool (y::ys))
      rw [pool,List.length_cons]
      omega
end Sunflower
