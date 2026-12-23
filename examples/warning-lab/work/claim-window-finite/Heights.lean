import Mathlib.Tactic
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Data.Nat.Choose.Bounds

noncomputable section
namespace Window.FiniteHits
open Polynomial Finset

structure Box (P : ℤ[X]) (d H : ℕ) : Prop where
  deg : P.natDegree ≤ d
  bound (i : ℕ) : (P.coeff i).natAbs ≤ H

theorem Box.add {P Q : ℤ[X]} {d H G : ℕ} (p : Box P d H) (q : Box Q d G) :
    Box (P+Q) d (H+G) := by
  refine ⟨(natDegree_add_le _ _).trans (max_le p.deg q.deg),?_⟩
  intro i
  rw [coeff_add]
  exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add (p.bound i) (q.bound i))

theorem Box.sub {P Q : ℤ[X]} {d H G : ℕ} (p : Box P d H) (q : Box Q d G) :
    Box (P-Q) d (H+G) := by
  refine ⟨(natDegree_sub_le _ _).trans (max_le p.deg q.deg),?_⟩
  intro i
  rw [coeff_sub]
  exact (Int.natAbs_sub_le _ _).trans (Nat.add_le_add (p.bound i) (q.bound i))

theorem Box.widen {P : ℤ[X]} {d H e G : ℕ} (p : Box P d H) (l : d≤e) (h : H≤G) :
    Box P e G := ⟨p.deg.trans l,fun i => (p.bound i).trans h⟩

theorem Box.scale {P : ℤ[X]} {d H : ℕ} (p : Box P d H) (a : ℤ) :
    Box (C a * P) d (a.natAbs*H) := by
  refine ⟨(natDegree_C_mul_le _ _).trans p.deg,?_⟩
  intro i
  rw [coeff_C_mul,Int.natAbs_mul]
  exact Nat.mul_le_mul_left _ (p.bound i)

theorem Box.shift {P : ℤ[X]} {d H : ℕ} (p : Box P d H) (a : ℕ) :
    Box (P*X^a) (d+a) H := by
  refine ⟨natDegree_mul_le.trans (by rw [natDegree_X_pow];exact Nat.add_le_add_right p.deg _),?_⟩
  intro i
  rw [coeff_mul_X_pow']
  split
  · exact p.bound _
  · exact Nat.zero_le _

theorem Box.hasse {P : ℤ[X]} {d H : ℕ} (p : Box P d H) (j : ℕ) :
    Box (hasseDeriv j P) d (2^d * H) := by
  have deg := p.deg
  refine ⟨(natDegree_hasseDeriv_le P j).trans (by omega),?_⟩
  intro i
  rw [hasseDeriv_coeff,Int.natAbs_mul,Int.natAbs_natCast]
  by_cases small : i+j ≤ d
  · exact Nat.mul_le_mul ((Nat.choose_le_two_pow _ _).trans
      (Nat.pow_le_pow_right (by decide) small)) (p.bound _)
  · rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < i+j)]
    simp

theorem Box.pair {P Q : ℤ[X]} {d H : ℕ} (p : Box P d H) (q : Box Q d H) (j : ℕ) :
    Box (hasseDeriv j P+X*hasseDeriv j Q) (d+1) (2^(d+1)*H) := by
  have left := (p.hasse j).widen (Nat.le_succ _) le_rfl
  have right := (q.hasse j).shift 1
  rw [pow_one,mul_comm] at right
  rw [pow_succ',mul_assoc,two_mul]
  exact left.add right

theorem Box.at_integer {P : ℤ[X]} {d H : ℕ} (p : Box P d H) (x : ℕ) (pos : 0<x) :
    (P.eval (x:ℤ)).natAbs ≤ 2^d * (H*x^d) := by
  have all (s : Finset ℕ) (le : ∀ i ∈ s, i≤d) :
      (∑ i ∈ s, P.coeff i*(x:ℤ)^i).natAbs ≤ s.card*(H*x^d) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [sum_insert hi,card_insert_of_notMem hi,Nat.succ_mul,Nat.add_comm _ (H*x^d)]
      apply (Int.natAbs_add_le _ _).trans
      apply Nat.add_le_add _ (ih fun _ h => le _ (mem_insert_of_mem h))
      rw [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast]
      exact Nat.mul_le_mul (p.bound i) (Nat.pow_le_pow_right pos (le i (mem_insert_self _ _)))
  rw [eval_eq_sum_range' (show P.natDegree < d+1 from Nat.lt_succ_of_le p.deg)]
  apply (all (range (d+1)) (fun i hi => Nat.le_of_lt_succ (mem_range.mp hi))).trans
  rw [card_range]
  exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self

theorem input_height (F : ℤ[X]) : ∃ h : ℕ, Box F F.natDegree (2^h) := by
  let c := ∑ i ∈ range (F.natDegree+1), (F.coeff i).natAbs
  refine ⟨c,le_rfl,?_⟩
  intro i
  by_cases small : i ≤ F.natDegree
  · exact le_trans (show (F.coeff i).natAbs ≤ c from
      single_le_sum (f:=fun i => (F.coeff i).natAbs) (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le small))) Nat.lt_two_pow_self.le
  · simp [coeff_eq_zero_of_natDegree_lt (not_le.mp small)]

end Window.FiniteHits
