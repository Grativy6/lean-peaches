import CompactCount
import Mathlib.LinearAlgebra.Lagrange
noncomputable section
namespace Window.OddSurvey
open Finset Polynomial Window.K Window.Warning Window.Block Window.High

def reports : ℕ → R[X]
  | 0 => 1
  | k+1 => C ((k:R)+1)*reports k + descPochhammer R (k+1)

theorem reports_monic (k : ℕ) : (reports k).Monic ∧ (reports k).natDegree=k := by
  induction k with
  | zero => simp [reports]
  | succ k ih =>
    have lt : (C ((k:R)+1)*reports k).natDegree < (descPochhammer R (k+1)).natDegree :=
      (natDegree_C_mul_le _ _).trans_lt (by rw [ih.2,descPochhammer_natDegree];omega)
    rw [reports]
    exact ⟨(monic_descPochhammer _ _).add_of_right (degree_lt_degree lt),
      (natDegree_add_eq_right_of_natDegree_lt lt).trans (descPochhammer_natDegree _ _)⟩

theorem reports_at (k n : ℕ) :
    (reports k).eval (n:R)=((k.factorial*ways n k:ℕ):R) := by
  induction k with
  | zero => simp [reports,zero_limit]
  | succ k ih =>
    rw [reports,eval_add,eval_mul,eval_C,ih,descPochhammer_eval_eq_descFactorial,
      Nat.descFactorial_eq_factorial_mul_choose,increment,choose_eq,Nat.factorial_succ]
    push_cast
    ring

def differences (s : Finset ℕ) (i : ℕ) := ∏ a ∈ s.erase i, ((i:R)-a)
def withoutNode (s : Finset ℕ) (i : ℕ) : R[X] := ∏ a ∈ s.erase i, (X - C (a:R))

theorem eval_eq (s : Finset ℕ) (i : ℕ) : (withoutNode s i).eval (i:R)=differences s i := by
  simp [withoutNode,eval_prod,differences]

theorem eval_ne {s : Finset ℕ} {i j : ℕ} (hi : i∈s) (diff : j≠i) :
    (withoutNode s j).eval (i:R)=0 := by
  rw [withoutNode,eval_prod]
  exact prod_eq_zero (mem_erase.mpr ⟨diff.symm,hi⟩) (by simp)

theorem too_many {F : R[X]} (mono : F.Monic) (s : Finset ℕ)
    (size : s.card=F.natDegree+1)
    (h : ∀ i ∈ s, 2*differences s i∣F.eval (i:R)) : False := by
  choose! w W using h
  let G := ∑ i ∈ s, C (w i)*withoutNode s i
  have g : G.natDegree≤F.natDegree := by
    apply natDegree_sum_le_of_forall_le
    intro i hi
    unfold withoutNode
    refine (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
    simp only [natDegree_X_sub_C,Finset.sum_const,smul_eq_mul,mul_one,card_erase_of_mem hi,size,Nat.add_sub_cancel,le_refl]
  have same : F=C 2*G := by
    have inj : Set.InjOn (fun i : ℕ => (i:R)) s := Nat.cast_injective.injOn
    apply Polynomial.eq_of_degrees_lt_of_eval_index_eq s inj
    · exact degree_le_natDegree.trans_lt (by rw [size];exact_mod_cast Nat.lt_succ_self _)
    · exact degree_le_natDegree.trans_lt (by rw [size];exact_mod_cast
        ((natDegree_C_mul_le (2:R) G).trans g).trans_lt (Nat.lt_succ_self _))
    intro i hi
    unfold G
    rw [eval_mul,eval_C,eval_finsetSum,sum_eq_single_of_mem i hi,eval_mul,eval_C,
        eval_eq,W i hi]
    · ring
    · intro j _ ne
      rw [eval_mul,eval_ne hi ne,mul_zero]
  have f := mono.coeff_natDegree
  have e := congrArg (fun p : R[X] => p.coeff F.natDegree) same
  rw [f,coeff_C_mul] at e
  have o : Block.One (1:R) := by simp [Block.One]
  exact o.nodiv ⟨_,e⟩

end Window.OddSurvey
