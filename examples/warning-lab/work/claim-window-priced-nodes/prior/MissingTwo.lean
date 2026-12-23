import DeepList
noncomputable section
namespace Window.OddSurvey
open Finset Polynomial Window.K Window.Warning Window.Block Window.High

variable {s : Finset ℕ} {F : R[X]} {e v : ℕ}

def rootsAt (s : Finset ℕ) := ∏ i ∈ s, (X-C (i:R))

theorem divide_nodes (s : Finset ℕ) (F : R[X])
    (z : ∀ i∈s, F.eval (i:R)=0) : rootsAt s∣F := by
  induction s using Finset.induction_on generalizing F with
  | empty => simp [rootsAt]
  | @insert a s ha ih =>
    have dv : X-C (a:R)∣F := dvd_iff_isRoot.mpr ((Polynomial.IsRoot.def).mpr
      (z a (mem_insert_self _ _)))
    obtain ⟨G,rfl⟩ := dv
    have rem : rootsAt s∣G := by
      apply ih
      intro b hb
      have val := z b (mem_insert_of_mem hb)
      have ne : (b:R)≠a := by exact_mod_cast (show b≠a by rintro rfl;contradiction)
      rw [eval_mul,eval_sub,eval_X,eval_C] at val
      exact (mul_eq_zero.mp val).resolve_left (sub_ne_zero.mpr ne)
    rw [rootsAt,prod_insert ha]
    exact mul_dvd_mul_left _ rem

def adjust (s : Finset ℕ) (w : ℕ → R) := ∑ i ∈ s, C (w i)*withoutNode s i

theorem error_split (s : Finset ℕ) (F : R[X]) (price : ∀ i∈s, differences s i ∣ (2:R)^v)
    (hits : ∀ i∈s, (2:R)^(e+v)∣F.eval (i:R))
    (degree : F.natDegree=s.card+2) :
    ∃ (Q : R[X]) (w : ℕ → R), Q.natDegree≤2 ∧
      F-C (2^e)*adjust s w=rootsAt s*Q := by
  have small (i : ℕ) (hi : i∈s) : (2:R)^e*differences s i ∣ F.eval (i:R) := by
    have g := hits i hi
    rw [pow_add] at g
    exact dvd_trans (mul_dvd_mul_left _ (price i hi)) g
  choose! w W using small
  have dv : rootsAt s ∣ F-C (2^e)*adjust s w := by
    apply divide_nodes
    intro i hi
    rw [eval_sub,eval_mul,eval_C,adjust,eval_finsetSum,sum_eq_single_of_mem i hi,
      eval_mul,eval_C,eval_eq,W i hi]
    · ring
    · intro j _ ne
      rw [eval_mul,eval_ne hi ne,mul_zero]
  obtain ⟨Q,E⟩ := dv
  refine ⟨Q,w,?_,E⟩
  by_cases empty : Q=0
  · simp [empty]
  have low : (adjust s w).natDegree≤s.card := by
    apply natDegree_sum_le_of_forall_le
    intro i hi
    unfold withoutNode
    refine (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
    simp only [natDegree_X_sub_C,Finset.sum_const,smul_eq_mul,mul_one,card_erase_of_mem hi]
    omega
  have h := (natDegree_sub_le F (C (2^e)*adjust s w)).trans
    (max_le (le_of_eq degree) (((natDegree_C_mul_le _ _).trans low).trans (by omega)))
  rw [E,rootsAt,natDegree_mul (monic_prod_X_sub_C _ _).ne_zero empty,
    natDegree_finsetProd_X_sub_C_eq_card] at h
  omega

theorem residual_mode {Q : R[X]} {w : ℕ → R} (split : F-C (2^e)*adjust s w=rootsAt s*Q)
    (n : ℕ) : (2:R)^e ∣ F.eval (n:R) - (rootsAt s).eval (n:R)*Q.eval (n:R) := by
  refine ⟨(adjust s w).eval (n:R),?_⟩
  rw [←eval_mul,←split,eval_sub,eval_mul,eval_C]
  ring

end Window.OddSurvey
