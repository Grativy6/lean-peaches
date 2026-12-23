import Reduction
import Wronskian
noncomputable section
namespace Window.FiniteHits
open Polynomial Finset

abbrev Row (d L : ℕ) := Fin (d+1) → Fin (2^L)
abbrev Pair (d L : ℕ) := Row d L × Row d L

def build {d L : ℕ} (u : Row d L) : ℤ[X] :=
  ∑ i, C ((u i).val : ℤ) * X^i.val

theorem build_coeff {d L : ℕ} (u : Row d L) (i : Fin (d+1)) :
    (build u).coeff i.val = ((u i).val : ℤ) := by
  rw [build,finsetSum_coeff,Finset.sum_eq_single i]
  · simp
  · intro j _ ne
    exact (coeff_C_mul_X_pow _ _ _).trans (ite_eq_right (fun e => ne (Fin.ext e.symm)))
  · simp

theorem build_inj {d L : ℕ} : Function.Injective (@build d L) := by
  intro u v h
  funext i
  have e := congrArg (fun P : ℤ[X] => P.coeff i.val) h
  simp only [build_coeff] at e
  exact Fin.ext (Int.ofNat_inj.mp e)

theorem build_box {d L : ℕ} (u : Row d L) : Box (build u) d (2^L) := by
  have deg : (build u).natDegree ≤ d := by
    apply natDegree_sum_le_of_forall_le
    intro i _
    apply (natDegree_C_mul_le _ _).trans
    rw [natDegree_X_pow]
    exact Nat.le_of_lt_succ i.isLt
  refine ⟨deg,?_⟩
  intro j
  by_cases low : j<d+1
  · rw [build_coeff u ⟨j,low⟩,Int.natAbs_natCast]
    exact (u _).isLt.le
  · simp [coeff_eq_zero_of_natDegree_lt (by omega : (build u).natDegree < j)]

theorem capacity {k s m d L : ℕ} (test : (s+2)*k*m < 2*(L*(d+1)))
    (f : Pair d L → Fin m → Fin k → Fin (2^(s+2))) :
    ∃ x y, x ≠ y ∧ f x = f y := by
  apply Fintype.exists_ne_map_eq_of_card_lt
  simp only [Pair,Row,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,←pow_mul,←pow_add]
  apply Nat.pow_lt_pow_right (by decide : 1<2)
  rwa [two_mul] at test

-- Send two bounded coefficient lists to all m remainders at once.
-- The difference of two distinct inputs with the same image is the auxiliary pair.
theorem collision {F : ℤ[X]} {h k m d L s : ℕ} (mon : F.Monic)
    (deg : F.natDegree=k) (pos : 0<k) (cost : Box F F.natDegree (2^h))
    (eq : s=d+1+L+(h+1)*(d+1)) (test : (s+2)*k*m < 2*(L*(d+1))) :
    ∃ A B : ℤ[X], Box A d (2^(L+1)) ∧ Box B d (2^(L+1)) ∧
      (A≠0 ∨ B≠0) ∧ Diagonal F m A B := by
  have step (v : Pair d L) (i : Fin m) :
      ∃ R, Reduced F (hasseDeriv i.val (build v.1) + X*hasseDeriv i.val (build v.2)) R (2^s) := by
    rw [eq,pow_add,pow_add,pow_mul]
    exact reduce_all mon cost (by omega) _ _ _ ((build_box v.1).pair (build_box v.2) i.val)
  choose R hr using step
  obtain ⟨u,v,ne,same⟩ := capacity test (fun w i => code k s (R w i))
  refine ⟨build u.1-build v.1,build u.2-build v.2,?_,?_,?_,?_⟩
  · rw [pow_succ,mul_two]
    exact (build_box u.1).sub (build_box v.1)
  · rw [pow_succ,mul_two]
    exact (build_box u.2).sub (build_box v.2)
  · by_contra! e
    exact ne (Prod.ext (build_inj (sub_eq_zero.mp e.1)) (build_inj (sub_eq_zero.mp e.2)))
  · intro j hj
    let i : Fin m := ⟨j,hj⟩
    have e : R u i = R v i := code_eq pos
      (by rw [←deg];exact (hr u i).1) (by rw [←deg];exact (hr v i).1) (congrFun same i)
    have dv := dvd_sub (hr u i).2 (hr v i).2
    rw [e,sub_sub_sub_cancel_right] at dv
    rw [map_sub,map_sub,mul_sub,sub_add_sub_comm]
    exact dv

end Window.FiniteHits
