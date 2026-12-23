import MissingTwo
noncomputable section
namespace Window.OddSurvey
open Finset Polynomial Window.K Window.Warning Window.Block Window.High

variable {s : Finset ℕ} {F Q : R[X]} {w : ℕ → R} {e v q n : ℕ}

theorem away_roots (outside : n∉s) : (rootsAt s).eval (n:R) ≠ 0 := by
  rw [rootsAt,eval_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  rw [eval_sub,eval_X,eval_C,sub_ne_zero]
  exact_mod_cast (show n≠i by rintro rfl;contradiction)

theorem term_close (miss : ∀ i∈s, ¬ n≡i [MOD 2^(q+1)]) (w : ℕ → R) (e : ℕ) :
    (rootsAt s).eval (n:R)*2^(e+1) ∣ (2:R)^(q+1+e)*(adjust s w).eval (n:R) := by
  rw [adjust,eval_finsetSum,mul_sum]
  apply Finset.dvd_sum
  intro i hi
  obtain ⟨c,Cc⟩ := mismatch (miss i hi)
  refine ⟨c*w i,?_⟩
  rw [eval_mul,eval_C,rootsAt,←mul_prod_erase s _ hi,eval_mul,eval_sub,eval_X,eval_C,
    show q+1+e=q+(e+1) by omega,pow_add,Cc,withoutNode]
  ring

theorem if_far (nonempty : s.Nonempty) (price : ∀ i∈s, differences s i∣(2:R)^v)
    (split : F-C (2^(q+1+e))*adjust s w=rootsAt s*Q)
    (hit : (2:R)^(q+1+e+v)∣F.eval (n:R))
    (miss : ∀ i∈s, ¬ n≡i [MOD 2^(q+1)]) :
    (2:R)^(e+1) ∣ Q.eval (n:R) := by
  have outside : n∉s := fun a => miss n a (Nat.ModEq.refl _)
  have short := extra_cost nonempty price miss n (mem_insert_self _ _)
  rw [differences,erase_insert outside] at short
  have cheap : (rootsAt s).eval (n:R)∣2^(q+v) := by
    simpa [rootsAt,eval_prod] using short
  have actual : (rootsAt s).eval (n:R)*2^(e+1)∣F.eval (n:R) := by
    rw [show q+1+e+v=q+v+(e+1) by omega,pow_add (2:R) (q+v)] at hit
    exact dvd_trans (mul_dvd_mul_right cheap _) hit
  have t := dvd_sub actual (term_close miss w e)
  have E := congrArg (fun p : R[X] => p.eval (n:R)) split
  simp only [eval_sub,eval_mul,eval_C] at E
  rw [E] at t
  exact (mul_dvd_mul_iff_left (away_roots outside)).mp t

end Window.OddSurvey
