import Copies
import Arrival
noncomputable section
namespace Window.Derivative
open Window.Settling Window.Roots Polynomial

theorem visible_order {a : D} {q : ℕ} (h : view (q+1) a ≠ 0) :
    a≠0 ∧ a.valuation≤q ∧ ‖a‖=radius a.valuation := by
  have p : a≠0 := fun e => h (by rw [e,map_zero])
  have eq : ‖a‖=radius a.valuation := PadicInt.norm_eq_zpow_neg_valuation p
  have big : radius (q+1) < ‖a‖ := lt_of_not_ge fun l => h ((zero_view _ _).mpr l)
  rw [eq,smaller] at big
  exact ⟨p,Nat.le_of_lt_succ big,eq⟩

theorem lower_norm {x : D} {q : ℕ} (v : view (q+1) x≠0) : radius q≤‖x‖ := by
  obtain ⟨_,low,eq⟩ := visible_order v
  rw [eq]
  exact le_of_not_gt fun h => low.not_gt (smaller.mp h)

-- With slope order at most q, the first guaranteed lift uses 2q+1
-- value places. The resulting branch address is q+1 places long.
theorem lift_one {n q : ℕ} {P : ℤ[X]}
    (high : (2:ℤ)^(q+(q+1)) ∣ P.eval (n:ℤ))
    (low : ¬(2:ℤ)^(q+1) ∣ P.derivative.eval (n:ℤ)) :
    ∃ z : D, aeval z P=0 ∧ view (q+1) z=view (q+1) (n:D) := by
  have ev (F : ℤ[X]) : aeval (n:D) F=((F.eval (n:ℤ):ℤ):D) := by
    rw [aeval_def,←eval_map];simp
  have p : ‖aeval (n:D) P‖ ≤ radius (q+1)*radius q := by
    rw [ev,mul_comm,←mul]
    exact (norm_dvd _ _).mpr high
  have d : radius q≤‖aeval (n:D) P.derivative‖ := by
    rw [ev]
    apply lower_norm
    exact fun h => low ((view_dvd _ _).mp h)
  have close := p.trans (mul_le_mul_of_nonneg_left d (pos _).le)
  have yes : ‖aeval (n:D) P‖ < ‖aeval (n:D) P.derivative‖^2 := by
    rw [sq]
    have strict := (smaller.mpr (Nat.lt_succ_self q)).trans_le d
    exact close.trans_lt (mul_lt_mul_of_pos_right strict ((pos q).trans_le d))
  obtain ⟨z,root,dst,_,_⟩ := hensels_lemma yes
  refine ⟨z,root,(same_view _ _ _).mpr ?_⟩
  rw [distance_eq root dst] at close
  exact le_of_mul_le_mul_right close ((pos q).trans_le d)

end Window.Derivative
