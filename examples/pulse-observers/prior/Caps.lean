import Price

/- Decimal brackets here are inequalities about the exact real limits.
   A unit is ExamplePrice.unitPrice picojoules. -/
noncomputable section
namespace Caps
open Reset Edges Price Travel Drain Bucket Leaky ExamplePrice

theorem power : bank speed 68 16 = 68 * bank speed 1 16 := by
  unfold bank
  ring

theorem all_cost : weight true = bank speed 1 16 := by
  have h : charged true (fun _ => 1) = (fun _ => 1) := by
    funext i
    simp [charged,due]
  rw [weight,h,flat]

theorem bracket {always : Bool} {E l u : ℝ} (small : l < 68)
    (lo : l * weight always < 68 * bank speed 1 16 - E)
    (hi : 68 * bank speed 1 16 - E < u * weight always) :
    l < limit always 0 E ∧ limit always 0 E < u := by
  rw [limit,sub_zero,power]
  exact ⟨lt_min small ((lt_div_iff₀ (weight_pos always)).mpr lo),
    (min_le_right _ _).trans_lt ((div_lt_iff₀ (weight_pos always)).mpr hi)⟩

theorem original :
    (3.13098601 < limit false 0 0.63 ∧ limit false 0 0.63 < 3.13098602) ∧
    (1.76239452 < limit true 0 0.63 ∧ limit true 0 0.63 < 1.76239453) := by
  obtain ⟨k,l,p,q⟩ := factors
  constructor <;> apply bracket <;> norm_num
  all_goals try rw [all_cost]
  all_goals linarith

theorem preserved :
    (6.74103902 < limit false 0 fixedBill ∧ limit false 0 fixedBill < 6.74103904) ∧
    (3.79445013 < limit true 0 fixedBill ∧ limit true 0 fixedBill < 3.79445014) := by
  obtain ⟨k,l,p,q⟩ := factors
  obtain ⟨m,n,_⟩ := prices
  constructor <;> apply bracket <;> norm_num
  all_goals try rw [all_cost]
  all_goals linarith

theorem optimized :
    (6.74143393 < limit false 0 bestBill ∧ limit false 0 bestBill < 6.74143395) ∧
    (3.79467241 < limit true 0 bestBill ∧ limit true 0 bestBill < 3.79467243) := by
  obtain ⟨k,l,p,q⟩ := factors
  obtain ⟨_,_,m,n⟩ := prices
  constructor <;> apply bracket <;> norm_num
  all_goals try rw [all_cost]
  all_goals linarith

/-- For the fixed 0.63 pJ read, charging every pulse can fail even when
    the exact same actuator works on the actual ten movements. -/
theorem one_each :
    (fixed false 0 1 1 0.63 ∧ guaranteed 0.63 oldMark) ∧
    ¬ fixed true 0 1 1 0.63 ∧
    (∃ E, 0 ≤ E ∧ fixed true 0 1 1 E ∧ guaranteed E oldMark) := by
  have p : (0:ℝ) ≤ 1 := by norm_num
  rw [old_read false p p,Reset.fixed_iff true p p,same_mark true p p]
  exact ⟨by linarith [original.1.1],by linarith [original.2.2],by linarith [preserved.2.1]⟩

/-- No energy is credited to this read from pulse 17. All 17 cycles
    must still close. Here only the final closing is unaffordable. -/
theorem last_close :
    ¬ Paid false 0 (fun i => if i = 16 then 68 else 0)
      (fun i => if i = 16 then 1 else 0) 0.63 := by
  intro p
  have last := (p.1 16 (by decide)).2
  norm_num [saved,afterOpen,charged,due,stroke,plan] at last

theorem hidden_refund :
    fixed false 0 2 0 0.63 ∧ ¬ fixed false 0 2 2 0.63 := by
  have p : (0:ℝ) ≤ 2 := by norm_num
  rw [Reset.fixed_iff false p le_rfl,Reset.fixed_iff false p p]
  constructor <;> linarith [original.1.1,original.1.2]

theorem six_or_seven :
    (∃ E, 0 ≤ E ∧ fixed false 0 3 3 E ∧ guaranteed E oldMark) ∧
    ¬ (∃ E, 0 ≤ E ∧ fixed false 0 3 4 E ∧ ∃ m, guaranteed E m) := by
  have p : (0:ℝ) ≤ 3 := by norm_num
  rw [same_mark false p p,any_mark false p (by norm_num : (0:ℝ) ≤ 4)]
  exact ⟨by linarith [preserved.1.1],by linarith [optimized.1.2]⟩

theorem none_before {t v : ℕ → ℝ} (ht : permitted t) (hv : permitted v)
    {i : ℕ} (hi : i < 16) : dim 25 t v i :=
  (Back.back_17 ht hv).1 i hi

/-- At the exact maximum an equal split pays both halves and funds the
    optimal reader. No rounding down or uncharged closure is needed. -/
theorem attained_limit (always : Bool) :
    let each := limit always 0 bestBill / 2
    0 < each ∧ fixed always 0 each each bestBill ∧ guaranteed bestBill bestMark := by
  have h : 0 < limit always 0 bestBill := by
    cases always
    · linarith [optimized.1.1]
    · linarith [optimized.2.1]
  have e : 0 < limit always 0 bestBill / 2 := half_pos h
  have cost : 0 ≤ bestBill := div_nonneg (by linarith [currency.2.2.1]) (sq_nonneg _)
  exact ⟨e,(Reset.fixed_iff always e.le e.le).mpr (by linarith),best_mark cost le_rfl⟩

end Caps
