import SecantBridge

noncomputable section
namespace Stripes.Slide
open Finset Polynomial Density

variable {b J a e D h m w i : ℕ} {q r c : ℤ} {s : Finset ℕ} {f : ℕ → ℕ}

theorem initial_next (le : b ≤ J) (q c : ℤ) :
    initial (J+1) b q c=initial J b q c*(c-q*(J+1:ℕ)) := by
  have zero : Stripes.w b (J+1)=0 := by simp [Stripes.w,Nat.choose_eq_zero_of_lt (by omega : b < J+1)]
  rw [initial,initial,sum_range_succ _ (J+1),zero,
    zero_mul,add_zero,sum_mul]
  apply sum_congr rfl
  intro j hj
  have different : J+1 ≠ j := (mem_range.mp hj).ne'
  have out : J+1 ∉ (range (J+1)).erase j := by simp
  rw [range_add_one (n:=J+1),erase_insert_of_ne different,prod_insert out]
  ring

theorem initial_factor (le : b ≤ J) (q c : ℤ) :
    initial J b q c=initial b b q c*∏ i ∈ Ico (b+1) (J+1), (c-q*i) := by
  induction J,le using Nat.le_induction with
  | base => simp
  | succ j ge ih =>
    rw [initial_next ge,ih,prod_Ico_succ_top (by omega : b+1 ≤ j+1),mul_assoc]

theorem low_above (safe : Clear a J e) : J < a%2^(e+1) := by
  by_contra! le
  apply safe _ le
  rw [← Nat.cast_ofNat (n:=2),← Nat.cast_pow,← Nat.modEq_iff_dvd]
  simp [Nat.ModEq]

theorem product_copy (odd : ¬2 ∣ q) (close : (2:ℤ)^(e+1) ∣ c-q*a)
    (above : J < a) (short : a < 2^(e+1)) (sub : s ⊆ range (J+1)) :
    ∃ t, OrderTwo t (∏ j ∈ s, ((a:ℤ)-j)) ∧ OrderTwo t (∏ j ∈ s, (c-q*j)) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty]
    exact ⟨0,OrderTwo.unit (by decide),OrderTwo.unit (by decide)⟩
  | @insert j s out ih =>
    obtain ⟨t,left,right⟩ := ih (fun _ hj => sub (mem_insert_of_mem hj))
    have low := mem_range_succ_iff.mp (sub (mem_insert_self _ _))
    obtain ⟨u,ord⟩ := OrderTwo.exists_of_ne (show (a:ℤ)-j ≠ 0 by omega)
    have cap : u ≤ e := by
      by_contra! bad
      have zero := small_zero (dvd_trans (pow_dvd_pow (2:ℤ) bad) ord.lower)
        (show ((a:ℤ)-j).natAbs < 2^(e+1) by omega)
      omega
    have same : OrderTwo u (c-q*j) := by
      have prod : OrderTwo u (q*((a:ℤ)-j)) := by
        simpa using (OrderTwo.unit odd).mul ord
      rw [show c-q*j=q*((a:ℤ)-j)+(c-q*a) by ring]
      exact prod.add (dvd_trans (pow_dvd_pow _ (by omega)) close)
    rw [prod_insert out,prod_insert out]
    exact ⟨_,ord.mul left,same.mul right⟩

theorem price_cap (above : J < a) (short : a < 2^(e+1))
    (paid : (2:ℤ)^h ∣ (base J).eval (a:ℤ)) : h ≤ vf J+2*e := by
  rw [Lift.base_value _ _ above] at paid
  have good : a ≠ 0 := by omega
  have chosen := (Nat.choose_pos (by omega : J ≤ a-1)).ne'
  have p : 2^h ∣ J.factorial*(a*(a-1).choose J) := by exact_mod_cast paid
  have ord := (Nat.prime_two.pow_dvd_iff_le_factorization
    (mul_ne_zero (Nat.factorial_ne_zero J) (mul_ne_zero good chosen))).mp p
  rw [Nat.factorization_mul (Nat.factorial_ne_zero J) (mul_ne_zero good chosen),
    Nat.factorization_mul good chosen,Finsupp.add_apply,Finsupp.add_apply] at ord
  have lo := Nat.le_log_of_pow_le (by decide) (Nat.ordProj_le 2 good)
  have hi := (Nat.factorization_choose_le_log (n:=a-1) (k:=J) (p:=2)).trans
    (Nat.log_mono_right (Nat.sub_le a 1))
  have := Nat.log_lt_of_lt_pow good short
  unfold vf
  omega

theorem remove_tail (le : b ≤ J) (safe : Clear a J e)
    (odd : ¬2 ∣ q) (close : (2:ℤ)^(e+1) ∣ c-q*a)
    (paid : (2:ℤ)^h ∣ initial J b q c) (room : vf J+2*e+D ≤ h) :
    (2:ℤ)^D ∣ initial b b q c := by
  let y := a%2^(e+1)
  have moved : (2:ℤ)^(e+1) ∣ (a:ℤ)-y := by
    rw [← Nat.cast_ofNat (n:=2),← Nat.cast_pow,← Nat.modEq_iff_dvd]
    simp [y,Nat.ModEq]
  have other : (2:ℤ)^(e+1) ∣ c-q*y := by
    rw [show c-q*y=(c-q*a)+q*((a:ℤ)-y) by ring]
    exact dvd_add close (dvd_mul_of_dvd_right moved _)
  have above := low_above safe
  have short := Nat.mod_lt a (Nat.two_pow_pos (e+1))
  have sub : Ico (b+1) (J+1) ⊆ range (J+1) :=
    fun _ hx => mem_range.mpr (mem_Ico.mp hx).2
  obtain ⟨t,L,U⟩ := product_copy odd other above short sub
  have cap := price_cap above short (h:=t) (by
    rw [← base_product]
    exact dvd_trans L.lower (prod_dvd_prod_of_subset _ _ _ sub))
  rw [initial_factor le,mul_comm] at paid
  exact U.cancel_lower (dvd_trans (pow_dvd_pow _ (by omega)) paid)

end Stripes.Slide
