import EveryPrice
noncomputable section
namespace Window.Inside
open Window.K Window.Warning Finset

variable {n k d c j N p a b i y t h r m : ℕ}

theorem same_base (m : ℕ) : base (2*m)=1 := by unfold base;split <;> omega

theorem odd_base (m : ℕ) : base (2*m+1)=0 := by unfold base;split <;> omega

theorem even_fee (hm : 0<m) : fee (2*m) = 2*Nat.lcmUpto m := by
  apply Nat.dvd_antisymm
  · apply Finset.lcm_dvd
    intro j mem
    have v := seat.mp mem
    have h : j/2∣Nat.lcmUpto m :=
      Finset.dvd_lcm (s:=Icc 1 m) (b:=j/2) (f:=id) (mem_Icc.mpr ⟨by omega,by omega⟩)
    change j∣_
    exact (show j=2*(j/2) by omega).symm ▸ (Nat.mul_dvd_mul (dvd_refl 2) h)
  have dv : 2∣fee (2*m) := must (seat.mpr ⟨by decide,by omega,by omega⟩)
  obtain ⟨a,ha⟩ := dv
  rw [ha]
  apply Nat.mul_dvd_mul (dvd_refl 2)
  apply Finset.lcm_dvd
  intro j mem
  have hj := mem_Icc.mp mem
  apply (Nat.mul_dvd_mul_iff_left (by decide : 0<2)).mp
  rw [←ha]
  exact must (seat.mpr ⟨by simp;omega,by simp;omega,by simp⟩)

theorem odd_fee (m : ℕ) : fee (2*m+1) = Window.Warning.Odd.common m := by
  induction m with
  | zero =>
    rw [fee,show seats (2*0+1)={1} by ext;rw [seat,mem_singleton];omega]
    simp [Window.Warning.Odd.common]
  | succ m ih =>
    rw [show 2*(m+1)+1=2*m+1+2 by omega,grow_fee,ih,
      Nat.lcm_comm,Window.Warning.Odd.common]

theorem shift_only (start k c t : ℕ) :
    (∀ n≥start, c * ways n k ≡ t [MOD n+1]) ↔ fee k∣c ∧ t=c*base k := by
  constructor
  · intro h
    let x := fee k * (c*base k)
    let y := fee k * t
    let w := start+x+y
    have v := affine (n:=w) (dvd_mul_right (fee k) c)
    rw [mul_assoc,mul_assoc] at v
    have f : x ≡ y [MOD w+1] :=
      v.symm.trans ((h w (by unfold w;omega)).mul_left _)
    have z : x=y := by
      unfold Nat.ModEq at f
      rwa [Nat.mod_eq_of_lt (by unfold w;omega : x<w+1),
        Nat.mod_eq_of_lt (by unfold w;omega : y<w+1)] at f
    have yes : c*base k=t := Nat.eq_of_mul_eq_mul_left (fee_pos k) z
    refine ⟨(fixed_tail start k c).mp ?_,yes.symm⟩
    intro n ge
    have e := h n ge
    rw [paired,mul_add,←yes] at e
    exact Nat.modEq_zero_iff_dvd.mp ((Nat.ModEq.refl (c*base k)).add_left_cancel
      (show c*base k+c*count (n+1) k ≡ c*base k+0 [MOD n+1] from e))
  rintro ⟨dv,rfl⟩ n _
  exact affine dv

/-- The unshifted row also gives a necessary reading for the same exponent. -/
theorem raw_row (n k : ℕ) : n ∣ Nat.lcmUpto k * (ways n k - 1) := by
  have terms : ways n k = 1 + ∑ i∈range k,n.choose (i+1) := by
    rw [Window.Center.standard_count,sum_range_succ',Nat.choose_zero_right,add_comm]
  rw [terms,Nat.add_sub_cancel_left,mul_sum]
  apply dvd_sum
  intro i hi
  have dv : i+1 ∣ Nat.lcmUpto k :=
    Finset.dvd_lcm (f:=id) (s:=Icc 1 k) (b:=i+1)
      (mem_Icc.mpr ⟨by omega,mem_range.mp hi⟩)
  obtain ⟨t,e⟩ := dv
  cases n with
  | zero => simp
  | succ n =>
    rw [e,mul_comm _ t,mul_assoc,mul_comm (i+1),←Nat.add_one_mul_choose_eq]
    exact dvd_trans (dvd_mul_right _ _) (dvd_mul_left _ _)

theorem neighbors (eq : ways n (2*m) = 2^b) :
    n ∣ Nat.lcmUpto (2*m)*(2^b-1) ∧ n+1 ∣ fee (2*m)*(2^b-1) := by
  have lo := raw_row n (2*m)
  rw [eq] at lo
  have hi := at_hit eq
  rw [same_base] at hi
  exact ⟨lo,hi⟩

theorem constants :
    Nat.lcmUpto 16=720720 ∧ fee 16=1680 := by
  constructor
  · decide +kernel
  rw [show 16=2*8 by decide,even_fee (by decide)]
  decide +kernel

theorem all_sixteen (start c t : ℕ) :
    (∀ n≥start, c * ways n 16 ≡ t [MOD n+1]) ↔ 1680∣c ∧ t=c := by
  rw [shift_only,constants.2,show base 16=1 by decide,mul_one]

end Window.Inside
