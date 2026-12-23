import OneRival
namespace Window.Block
open Window.K Window.Warning

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 262145
set_option Elab.async false

theorem split63 :
    separation 5=48 ∧ bottom 5=39332467330881 ∧ upper 5=65628995799 := by
  decide +kernel

theorem check_sums : ∀ i : Fin 12,
    segment 0 (5+i.val)/radix (5+i.val) < segment 0 (5+i.val)%radix (5+i.val) := by
  decide +kernel

theorem table16 {t : ℕ} (lo : 5≤t) (hi : t≤16) : ¬Live t := by
  intro h
  have a := check_sums ⟨t-5,by omega⟩
  change segment 0 (5+(t-5))/radix (5+(t-5)) < segment 0 (5+(t-5))%radix (5+(t-5)) at a
  rw [Nat.add_sub_of_le lo,←balanced] at a
  exact a.not_ge (live_small h)

theorem under18 (k n : ℕ) (lo : 5≤k) (hi : k<262143) (odd : Odd k)
    (hit : Extra n k) (later : n≠2*k+1) : n+1∣Nat.lcmUpto k := by
  by_contra miss
  obtain ⟨t,l,e,h,_⟩ := bigger_limit lo odd hit later miss
  apply table16 l _ h
  by_contra! high
  have large := Nat.pow_le_pow_right (by decide : 0<2)
    (show 18≤t+1 by omega)
  change 262144≤widthAt t at large
  have := limit_succ t
  omega

end Window.Block
