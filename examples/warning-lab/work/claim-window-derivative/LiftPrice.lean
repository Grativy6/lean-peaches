import SharpWindow
noncomputable section
namespace Window.Derivative
open scoped Classical
open Window.K Window.Roots Window.Settling Window.Missing Window.Samples Window.Warning

variable {k p s v q j d h r : ℕ} {z : D}

theorem shifted_mod (x y t : ℕ) : x+2^y ≡ x [MOD 2^t] ↔ t≤y := by
  rw [Nat.modEq_iff_dvd]
  push_cast
  rw [sub_add_eq_sub_sub,sub_self,zero_sub,dvd_neg]
  exact_mod_cast Nat.pow_dvd_pow_iff_le_right (by decide : 1<2) (k:=t) (l:=y)

theorem ordinary_step (hi : k<2*2^p) (st : Stable k p s r v)
    (good : 2^d ∣ ways r k) (paid : v≤d) (wide : p+s≤j) :
    2^d ∣ ways (r+2^j) k ↔ p+s+(d-v)≤j := by
  have h := st.precision hi (2^(j-(p+s))) 0 (d-v)
  rw [reading,reading,mul_zero,add_zero,stride,←pow_add,Nat.add_sub_of_le wide,
    Nat.add_sub_of_le paid,Nat.modEq_zero_iff_dvd,
    Nat.pow_dvd_pow_iff_le_right (by decide : 1<2)] at h
  have u := Nat.modEq_zero_iff_dvd.mpr good
  rw [←Nat.modEq_zero_iff_dvd]
  exact (show ways (r+2^j) k ≡ 0 [MOD 2^d] ↔ ways (r+2^j) k ≡ ways r k [MOD 2^d] from
    ⟨fun e => e.trans u.symm, fun e => e.trans u⟩).trans (h.trans (by omega))

theorem stays {n : ℕ} (hi : k<2*2^p)
    (st : Stable k p s (n%stride p s) v) : Stable k p s n v := by
  have a := st.move hi (n/stride p s)
  rwa [Nat.mod_add_div] at a

-- Both calculations describe exactly the same pass/fail test, once
-- we have a close enough representative and can flip either candidate bit.
theorem paired (hi : k<2*2^p) (cert : Safe k q) (root : z∈places k)
    (st : Stable k p s (addr (p+s) z) v) (deep : Deep k q d)
    (left : p+s≤radiusBits k d z) (right : q+1≤p+s+(d-v)) (paid : v≤d) :
    radiusBits k d z=p+s+(d-v) := by
  let a := radiusBits k d z
  let n := addr a z
  have upper : q+1≤a := room cert deep root
  have initial : Stable k p s n v := by
    apply stays hi
    rw [show n%stride p s=addr (p+s) z from prefix_low z left]
    exact st
  have good : 2^d∣ways n k := prefix_passes cert deep root le_rfl
  have flip (j : ℕ) (h : q+1≤j) (l : p+s≤j) : a≤j ↔ p+s+(d-v)≤j :=
    (shifted cert deep root upper j h le_rfl).symm.trans (ordinary_step hi initial good paid l)
  exact le_antisymm ((flip _ right (by omega)).mpr le_rfl) ((flip _ upper left).mp le_rfl)

theorem price (hi : k<2*2^p) (hk : 0<k) (root : z∈places k)
    (st : Stable k p s (addr (p+s) z) v) :
    height k z+(p+s)=fee k+v := by
  let q := orderCap k
  let d := (q+(q+1))+(p+s)+v
  have cert := default_safe hk
  have h : height k z≤q := (at_root cert root).1
  have deep : Deep k q d := by unfold Deep d;omega
  have eq := paired hi cert root st deep
    (by unfold radiusBits d;omega) (by unfold d;omega) (by unfold d;omega)
  unfold radiusBits d at eq
  omega

end Window.Derivative
