import Gate
namespace Window.Address
open Window.K Window.Warning Window.Warning.Lift Window.Samples

-- A slope of exact order s+e permits a full extra digit of *output*
-- when advancing by one binary place in the input progression.
def Regular (k q s e r : ℕ) :=
  2^(s+e) ∣ ways r k ∧
  Window.Samples.slope k r (stride q s) ≡ 2^(s+e) [MOD 2^(s+e+1)]

theorem slow_change {k q : ℕ} (hi : k<2*2^q) (s r i : ℕ) :
    Window.Samples.slope k (r+stride q s*i) (stride q s) ≡ Window.Samples.slope k r (stride q s) [MOD 2^(2*s+2)] := by
  symm
  rw [Nat.modEq_iff_dvd,Nat.cast_pow,Nat.cast_ofNat,cast_slope,cast_slope]
  exact same_slope q s k r i hi

theorem twice_stride (q s : ℕ) : stride q (s+1)=stride q s+stride q s := by
  unfold stride
  rw [←Nat.add_assoc,pow_succ,mul_two]

theorem telescope (k r u : ℕ) : Window.Samples.slope k r (u+u)=Window.Samples.slope k r u+Window.Samples.slope k (r+u) u := by
  have l := ways_mono_runs k r (r+u) (by omega)
  have h := ways_mono_runs k (r+u) (r+u+u) (by omega)
  unfold Window.Samples.slope
  rw [←Nat.add_assoc]
  omega

theorem doubled {k q s e r : ℕ} (hi : k<2*2^q) (room : e≤s)
    (reg : Regular k q s e r) (i : ℕ) :
    Window.Samples.slope k (r+stride q s*i) (stride q (s+1)) ≡ 2^(s+1+e) [MOD 2^(s+1+e+1)] := by
  let N := 2^(s+1+e+1)
  have close (z : ℕ) : Window.Samples.slope k (r+stride q s*z) (stride q s) ≡
      Window.Samples.slope k r (stride q s) [MOD N] :=
    (slow_change hi s r z).of_dvd (Nat.pow_dvd_pow _ (by omega : s+1+e+1≤2*s+2))
  rw [twice_stride,telescope]
  have a := (close i).add (close (i+1))
  rw [Nat.mul_succ,←Nat.add_assoc] at a
  have b := reg.2.mul_left' 2
  rw [two_mul (Window.Samples.slope _ _ _),←pow_succ',←pow_succ',show s+e+1=s+1+e by omega] at b
  exact a.trans b

theorem either_step {x y b : ℕ} (zero : 2^b ∣ x) (bump : y ≡ 2^b [MOD 2^(b+1)]) :
    2^(b+1) ∣ x ∨ 2^(b+1) ∣ x+y := by
  obtain ⟨z,rfl⟩ := zero
  have e := (bump.add_left (2^b*z)).dvd_iff (dvd_refl _)
  rw [e,←Nat.mul_succ,pow_succ]
  rcases (show 2 ∣ z ∨ 2 ∣ z+1 by omega) with h|h
  · exact .inl (Nat.mul_dvd_mul_left _ h)
  · exact .inr (Nat.mul_dvd_mul_left _ h)

theorem advance {k q s e r : ℕ} (hi : k<2*2^q) (room : e≤s)
    (reg : Regular k q s e r) :
    ∃ u, u%2^(q+s)=r%2^(q+s) ∧ Regular k q (s+1) e u := by
  have h := either_step reg.1 reg.2
  rw [Window.Samples.slope,Nat.add_sub_of_le (ways_mono_runs k r (r+stride q s) (by omega))] at h
  rw [show s+e+1=s+1+e by omega] at h
  rcases h with here|there
  · exact ⟨r,rfl,here,by simpa using doubled hi room reg 0⟩
  · exact ⟨r+stride q s,by simp [stride],there,by simpa using doubled hi room reg 1⟩

end Window.Address
