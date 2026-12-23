import CertifiedSlopes
namespace Window.Address
open Window.K Window.Warning Window.Samples

variable {k q s e : ℕ}

theorem reflect_forward (hi : k<2*2^q) (room : e≤s+1) (sharp : Sharp k q s e)
    (n u : ℕ) (x : 2^(s+e+1) ∣ ways n k)
    (y : 2^(s+e+1) ∣ ways (n+stride q s*u) k) : 2 ∣ u := by
  have p := two_readings q s k n u hi
  have z := (p.dvd_iff (Nat.pow_dvd_pow _ (by omega : s+e+1≤2*s+2))).mpr y
  have t := (Nat.dvd_add_right x).mp z
  by_contra no
  have cp : Nat.Coprime 2 u := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega))
  exact sharp n (dvd_trans (Nat.pow_dvd_pow _ (by omega : s+e≤s+e+1)) x)
    ((cp.pow_left _).dvd_of_dvd_mul_left t)

theorem refine_ordered (hi : k<2*2^q) (room : e≤s+1) (sharp : Sharp k q s e)
    {n r : ℕ} (le : n≤r) (x : 2^(s+e+1) ∣ ways n k)
    (y : 2^(s+e+1) ∣ ways r k) (close : n%stride q s=r%stride q s) :
    n%stride q (s+1)=r%stride q (s+1) := by
  obtain ⟨u,hu⟩ := (Nat.modEq_iff_dvd' le).mp close
  have nr : r=n+stride q s*u := by omega
  rw [nr] at y ⊢
  obtain ⟨w,rfl⟩ := reflect_forward hi room sharp n u x y
  rw [←Nat.mul_assoc,show stride q s*2=stride q (s+1) by rw [twice_stride,mul_two],
      Nat.add_mul_mod_self_left]

theorem extra_bit (hi : k<2*2^q) (room : e≤s+1) (sharp : Sharp k q s e)
    {n r : ℕ} (x : 2^(s+e+1) ∣ ways n k)
    (y : 2^(s+e+1) ∣ ways r k) (close : n%stride q s=r%stride q s) :
    n%stride q (s+1)=r%stride q (s+1) := by
  rcases Nat.le_total n r with le|le
  · exact refine_ordered hi room sharp le x y close
  · exact (refine_ordered hi room sharp le y x close.symm).symm

theorem extend (hi : k<2*2^q) (room : e≤s+1) (sharp : From k q s e)
    {n r d : ℕ} (x : 2^d ∣ ways n k) (y : 2^d ∣ ways r k)
    (close : n%stride q s=r%stride q s) :
    n%2^(q+(d-e))=r%2^(q+(d-e)) := by
  have up (j : ℕ) (le : j+e≤d) : n%stride q j=r%stride q j := by
    induction j with
    | zero => exact clip close (by omega : q+0≤q+s)
    | succ j ih =>
      by_cases low : j<s
      · exact clip close (by omega : q+(j+1)≤q+s)
      have p := Nat.pow_dvd_pow 2 (by omega : j+e+1≤d)
      exact extra_bit hi (by omega) (sharp j (by omega))
        (dvd_trans p x) (dvd_trans p y) (ih (by omega))
  by_cases ed : e≤d
  · exact up _ (by omega)
  exact clip close (by omega : q+(d-e)≤q+s)

end Window.Address
