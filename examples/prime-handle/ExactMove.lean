import Neighbors

/-! The entire new factor can be computed from the reduced numerator
and the part of the fixed integer absent from the earlier reading. -/
namespace PrimeWorkshop.Handle

variable {n d a b u v g : ℕ}

theorem room (pos : 0 < b) (xa : a ∣ g) (xb : b ∣ g) : fresh a b ∣ g / a := by
  have cop := (Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right a pos)).symm
  apply cop.dvd_of_dvd_mul_left
  apply (Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_right ..) (Nat.gcd_pos_of_pos_right _ pos)).mpr
  rw [←mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_left ..),Nat.mul_div_cancel' xa]
  exact xb

theorem lower {e : ℕ} (pos : 0 < b) (eq : b*v = a*u) (cop : u.Coprime v)
    (factor : e ∣ u) (space : e ∣ g / Nat.gcd g a) :
    e ∣ fresh (Nat.gcd g a) (Nat.gcd g b) := by
  let x := g.gcd a
  let y := g.gcd b
  let c := x.gcd y
  have cx : c ∣ x := Nat.gcd_dvd_left ..
  have cy : c ∣ y := Nat.gcd_dvd_right ..
  have ca : c ∣ a := cx.trans (Nat.gcd_dvd_right ..)
  have cb : c ∣ b := cy.trans (Nat.gcd_dvd_right ..)
  have cp : 0 < c := Nat.gcd_pos_of_pos_right _ (Nat.gcd_pos_of_pos_right _ pos)
  have cut : b/c*v = a/c*u := by
    apply Nat.mul_left_cancel cp
    rw [←mul_assoc,←mul_assoc,Nat.mul_div_cancel' cb,Nat.mul_div_cancel' ca,eq]
  have back : e ∣ b / c := (cop.of_dvd_left factor).dvd_of_dvd_mul_right
    (by rw [cut];exact dvd_mul_of_dvd_right factor _)
  have cg : c * e ∣ g := (Nat.mul_dvd_mul_right cx e).trans
    ((Nat.dvd_div_iff_mul_dvd (Nat.gcd_dvd_left ..)).mp space)
  exact (Nat.dvd_div_iff_mul_dvd cy).mpr
    (Nat.dvd_gcd cg ((Nat.dvd_div_iff_mul_dvd cb).mp back))

theorem clean_ratio (g : ℕ) (pa : 0 < a) (pb : 0 < b) (eq : b*v = a*u)
    (cop : u.Coprime v) :
    fresh (g.gcd a) (g.gcd b) = Nat.gcd (g / Nat.gcd g a) u := by
  apply Nat.dvd_antisymm
  · exact Nat.dvd_gcd (room (Nat.gcd_pos_of_pos_right _ pb) (Nat.gcd_dvd_left ..)
      (Nat.gcd_dvd_left ..)) (move g pa pb eq).1
  exact lower pb eq cop (Nat.gcd_dvd_right ..) (Nat.gcd_dvd_left ..)

theorem ratio (g : ℕ) (pa : 0 < a) (pb : 0 < b) (pv : 0 < v) (eq : b*v = a*u) :
    fresh (g.gcd a) (g.gcd b) = Nat.gcd (g / Nat.gcd g a) (u / Nat.gcd u v) := by
  have hp := Nat.gcd_pos_of_pos_right u pv
  have red : b * (v / u.gcd v) = a * (u / u.gcd v) := by
    apply Nat.mul_right_cancel hp
    rw [mul_assoc,mul_assoc,Nat.div_mul_cancel (Nat.gcd_dvd_right ..),
      Nat.div_mul_cancel (Nat.gcd_dvd_left ..),eq]
  exact clean_ratio g pa pb red (Nat.coprime_div_gcd_div_gcd hp)

theorem exact_move (g : ℕ) (step : d < n) :
    fresh (reading n g d) (reading n g (d+1)) =
    Nat.gcd (g / reading n g d) ((n-d) / Nat.gcd (n-d) (d+1)) :=
  ratio _ (Nat.choose_pos step.le) (Nat.choose_pos step) (by omega)
    (Nat.choose_succ_right_eq n d)

theorem exact_loss (g : ℕ) (step : d < n) :
    fresh (reading n g (d+1)) (reading n g d) =
    Nat.gcd (g / reading n g (d+1)) ((d+1) / Nat.gcd (d+1) (n-d)) :=
  ratio _ (Nat.choose_pos step) (Nat.choose_pos step.le) (by omega)
    (Nat.choose_succ_right_eq n d).symm

end PrimeWorkshop.Handle
