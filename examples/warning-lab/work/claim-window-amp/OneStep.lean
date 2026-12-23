import WholeRows
namespace Window.Amp
open Finset

theorem all_small (k n a : ℕ) :
    L (k+a+1) ∣ common k n a := by
  unfold L
  apply Finset.lcm_dvd
  intro j h
  obtain ⟨p,l⟩ := mem_Icc.mp h
  have t := Nat.mod_lt (n+a) p
  have d := (across_rule (n+a) (k+a) (common k n a)).mp (dvd_refl _) ((n+a)%j) (by omega)
  exact dvd_trans (Nat.dvd_sub_mod _) d

theorem product_bridge {m z t b : ℕ} (p : 0<z) (decomp : m∣z*t)
    (common : Nat.gcd m z∣b) : m∣b*t := by
  have d := (spacing_spec p t).mpr decomp
  have eq : Nat.gcd m z * (m/Nat.gcd m z)=m := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  exact eq ▸ Nat.mul_dvd_mul common d

-- The next modulus can only share prime powers coming from the
-- distances back to earlier moduli.
theorem shared (k n a : ℕ) (lo : k<n) :
    (n+a+1).gcd (common k n a) = (n+a+1).gcd (L (k+a+1)) := by
  let z := (n+a+1).gcd (common k n a)
  let t := common k n a / z
  have p : 0<z := Nat.gcd_pos_of_pos_left _ (Nat.succ_pos _)
  have eq : z*t=common k n a := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have zp : 0<t := Nat.div_pos (Nat.le_of_dvd (across_pos _ _ (by omega)) (Nat.gcd_dvd_right _ _)) p
  have all : common k n a ∣ L (k+a+1)*t := by
    apply (across_rule _ _ _).mpr
    intro i le
    apply product_bridge p
    · rw [eq]
      exact (across_rule _ _ _).mp (dvd_refl _) _ le
    · have d := Nat.dvd_sub (dvd_trans (Nat.gcd_dvd_right (n+a-i) z)
          (Nat.gcd_dvd_left (n+a+1) (common k n a))) (Nat.gcd_dvd_left (n+a-i) z)
      rw [show n+a+1-(n+a-i)=i+1 by omega] at d
      exact dvd_trans d (covers _ _ (by omega) (by omega))
  rw [←eq] at all
  apply Nat.dvd_antisymm
  · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (Nat.dvd_of_mul_dvd_mul_right zp all)
  · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (dvd_trans (Nat.gcd_dvd_right _ _) (all_small k n a))

theorem append_one (k n a : ℕ) :
    common k n (a+1) = (n+a+1).lcm (common k n a) := by
  have e (x : ℕ) : common k n (a+1) ∣ x ↔ (n+a+1).lcm (common k n a)∣x := by
    simp only [common,Nat.lcm_dvd_iff,across_rule,←Nat.add_assoc]
    constructor
    · intro h
      exact ⟨by simpa using h 0 (by omega),fun i l => by simpa using h (i+1) (by omega)⟩
    · rintro ⟨m,l⟩ (_|i) t
      · exact m
      · simpa using l i (by omega)
  exact Nat.dvd_antisymm ((e _).mpr (dvd_refl _)) ((e _).mp (dvd_refl _))

theorem unscale {k n : ℕ} (a : ℕ) :
    L k*spacing k n a = common k n a := by
  have d := dvd_trans (show L k ∣ L (k+a+1) from Nat.lcmUpto_dvd_lcmUpto (by omega))
    (all_small k n a)
  rw [spacing,Nat.gcd_eq_right_iff_dvd.mpr d,Nat.mul_div_cancel' d]

def jump (k n a : ℕ) := (n+a+1)/(n+a+1).gcd (L (k+a+1))

theorem price_step {k n : ℕ} (lo : k<n) (a : ℕ) :
    spacing k n (a+1)=spacing k n a*jump k n a := by
  apply Nat.eq_of_mul_eq_mul_left (show 0<L k from Nat.lcmUpto_pos _)
  rw [unscale,←mul_assoc,unscale,append_one,jump,←shared _ _ _ lo]
  apply Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_left (common k n a) (Nat.succ_pos (n+a)))
  rw [Nat.gcd_mul_lcm,mul_left_comm _ (common k n a),Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),
    mul_comm]

end Window.Amp
