import ShiftLaw
noncomputable section
namespace Window.Signs
open Window.K Window.Warning Window.Inside Finset

variable {n k d c j N p a b i y t h r m : ℕ}

def neutral (x : ℕ) := x%8=1 ∨ x%8=7

def bit (x : ℕ) := if x%8=3 ∨ x%8=5 then 1 else 0

theorem reflected (x : ℕ) (q : neutral y) : bit (x*y)=bit x := by
  unfold bit
  rw [Nat.mul_mod]
  rcases q with e|e <;> rw [e] <;> split_ifs <;> omega

theorem strip_seven (odd : b%2=1) (dv : y∣7*(2^b-1)) : neutral y := by
  obtain ⟨d,u,a,h,rfl⟩ := Nat.dvd_mul.mp dv
  rcases (Nat.dvd_prime (by decide : Nat.Prime 7)).mp a with rfl|rfl
  · rw [one_mul];exact divisor_eight odd h
  have e := divisor_eight odd h
  unfold neutral
  omega

theorem quotient_dvd (pos : 0<x) (dv : x ∣ d*y) : x / x.gcd d ∣ y := by
  have p := Nat.gcd_pos_of_pos_left d pos
  have c := Nat.coprime_div_gcd_div_gcd p
  apply c.dvd_of_dvd_mul_left
  apply (Nat.mul_dvd_mul_iff_left p).mp
  rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_left ..),←mul_assoc,
    Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)]

theorem sign_law (pos : 0<r) (o : r%2=1) (odd : b%2=1)
    (dv : r∣6435*((7*(2^b-1))*2^t)) :
    bit r=bit (r.gcd 6435) := by
  have co := (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr o)).pow_right t
  have small : r∣6435*(7*(2^b-1)) := co.dvd_of_dvd_mul_right
    (by rwa [mul_assoc])
  have clean := strip_seven odd (quotient_dvd pos small)
  have eq := reflected (r.gcd 6435) clean
  rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)] at eq

/-- Use the low 37 bits only. The seed table will verify that three odd bits remain. -/
def scale (x : ℕ) := x.gcd (2^37)
def unit (x : ℕ) := x / scale x
def Ready (x : ℕ) := scale x * 8 ∣ 2^37 ∧ unit x%2=1

theorem transfer (same : N ≡ x [MOD 2^37]) (ok : Ready x) :
    scale N=scale x ∧ unit N ≡ unit x [MOD 8] := by
  have g : scale N=scale x := same.gcd_eq
  have p : 0<scale x := Nat.gcd_pos_of_pos_right x (by decide)
  refine ⟨g,?_⟩
  rw [unit,unit,g]
  apply Nat.ModEq.mul_left_cancel' p.ne'
  have d : scale x ∣ N := by rw [←g];exact Nat.gcd_dvd_left ..
  rw [Nat.mul_div_cancel' d,Nat.mul_div_cancel' (show scale x∣x from Nat.gcd_dvd_left ..)]
  exact same.of_dvd ok.1

theorem predictable (same : N ≡ x [MOD 2^37]) (ok : Ready x)
    (odd : b%2=1) (dv : N∣6435*((7*(2^b-1))*2^t)) :
    bit (unit x)=bit (N.gcd 6435) := by
  have e := (transfer same ok).2
  have eq : bit (unit x)=bit (unit N) := by unfold bit;rw [show unit N%8=unit x%8 from e]
  have o : unit N%2=1 :=
    (show unit N%2=unit x%2 from e.of_dvd (by decide : 2∣8)).trans ok.2
  have s := sign_law (r:=unit N) (by omega) o odd
    (dvd_trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left N (2^37))) dv)
  have co := Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_right N (2^37))
    (by decide : Nat.Coprime (2^37) 6435)
  have u := co.gcd_mul_left_cancel (unit N)
  rw [unit,scale,Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)] at u
  exact eq.trans (s.trans (congrArg bit u.symm))

end Window.Signs
