import Calibrate
namespace Window.Block

theorem save_four (s : ℕ) (lo : 5≤s) :
    4*Nat.centralBinom s≤4^s := by
  induction s,lo using Nat.le_induction with
  | base => decide +kernel
  | succ s _ ih =>
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos s)
    calc
      _ = 2*(2*s+1)*(4*Nat.centralBinom s) := by
        rw [Nat.mul_left_comm (s+1) 4,Nat.succ_mul_centralBinom_succ]
        ring
      _ ≤ ((s+1)*4)*4^s := Nat.mul_le_mul (by omega) ih
      _ = _ := by rw [Nat.succ_eq_add_one,Nat.pow_succ'];ring

theorem doubled_price (n : ℕ) (lo : 5≤n) :
    4*Nat.lcmUpto (2*n) ≤ 4^n * Nat.lcmUpto n := by
  have h := lcm_bridge (2*n) n (by omega)
  rw [show 2*n-n=n by omega,←Nat.centralBinom_eq_two_mul_choose] at h
  have pos : 0<Nat.centralBinom n := by
    rw [Nat.centralBinom_eq_two_mul_choose];exact Nat.choose_pos (by omega)
  have u := Nat.le_of_dvd (Nat.mul_pos pos (Nat.lcmUpto_pos _)) h
  exact (Nat.mul_le_mul_left 4 u).trans
    (by rw [←Nat.mul_assoc];exact Nat.mul_le_mul_right _ (save_four n lo))

theorem special_band (t : ℕ) (lo : 3≤t) :
    2^(2*t+2)*Nat.lcmUpto (widthAt t) < 4^limit t := by
  induction t,lo using Nat.le_induction with
  | base => decide +kernel
  | succ t low ih =>
    have big : 5≤widthAt t := by
      exact (by decide : 5≤(2:ℕ)^(3+1)).trans (Nat.pow_le_pow_right (by decide) (by omega))
    calc
      _ = 2^(2*t+2)*(4*Nat.lcmUpto (2*widthAt t)) := by
        rw [show 2*(t+1)+2=2*t+2+2 by omega,Nat.pow_add,
          show widthAt (t+1)=2*widthAt t from Nat.pow_succ']
        ring
      _ ≤ 2^(2*t+2)*(4^widthAt t * Nat.lcmUpto (widthAt t)) :=
        Nat.mul_le_mul_left _ (doubled_price _ big)
      _ = 4^widthAt t * (2^(2*t+2)*Nat.lcmUpto (widthAt t)) := by ring
      _ < 4^widthAt t * 4^limit t := Nat.mul_lt_mul_of_pos_left ih (by positivity)
      _ = _ := by rw [←pow_add,limit_next,show widthAt t+limit t=2*limit t+1 by
                    have := limit_succ t;omega]

def rangeBits (t : ℕ) := 2*limit t-(3*t+1)
def Candidate (t x : ℕ) :=
  0<x ∧ widthAt t*x∣4*Nat.lcmUpto (limit t) ∧ 2^(2*limit t)∣Window.K.ways (position t x) (limit t)

variable {t x : ℕ}

theorem total_bits (p : 0<t) : 3*t+1+rangeBits t=2*limit t :=
  Nat.add_sub_of_le (by have := limit_large t p;omega)

theorem Candidate.size (h : Candidate t x) (lo : 3≤t) : x<2^rangeBits t := by
  have up := Nat.le_of_dvd (Nat.mul_pos (by decide : 0<4) (Nat.lcmUpto_pos _)) h.2.1
  have more := Nat.le_of_dvd (Nat.lcmUpto_pos (widthAt t)) (Nat.lcmUpto_dvd_lcmUpto
    (show limit t≤widthAt t by have := limit_succ t;omega))
  have H := special_band t lo
  apply Nat.lt_of_mul_lt_mul_left (a:=2^(3*t+1))
  calc
    _ = 2^(2*t)*(widthAt t*x) := by rw [widthAt,←Nat.mul_assoc,←pow_add];congr 2;omega
    _ ≤ 2^(2*t)*(4*Nat.lcmUpto (widthAt t)) :=
      Nat.mul_le_mul_left _ (up.trans (Nat.mul_le_mul_left _ more))
    _ = 2^(2*t+2)*Nat.lcmUpto (widthAt t) := by rw [pow_add];ring
    _ < 4^limit t := H
    _ = _ := by rw [←pow_add,total_bits (by omega),pow_mul];norm_num

theorem Candidate.not_four (h : Candidate t x) : ¬4∣x := by
  intro bad
  have d := dvd_trans (Nat.mul_dvd_mul_left (widthAt t) bad) h.2.1
  rw [Nat.mul_comm] at d
  have a : 2^(t+1)∣Nat.lcmUpto (limit t) := (Nat.mul_dvd_mul_iff_left (by decide : 0<4)).mp d
  have kpos : 0<limit t := by
    have := Nat.one_lt_two_pow (by omega : t+1≠0)
    unfold limit widthAt;omega
  rw [Nat.prime_two.pow_dvd_iff_le_factorization (Nat.lcmUpto_ne_zero _),
      Nat.factorization_lcmUpto _ Nat.prime_two] at a
  have z := (Nat.le_log_iff_pow_le (by decide : 1<2) kpos.ne').mp a
  change widthAt t ≤ limit t at z
  have := limit_succ t
  omega

end Window.Block
