import OddDistance

namespace Window.Block

theorem central_square_bound (m : ℕ) :
    (3*m+1)*(Nat.centralBinom m)^2 ≤ (4^m)^2 := by
  induction m with
  | zero => decide +kernel
  | succ m ih =>
    apply Nat.le_of_mul_le_mul_left _ (show 0<(m+1)^2 by positivity)
    calc
      _ = ((3*(m+1)+1)*(2*(2*m+1))^2)*(Nat.centralBinom m)^2 := by
        rw [Nat.mul_left_comm,←mul_pow,Nat.succ_mul_centralBinom_succ]
        ring
      _ ≤ (4*(m+1))^2 * (3*m+1)*(Nat.centralBinom m)^2 :=
        Nat.mul_le_mul_right _ (by nlinarith)
      _ ≤ (4*(m+1))^2*(4^m)^2 := by rw [mul_assoc];exact Nat.mul_le_mul_left _ ih
      _ = _ := by rw [pow_succ 4];ring

theorem save_32 (n : ℕ) (lo : 341≤n) : 32*Nat.centralBinom n≤4^n := by
  apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
  rw [mul_pow]
  exact (Nat.mul_le_mul_right _ (by omega : 32^2≤3*n+1)).trans (central_square_bound n)

theorem large_doubling (n : ℕ) (lo : 341≤n) :
    32*Nat.lcmUpto (2*n) ≤ 4^n*Nat.lcmUpto n := by
  have h := lcm_bridge (2*n) n (by omega)
  rw [show 2*n-n=n by omega,←Nat.centralBinom_eq_two_mul_choose] at h
  have pos : 0<Nat.centralBinom n := by
    rw [Nat.centralBinom_eq_two_mul_choose];exact Nat.choose_pos (by omega)
  have u := Nat.le_of_dvd (Nat.mul_pos pos (Nat.lcmUpto_pos _)) h
  exact (Nat.mul_le_mul_left 32 u).trans
    (by rw [←Nat.mul_assoc];exact Nat.mul_le_mul_right _ (save_32 n lo))

def budget (t : ℕ) := 5*t+3*(8-t)

theorem advance (t : ℕ) (lo : 5≤t) :
    2^(budget (t+1)-budget t)*Nat.lcmUpto (widthAt (t+1)) ≤
    4^widthAt t * Nat.lcmUpto (widthAt t) := by
  rw [show widthAt (t+1)=2*widthAt t from Nat.pow_succ']
  by_cases low : t<8
  · rw [show budget (t+1)-budget t=2 by unfold budget;omega]
    exact doubled_price _ ((by decide : 5≤(2:ℕ)^(5+1)).trans
      (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ lo)))
  · rw [show budget (t+1)-budget t=5 by unfold budget;omega]
    exact large_doubling _ ((by decide : 341≤(2:ℕ)^(8+1)).trans
      (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ (by omega))))

theorem stronger (t : ℕ) (lo : 5≤t) :
    2^budget t*Nat.lcmUpto (widthAt t)<4^limit t := by
  induction t,lo using Nat.le_induction with
  | base => decide +kernel
  | succ t low ih =>
    calc
      _ = 2^budget t*(2^(budget (t+1)-budget t)*Nat.lcmUpto (widthAt (t+1))) := by
        rw [←mul_assoc,←pow_add,Nat.add_sub_of_le (by unfold budget;omega)]
      _ ≤ 2^budget t*(4^widthAt t * Nat.lcmUpto (widthAt t)) :=
        Nat.mul_le_mul_left _ (advance _ low)
      _ = 4^widthAt t*(2^budget t * Nat.lcmUpto (widthAt t)) := by ring
      _ < 4^widthAt t*4^limit t := Nat.mul_lt_mul_of_pos_left ih (by positivity)
      _ = _ := by rw [←pow_add,limit_next,show widthAt t+limit t=2*limit t+1 by
                   have := limit_succ t;omega]

theorem long_band (t : ℕ) (lo : 5≤t) :
    2^(5*t)*Nat.lcmUpto (limit t)<4^limit t := by
  have a := Nat.le_of_dvd (Nat.lcmUpto_pos (widthAt t)) (Nat.lcmUpto_dvd_lcmUpto
    (show limit t≤widthAt t by have := limit_succ t;omega))
  have b : 2^(5*t)≤(2:ℕ)^budget t := Nat.pow_le_pow_right (by decide)
    (Nat.le_add_right _ _)
  exact (Nat.mul_le_mul b a).trans_lt (stronger _ lo)

end Window.Block
