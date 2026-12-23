import Budget
namespace Window.Witness
open Window.Difference

variable {k e u a v m j d L : ℕ}

theorem Fits.spare (h : Fits k e u a v m j d L) : 0<j := by
  have t := h.pigeon
  by_contra! no
  rw [Nat.eq_zero_of_le_zero no,zero_mul] at t
  omega

theorem Fits.short (h : Fits k e u a v m j d L) : j+(k-1)<m := by
  have lt : a*(j+(k-1)) < a*m := by
    have b := h.shared
    unfold base at b
    omega
  exact Nat.lt_of_mul_lt_mul_left lt

theorem Fits.degree (h : Fits k e u a v m j d L) (hk : 3≤k) :
    m≤d ∧ d<(k-1)*m := by
  have c := Nat.mul_le_mul_right m hk
  have p := h.spare
  have r := h.room
  have t := h.short
  have eq : (k-1)*m+m=k*m := by
    rw [←Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega)]
  omega

theorem Fits.expense (h : Fits k e u a v m j d L) :
    price k u j m < 2*j*(base u d L+(u+3)) := by
  unfold price base
  have left := congrArg (fun i => i*(j*(u+3)+entry k*k*m)) h.room
  have p := h.pigeon
  nlinarith only [left,p,Nat.zero_le (k*m),Nat.zero_le j]

theorem Fits.minimum (h : Fits k e u a v m j d L) (hk : 3≤k) : u+3≤a := by
  have p := Nat.mul_le_mul_right (u+3) (h.degree hk).1
  have b := h.shared
  unfold base at b
  have e : (u+3)*m < a*m := by
    rw [Nat.mul_comm _ m]
    omega
  exact (Nat.lt_of_mul_lt_mul_right e).le

theorem Fits.gain (h : Fits k e u a v m j d L) (hk : 3≤k) (he : 2≤e) :
    Gain k e u a j m := by
  have save : (e+1)*(u+3) ≤ e*a*(k-1) := by
    have p := Nat.mul_le_mul_left (e+1) (h.minimum hk)
    have q := Nat.mul_le_mul_left (e*a) (by omega : 2≤k-1)
    have r := Nat.mul_le_mul_right a he
    nlinarith only [p,q,r,Nat.zero_le a]
  have eq : (e+1)*(base u d L+(u+3)) + e*a*j ≤ e*a*m := by
    have t := Nat.mul_le_mul_left e h.shared
    nlinarith only [save,t,h.later,Nat.zero_le (cost k)]
  have p := Nat.mul_lt_mul_of_pos_left h.expense (Nat.succ_pos e)
  have r := Nat.mul_le_mul_left (2*j) eq
  unfold Gain
  nlinarith only [p,r]

theorem necessary (hk : 3≤k) (he : 2≤e) (some : Possible k e u a v) :
    Pass k e u a := by
  obtain ⟨_,_,_,_,h⟩ := some
  exact pass_of_gain (h.gain hk he)

-- Even free lower-order terms could not cross this barrier.
theorem floor_test (pass : Pass k e u a) : (e+1)*k*(u+3+entry k) < 2*e*a := by
  by_contra! b
  have z : linearPart k e u a=0 := Nat.sub_eq_zero_of_le b
  rw [Pass,z] at pass
  omega

end Window.Witness
