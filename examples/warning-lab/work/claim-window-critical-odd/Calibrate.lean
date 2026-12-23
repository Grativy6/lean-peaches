import BlockResponse

namespace Window.Block
open Window.K Window.Warning

def widthAt (t : ℕ) := 2^(t+1)
def limit (t : ℕ) := widthAt t-1
def position (t x : ℕ) := widthAt t*x-1
noncomputable def sound (t x : ℕ) := highWave (t+1) t x 0

theorem width_pos (t : ℕ) : 0<widthAt t := Nat.two_pow_pos _
theorem limit_succ (t : ℕ) : limit t+1=widthAt t :=
  Nat.sub_add_cancel (width_pos t)
theorem limit_next (t : ℕ) : limit (t+1)=2*limit t+1 := by
  have e := limit_succ t
  have h := limit_succ (t+1)
  rw [widthAt,Nat.pow_succ',←widthAt] at h
  omega

theorem limit_large (t : ℕ) (p : 0<t) : 3*t+3 ≤ 2*limit t := by
  induction t,p using Nat.le_induction with
  | base => exact (by decide : 3*1+3≤2*limit 1)
  | succ t _ ih => rw [limit_next];omega

theorem position_eq (t : ℕ) : position t 2=2*limit t+1 := by
  rw [position,←limit_succ];omega

theorem positive_position (t : ℕ) {x : ℕ} (h : 0<x) :
    position t x+1=widthAt t*x := Nat.sub_add_cancel (Nat.mul_pos (width_pos _) h)

theorem record (t : ℕ) {x : ℕ} (pos : 0<x) :
    (ways (position t x) (limit t):R) = (2:R)^(t+1)*(x:R)*sound t x := by
  have h := Nat.two_pow_pos t
  have size : 2*(2^t-1)+1=limit t := by rw [limit,widthAt,Nat.pow_succ'];omega
  have e : 2^(t+1)∣position t x+1 := by rw [positive_position _ pos];exact dvd_mul_right _ _
  have read := meter_count (position t x) (t+1) (2^t-1) e (by rw [Nat.pow_succ'];omega)
  rw [size,positive_position _ pos,Nat.sub_add_cancel h,widthAt,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at read
  simpa only [meter,sound,highWave,wave,mul_zero,zero_add] using read

theorem two_control (t : ℕ) (pos : 0<t) :
    (2:R)^(2*t+1) ∣ sound t 2 := by
  have h := record t (by decide : 0<2)
  rw [position_eq,(odd_half (limit t)).1,Nat.cast_ofNat,Nat.cast_pow,Nat.cast_ofNat,←pow_succ] at h
  apply (mul_dvd_mul_iff_left (pow_ne_zero (t+1+1) two_ne)).mp
  rw [←h,←pow_add]
  apply pow_dvd_pow
  have := limit_large t pos
  omega

theorem calibrated (t : ℕ) (pos : 0<t) :
    ∀ x y : ℕ, Even (x+y) → ∃ z : R, One z ∧
      sound t x-sound t y=(2:R)^(2*t-1)*((x:R)-y)*z := by
  obtain ⟨f,_,law⟩ := wave_response (t+1) t le_rfl
  obtain ⟨g,_,test⟩ := law 2 0 (Or.inr (by decide))
  have link := test 0
  obtain ⟨h,_,odd,base⟩ := harmonic_normal t
  obtain ⟨a,eq⟩ := two_control t pos
  have value : highWave (t+1) t 2 0 = (2:R)^(2*t+1)*a := eq
  rw [value,start_wave,base,Nat.cast_zero,sub_zero,Nat.cast_ofNat,←pow_succ,
    show t+1+t-2+1=2*t by omega,pow_succ (2:R) (2*t)] at link
  have paid : 2*a-h 0=f 0+2*g 0 := by
    apply mul_left_cancel₀ (pow_ne_zero (2*t) two_ne)
    rwa [mul_sub,←mul_assoc]
  obtain ⟨d,hd⟩ := odd 0
  intro x y par
  obtain ⟨q,_,out⟩ := law x y (Or.inr par)
  refine ⟨f 0+2*q 0,⟨a-g 0+q 0-d-1,?_⟩,?_⟩
  · linear_combination -paid-hd
  · rw [show 2*t-1=t+1+t-2 by omega];exact out _

end Window.Block
