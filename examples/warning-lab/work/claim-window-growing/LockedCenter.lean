import Fourth
namespace Window.Growing
open Window.K Window.Turn

variable {k m n d L H b c g : ℕ} {x y e : ℤ}

theorem earlier_impossible (hk : 0<k) (px : 0≤x)
    (h : 2*|x^k-e| < x^(k-1)) (t : 2*|y^k-e|<y^(k-1)) (lt : x<y) : False := by
  have a := power_step hk px lt
  have b := pow_le_pow_left₀ px lt.le (k-1)
  have c := le_abs_self (y^k-e)
  have d := neg_le_abs (x^k-e)
  omega

theorem unique_center (hk : 0<k) (px : 0≤x) (py : 0≤y)
    (h : 2*|x^k-e| < x^(k-1)) (t : 2*|y^k-e|<y^(k-1)) : x=y := by
  rcases lt_trichotomy x y with l|u|l
  · exact (earlier_impossible hk px h t l).elim
  · exact u
  · exact (earlier_impossible hk py t h l).elim

theorem scale_error {q : ℤ} (hk : 0<k) (hq : 0<q)
    (v : 2*q*|x^k-e| < x^(k-1)) :
    2*|(q*x)^k-q^k*e| < (q*x)^(k-1) := by
  have g := mul_lt_mul_of_pos_left v (pow_pos hq (k-1))
  rw [mul_pow,←mul_sub,abs_mul,abs_of_pos (pow_pos hq k),mul_pow]
  rw [show q^k=q^(k-1)*q from by rw [←pow_succ,Nat.sub_add_cancel hk]]
  linarith only [g]

theorem center_pos (a : Front k L n b) : 0<shift k n := by
  have h := a.beyond
  unfold shift
  omega

theorem locked (hk : 2≤k) (a : Front k L n b) (z : Front k H m c)
    (late : beginAt k g≤b/k)
    (left : askHigh k g b≤L) (right : askHigh k g c≤H)
    (pair : c=b+k*g) :
    shift k m = 2^g*shift k n := by
  have later : beginAt k g≤c/k := late.trans (Nat.div_le_div_right (by omega))
  have dx := half_unit hk a late left
  have dy := half_unit hk z later right
  have p : 0<(2:ℤ)^g := by positivity
  have low := scale_error (by omega : 0<k) p dx
  have e : ((2:ℤ)^g)^k*(Window.Turn.norm k*2^b) = Window.Turn.norm k*2^c := by
    rw [pair,pow_add,Nat.mul_comm k g,pow_mul]
    ring
  rw [e] at low
  have h := mul_le_mul_of_nonneg_right (by omega : 2≤2*(2:ℤ)^g)
    (abs_nonneg (shift k m^k-Window.Turn.norm k*2^c))
  exact unique_center (by omega : 0<k) (center_pos z).le (mul_pos p (center_pos a)).le
    (h.trans_lt dy) low

theorem one_candidate (hk : 2≤k) (a : Front k L n b) (z : Front k H m b)
    (late : beginAt k 0≤b/k)
    (left : askHigh k 0 b≤L) (right : askHigh k 0 b≤H) : n=m := by
  have e := locked hk a z late left right (by simp)
  rw [pow_zero,one_mul,shift,shift] at e
  omega

end Window.Growing
