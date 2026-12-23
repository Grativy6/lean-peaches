import LeadingZeros

/- Telescope the inverse-square sum after clearing its odd
   denominators. The thirty-degree difference identity gives all
   precisions through 29 without building large dyadic blocks. -/
noncomputable section
namespace Stripes.Group3
open Center Slide Seven SquareTest Finset
open Moments (high_int)

variable {m h n t d : ℕ}

def avgTail (y : ℤ) :=
    94651630161864792473600 +
    20742880404351786449340*y -
    311391385239685269815296*y^2 -
    40944806513397053226960*y^3 +
    409774655890809002393600*y^4 +
    38486582128167669312960*y^5 -
    288879603368365052133376*y^6 -
    21102644598021107447040*y^7 +
    126716861282832487546880*y^8 +
    7573648355335666007040*y^9 -
    37898447181479271202816*y^10 -
    1916660012846422609920*y^11 +
    8220809462458351616000*y^12 +
    360333627382622699520*y^13 -
    1352329090631137755136*y^14 -
    52308598030336327680*y^15 +
    174501165277883924480*y^16 +
    6042546453341798400*y^17 -
    18142138679475306496*y^18 -
    569659536530472960*y^19 +
    1554871190143631360*y^20 +
    45010315955404800*y^21 -
    112619174987038720*y^22 -
    3125244579545088*y^23 +
    7222760602337280*y^24 +
    301955998023680*y^25 -
    644889339494400*y^26 +
    124947309527040*y^27 -
    8061116743680*y^28

def primitive (x : ℕ) : ℚ :=
  (x:ℚ)^2*(avgTail x:ℚ)-3152539758061934011397*x

def err (x : ℕ) : ℚ :=
  2*(x:ℚ)^30*(31+60*x)*(1/denom x*(1/denom x))

set_option maxHeartbeats 1500000 in
theorem primitive_step (j : ℕ) :
    15015*(1/denom j^2) - (primitive (j+1)-primitive j) = 15015*2^29*err j := by
  have ne := (odds_exact j).ne
  unfold err
  field_simp
  unfold denom primitive avgTail
  push_cast
  ring

theorem smooth_power : Smooth fun j => 2*(j:ℚ)^30 := by
  constructor
  · intro j
    convert nat_high (2*j^30) using 1
    push_cast
    ring
  intro q d div j
  have add : (j:ℤ) ≡ ((d+j:ℕ):ℤ) [ZMOD (2:ℤ)^q] := by
    rw [Int.modEq_iff_dvd,Nat.cast_add,add_sub_cancel_right]
    exact_mod_cast div
  have pow := (Int.modEq_iff_dvd.mp (add.pow 30))
  have high := ((exact_two 1).high.mul (high_int.mpr pow))
  convert high.of_le (by omega : (q:ℤ)+1 ≤ ↑(1:ℕ)+q) using 1
  push_cast
  ring

theorem smooth_affine : Smooth fun j => (31:ℚ)+60*j := by
  constructor
  · intro j
    convert nat_high (31+60*j) using 1
    push_cast
    ring
  intro q d div j
  have h := ((exact_two 1).high.mul (power_div div)).mul (nat_high 30)
  convert h.of_le (by omega : (q:ℤ)+1 ≤ ↑(1:ℕ)+q+0) using 1
  push_cast
  ring

theorem sum_error (cost : 2^m ∣ n) :
    High (15015*inverses n-primitive n) ((m:ℤ)+29) := by
  have inv : Smooth fun j => 1/denom j := by simpa using smooth_first 0
  have s : High (∑ j ∈ range n,err j) m :=
    ((smooth_power.mul smooth_affine).mul (inv.mul inv)).summed cost
  have h := ((nat_high 15015).mul (exact_two 29).high).mul s
  have init : primitive 0=0 := by simp [primitive]
  rw [inverses,mul_sum,← sub_zero (primitive n),← init,← sum_range_sub,← sum_sub_distrib]
  convert h.of_le (by omega : (m:ℤ)+29 ≤ 0+↑(29:ℕ)+m) using 1
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by simpa using primitive_step j

theorem precise_average (cost : 2^m ∣ n) (low : h ≤ m) (depth : h ≤ 29) :
    High (inverses n-302285453*(n:ℚ)) ((m:ℤ)+h) := by
  have hit := power_div cost
  have first := (hit.mul hit).mul (int_high (avgTail n))
  have second := (power_div (by decide : 2^29 ∣ (3152539758061934011397+15015*302285453:ℕ))).mul hit
  have t := (first.of_le (by omega : (m:ℤ)+h ≤ m+m+0)).sub (second.of_le (by omega))
  rw [← unit_mul (by decide : Odd (15015:ℕ))]
  convert ((sum_error cost).of_le (by omega : (m:ℤ)+h ≤ m+29)).add t using 1
  unfold primitive
  push_cast
  ring

theorem precise_odds (cost : 2^m ∣ n) (low : h ≤ m) (depth : h ≤ 29) :
    High (odds n+302285453*(n:ℚ)^2) (2*(m:ℤ)+h) := by
  have old : Smooth fun j => 1/denom j := by simpa using smooth_first 0
  have move := ((smooth_pair n).mul old).summed cost
  have step := ((exact_two 1).high.mul (power_div cost)).mul move
  have eq : High ((∑ j ∈ range n, 1/pair n j)+inverses n) ((m:ℤ)+h) := by
    convert step.of_le (by omega : (m:ℤ)+h ≤ ↑(1:ℕ)+m+m) using 1
    rw [inverses,← sum_add_distrib,mul_sum]
    apply sum_congr rfl
    intro j _
    have first := (odds_exact j).ne
    have last := (other_exact n j).ne
    rw [pair]
    field_simp
    ring
  have reduced := eq.sub (precise_average cost low depth)
  rw [odds_pair]
  convert ((power_div cost).mul reduced).of_le (by omega :
    2*(m:ℤ)+h ≤ m+(m+h)) using 1
  ring

end Stripes.Group3
