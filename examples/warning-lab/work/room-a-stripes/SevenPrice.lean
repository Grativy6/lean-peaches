import SevenWalk

/- Finite polynomial arithmetic for the seventh sample. The tail below
   is a witness to divisibility. Lean checks the entire identity by ring. -/
noncomputable section
namespace Stripes.Seven
open Center Slide SquareTest
open Moments (replace_high mul_scale)

variable {m e l u : ℕ}

def line (L U : ℚ) := 15+449*U^2+L*U*(2684+35126*U^2)

def tail7 (l u : ℤ) : ℤ :=
  (-77 + 161754*u^2 + 104570640*u^4) +
  l*(-6206*u - 16207600*u^3 + 14211247680*u^5) +
  l^2*(-98 + 1284944*u^2 - 3723217344*u^4 + 699815393536*u^6) +
  l^3*(-57936*u + 380933248*u^3 - 232823786496*u^5 + 15862646009344*u^7) +
  l^4*(1120 - 18303360*u^2 + 31168404736*u^4 - 6343939255808*u^6 + 167961600000000*u^8) +
  l^5*(385344*u - 2101256192*u^3 + 1057940563456*u^5 - 78382080000000*u^7 + 671846400000000*u^9) +
  l^6*(-2240 + 71885568*u^2 - 94172513792*u^4 + 15676416000000*u^6 - 358318080000000*u^8) +
  l^7*(-1037312*u + 4721887744*u^3 - 1741824000000*u^5 + 83607552000000*u^7) +
  l^8*(1792 - 126683648*u^2 + 116121600000*u^4 - 11147673600000*u^6) +
  l^9*(1434112*u - 4644864000*u^3 + 928972800000*u^5) +
  l^10*(-512 + 103219200*u^2 - 49545216000*u^4) +
  l^11*(-983040*u + 1651507200*u^3) +
  l^12*(-31457280*u^2) +
  l^13*(262144*u)

set_option maxHeartbeats 2600000 in
theorem seventh (l u : ℕ) :
    upper (4*l*(u+l:ℚ)) (64*l*u) 7 =
    4096*l^2*(line l u+(l:ℚ)^2*(tail7 l u:ℚ)) := by
  norm_num [upper,bottom,line,tail7]
  ring

def shifted (l u : ℕ) := 201601*u+339113*l

def check (l u : ℕ) : ℕ := 449*(shifted l u)^2+15*201601^2

theorem exact_odd {v : ℕ} (odd : Odd v) : Exact (v:ℚ) 0 := by
  obtain ⟨j,rfl⟩ := odd
  simpa [denom] using odds_exact j

theorem unit_mul {v : ℕ} {x : ℚ} {h : ℤ} (odd : Odd v) :
    High ((v:ℚ)*x) h ↔ High x h := by
  rw [mul_scale (exact_odd odd),sub_zero]

theorem shift_identity (l u : ℕ) :
    (↑(449*201601^2:ℕ):ℚ)*line l u - (↑(449+35126*l*u:ℕ):ℚ)*(check l u:ℚ) =
    (l:ℚ)^2 * ((-449*(449*339113^2+35126*(u:ℤ)*
      (2*201601*339113*u+339113^2*l)):ℤ):ℚ) := by
  unfold check shifted line
  push_cast
  ring

theorem line_iff {h : ℤ} (low : Exact (l:ℚ) ((m:ℤ)-2)) (u : ℕ)
    (le : h ≤ 2*((m:ℤ)-2)) : High (line l u) h ↔ High (check l u:ℚ) h := by
  have h1 : Odd (449*201601^2:ℕ) := by decide
  have h2 : Odd (449+35126*l*u:ℕ) := by exact ⟨224+17563*l*u,by ring⟩
  rw [← unit_mul h1,← unit_mul (x:=(check l u:ℚ)) h2]
  apply replace_high
  rw [shift_identity]
  exact (low.sq.high.mul (int_high _)).of_le (by omega)

theorem upper_iff (low : Exact (l:ℚ) ((m:ℤ)-2)) (u : ℕ) (extra : e+4 ≤ m) :
    High (upper (4*l*(u+l:ℚ)) (64*l*u) 7) (3*(m:ℤ)+8+e) ↔
      High (check l u:ℚ) (↑(m+e:ℕ)) := by
  have scale : Exact (4096*(l:ℚ)^2) (2*(m:ℤ)+8) := by
    convert (exact_two 12).mul low.sq using 1
    · norm_num
    · omega
  rw [seventh,mul_scale scale,show 3*(m:ℤ)+8+e-(2*m+8)=↑(m+e:ℕ) by omega,
    ← line_iff low u (by omega)]
  apply replace_high
  rw [add_sub_cancel_left]
  exact (low.sq.high.mul (int_high _)).of_le (by omega)

end Stripes.Seven
