import GapRoom

namespace Stripes.Center
open Window.K

/-- Weight the two Pascal branches by positive numbers adding to two. -/
theorem tilt {u v : ℚ} (pos : 0 < v) (low : v < 1) (sum : u+v=2)
    (a b : ℕ) (start : 0 < a) (fits : b ≤ a) :
    (ways a b:ℚ)*v^b*u^(a-b) < 2^a := by
  have bigger : 0 < u := by linarith
  have smaller : u < 2 := by linarith
  induction a generalizing b with
  | zero => omega
  | succ a ih =>
    by_cases endAt : b=a+1
    · subst b
      rw [saturated _ _ le_rfl,Nat.cast_pow,Nat.cast_ofNat,Nat.sub_self,pow_zero,mul_one]
      exact mul_lt_of_lt_one_right (by positivity) (pow_lt_one₀ pos.le low (by omega))
    cases b with
    | zero =>
      rw [zero_limit,Nat.cast_one,pow_zero,mul_one,one_mul,Nat.sub_zero]
      exact pow_lt_pow_left₀ smaller bigger.le (by omega)
    | succ b =>
      have next := mul_lt_mul_of_pos_right (ih (b+1) (by omega) (by omega)) bigger
      have old := mul_lt_mul_of_pos_right (ih b (by omega) (by omega)) pos
      have add : ways (a+1) (b+1)=ways a (b+1)+ways a b := rfl
      rw [add,Nat.cast_add,Nat.add_sub_add_right,pow_succ v,pow_succ (2:ℚ)]
      have power : u^(a-b)=u^(a-(b+1))*u := by rw [← pow_succ,show a-(b+1)+1=a-b by omega]
      rw [pow_succ v] at next
      rw [power] at old ⊢
      linear_combination next+old+(2:ℚ)^a*sum

theorem tilt_blocks (p : ℕ) (pos : 1 ≤ p) :
    let z : ℚ := 1/(2*p)
    0 < 1-z ∧ 1-z < 1 ∧
    2 ≤ (1+z)^(2*p) ∧ 1 ≤ 2*((1+z)*(1-z))^(2*p^2) := by
  let z : ℚ := 1/(2*p)
  have ok : (1:ℚ) ≤ p := by exact_mod_cast pos
  have hi : z < 1 := (div_lt_one (by positivity : 0 < 2*(p:ℚ))).mpr (by linarith)
  have lo : 0 < z := by unfold z;positivity
  refine ⟨by change (0:ℚ)<1-z;linarith,by change 1-z < (1:ℚ);linarith,?_,?_⟩
  · have grow := one_add_mul_le_pow (by linarith : -2 ≤ z) (2*p)
    have eq : 1+((2*p:ℕ):ℚ)*z=2 := by
      unfold z
      push_cast
      field_simp
      ring
    rw [eq] at grow
    exact grow
  · have lower := one_add_mul_le_pow (by nlinarith : -2 ≤ -(z^2)) (2*p^2)
    have eq : 1+((2*p^2:ℕ):ℚ)* -(z^2)=1/2 := by
      unfold z
      push_cast
      field_simp
      ring
    rw [eq,show 1+ -(z^2)=(1+z)*(1-z) by ring] at lower
    change 1 ≤ 2*((1+z)*(1-z))^(2*p^2)
    linarith

theorem tilted_bound {a b s p g m n : ℕ} (row : a=b+(b+s)+1) (pos : 1 ≤ p)
    (short : 2*p*m ≤ s+1) (long : b ≤ 2*p^2*n) (paid : a+n ≤ g+m) :
    ¬ 2^g ∣ ways a b := by
  intro dv
  let z : ℚ := 1/(2*p)
  let u := 1+z
  let v := 1-z
  have sum : u+v=2 := by unfold u v;ring
  have up : 1 ≤ u := by unfold u z; exact le_add_of_nonneg_right (by positivity)
  obtain ⟨p0,p1,p2,p3⟩ := tilt_blocks p pos
  have V : 0 < v := p0
  have vl : v < 1 := p1
  have first : (2:ℚ)^m ≤ u^(s+1) := by
    apply le_trans (pow_le_pow_left₀ (by norm_num) (show (2:ℚ) ≤ u^(2*p) from p2) m)
    rw [← pow_mul]
    exact pow_le_pow_right₀ up short
  have second : 1 ≤ (2:ℚ)^n*(u*v)^b := by
    have limit : u*v ≤ 1 := by unfold u v; nlinarith
    have below : 0 ≤ u*v := mul_nonneg (by linarith) V.le
    have h := pow_le_pow_left₀ (by norm_num : (0:ℚ) ≤ 1)
      (show 1 ≤ 2*(u*v)^(2*p^2) from p3) n
    rw [one_pow,mul_pow,← pow_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one below limit long) (by positivity))
  have least : (2:ℚ)^g ≤ ways a b := by exact_mod_cast Nat.le_of_dvd (positive a b) dv
  have total := tilt V vl sum a b (by omega) (by omega)
  have eq : a-b=b+(s+1) := by omega
  rw [eq,pow_add] at total
  apply (not_le.mpr (mul_lt_mul_of_pos_left total (by positivity : (0:ℚ)<2^n)))
  calc
    (2:ℚ)^n*2^a = 2^(a+n) := by rw [pow_add,mul_comm]
    _ ≤ 2^(g+m) := pow_le_pow_right₀ (by norm_num) paid
    _ ≤ (2^n*(u*v)^b)*((ways a b:ℚ)*u^(s+1)) := by
      rw [pow_add]
      conv_lhs => rw [← one_mul ((2:ℚ)^g * 2^m)]
      exact mul_le_mul second (mul_le_mul least first (by positivity)
        (by positivity)) (by positivity) (by linarith)
    _ = _ := by rw [mul_pow];ring

end Stripes.Center
