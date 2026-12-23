import Count19
namespace Window.Nineteen
open Window.PrimeBand

def width (r : ℕ) : ℤ := 361*19^r

theorem width_step (r : ℕ) : width (r+1)=19*width r := by unfold width;ring

theorem pow_error (q x : ℤ) (n : ℕ) :
    ∃ z : ℤ, (1+q*x)^n = 1+q*x*n+q^2*z := by
  induction n with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    obtain ⟨z,h⟩ := ih
    refine ⟨z*(1+q*x)+x^2*n,?_⟩
    rw [pow_succ,h]
    push_cast
    ring

theorem linear_power {a q u s : ℤ} (ok : s∣q) (h : a ≡ 1+q*u [ZMOD s*q])
    (n : ℕ) : a^n ≡ 1+q*u*n [ZMOD s*q] := by
  obtain ⟨z,e⟩ := pow_error q u n
  refine (h.pow n).trans ?_
  rw [e,Int.modEq_iff_dvd,sub_add_cancel_left]
  have g : s*q ∣ q^2*z := dvd_mul_of_dvd_left (by rw [sq];exact mul_dvd_mul ok (dvd_refl _)) _
  simpa using g

theorem period_step (r : ℕ) :
    (2:ℤ)^(342*19^r) ≡ 1+width r*3 [ZMOD 19*width r] := by
  induction r with
  | zero => decide +kernel
  | succ r ih =>
    obtain ⟨k,e⟩ := Int.modEq_iff_dvd.mp ih
    have strong : (2:ℤ)^(342*19^r) ≡ 1+width r*(3-19*k) [ZMOD 361*width r] := by
      have eq : (2:ℤ)^(342*19^r)=1+width r*(3-19*k) := by
        calc
          _ = 1+width r*3-(19*width r)*k := by rw [←e];ring
          _ = _ := by ring
      rw [eq]
    have up := linear_power (by unfold width;exact dvd_mul_right _ _) strong 19
    rw [pow_succ,←Nat.mul_assoc,pow_mul,width_step,show 19*(19*width r)=361*width r by ring]
    apply up.trans
    rw [Int.modEq_iff_dvd]
    exact ⟨k,by norm_num;ring⟩

theorem leap (r k : ℕ) :
    (2:ℤ)^(342*(19^r*k)) ≡ 1+width r*3*k [ZMOD 19*width r] := by
  rw [←Nat.mul_assoc,pow_mul]
  exact linear_power (by unfold width;exact dvd_mul_of_dvd_left (by decide) _) (period_step r) _

theorem start_unit (x : ℕ) : left (phase x)*3 ≡ 7 [ZMOD 19] := by
  have a := cycle (phase x)
  rw [phase18] at a
  exact (a.mul_right 3).trans (by decide +kernel)

theorem movement (r x k : ℕ) : left (phase (x+19^r*k)) ≡
    left (phase x)+width r*7*k [ZMOD 19*width r] := by
  rw [show phase (x+19^r*k)=phase x+342*(19^r*k) by unfold phase;ring]
  have exp : left (phase x+342*(19^r*k))=left (phase x)*2^(342*(19^r*k)) := by
    rw [left,left,pow_add,mul_assoc]
  rw [exp]
  apply ((leap r k).mul_left _).trans
  have z := (((start_unit x).mul_right' (c:=width r)).mul_right (k:ℤ)).add_left (left (phase x))
  convert z using 1 <;> ring

theorem first_new_digit (r x k : ℕ) : view (phase (x+19^r*k)) ≡
    view (phase x)+7*19^r*k [ZMOD (19:ℤ)^(r+1)] := by
  rw [←unscale,←unpack (phase342 _)]
  have e := movement r x k
  rw [unpack (phase342 x)] at e
  unfold width at e
  convert e using 1 <;> ring

end Window.Nineteen
