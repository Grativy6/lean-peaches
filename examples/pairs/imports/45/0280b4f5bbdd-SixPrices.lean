import SixBinary

namespace Six
variable {n : ℕ} {x y : ℤ}

def half (x : ℤ) := g x / 2

theorem paired (x : ℤ) : 2∣x*(x-1) := by
  by_cases u : 2∣x
  · exact dvd_mul_of_dvd_left u _
  · exact dvd_mul_of_dvd_right (show 2∣x-1 by omega) _

theorem integral (x : ℤ) : g x=2*half x := by
  have h : 2∣g x := by
    obtain ⟨u,e⟩ := paired x
    unfold g
    rw [e]
    exact ⟨4*u^3+x+2,by ring⟩
  exact (Int.mul_ediv_cancel' h).symm

theorem difference (x y : ℤ) : ∃ k, half x-half y=(x-y)*(1+2*k) := by
  obtain ⟨u,h⟩ := paired x
  obtain ⟨v,q⟩ := paired y
  refine ⟨(x+y-1)*(u^2+u*v+v^2),?_⟩
  apply mul_left_cancel₀ (show (2:ℤ)≠0 by decide)
  rw [mul_sub,←integral,←integral]
  unfold g
  rw [h,q]
  have e : (x-y)*(x+y-1)=2*u-2*v := by rw [←h,←q];ring
  linear_combination -4*(u^2+u*v+v^2)*e

theorem isometry (x y : ℤ) (n : ℕ) :
    2^n∣half x-half y ↔ 2^n∣x-y := by
  obtain ⟨u,h⟩ := difference x y
  rw [h]
  constructor
  · intro d
    have c : IsCoprime (1+2*u) 2 := ⟨1,-u,by ring⟩
    exact (show IsCoprime (1+2*u) (2^n) from c.pow_right).symm.dvd_of_dvd_mul_right d
  · exact fun e => dvd_mul_of_dvd_left e _

theorem hit_any (a : ℤ) (n : ℕ) :
    ∃ x : ℤ, 0≤x ∧ x<2^n ∧ (2^n∣half x-a) := by
  induction n with
  | zero => exact ⟨0,by decide,by decide,by simp⟩
  | succ n prev =>
    obtain ⟨v,lo,hi,q,eq⟩ := prev
    rw [pow_succ]
    by_cases even : 2∣q
    · obtain ⟨r,er⟩ := even
      refine ⟨v,lo,by omega,r,?_⟩
      rw [eq,er]
      ring
    · obtain ⟨t,s⟩ := difference (v+2^n) v
      obtain ⟨r,m⟩ : 2∣q+1 := by omega
      refine ⟨v+2^n,by omega,by omega,r+t,?_⟩
      linear_combination s+eq+(2:ℤ)^n*m

theorem two_at_a_time (n : ℕ) : ∃ u : ℤ, 0≤u ∧ u<2^n ∧ ∀ x : ℤ,
    2^(n+1)∣g x ↔ 2^n∣x-u := by
  obtain ⟨u,v,w,h⟩ := hit_any 0 n
  rw [sub_zero] at h
  refine ⟨u,v,w,fun x => ?_⟩
  rw [integral,pow_succ',mul_dvd_mul_iff_left (by decide : (2:ℤ)≠0),
    ←isometry x u n]
  exact (dvd_sub_left h).symm

end Six
