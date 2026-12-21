import PaceGap

/- A rate-only reader with q equal bins. The rate 1 belongs to
   the last bin. Compare adjacent displays, without access to
   the old count and date separately. -/
namespace RateBins
open Pace
variable {t q r f : ℕ}

def bin (q r f : ℕ) := min (q-1) (q*f/r)
def resolves (t q : ℕ) :=
  0<q ∧ ∀ r f, armed t r f → bin q r f≠bin q (t+1) (f+1)

/-- On ordinary bins, an alias forces both products to lie in
    a band narrower than one full unit. -/
theorem narrow (x y a b : ℕ) (pa : 0<a) (pb : 0<b) (eq : x/a=y/b) :
    x*b<y*a+a*b := by
  have p := Nat.mul_lt_mul_of_pos_right (Nat.lt_mul_div_succ x pa) pb
  rw [eq] at p
  have u := Nat.mul_le_mul_right a (Nat.mul_div_le y b)
  nlinarith

theorem separation (a : armed t r f) (size : t+1<q)
    (e : bin q r f=bin q (t+1) (f+1)) :
    q*(f*(t+1)) < q*((f+1)*r)+r*(t+1) ∧
    q*((f+1)*r) < q*(f*(t+1))+r*(t+1) := by
  obtain ⟨u,v,l,b⟩ := a
  have c : q*(f+1)/(t+1)<q-1 := by
    rw [Nat.div_lt_iff_lt_mul (by omega),Nat.sub_mul,one_mul]
    have g := Nat.mul_le_mul_left q (show f+1≤t by omega)
    rw [Nat.mul_succ q t]
    omega
  rw [bin,bin,min_eq_right c.le] at e
  have z : q*f/r=q*(f+1)/(t+1) := by
    by_cases left : q-1≤q*f/r
    · rw [min_eq_left left] at e
      omega
    rwa [min_eq_right (by omega : q*f/r≤q-1)] at e
  constructor
  · simpa only [mul_assoc] using narrow _ _ _ _ (by omega) (by omega) z
  simpa only [mul_assoc,Nat.mul_comm (t+1) r] using narrow _ _ _ _ (by omega) (by omega) z.symm

/-- Beyond the last bad square, the closest two readings straddle
    the boundary q-t even before the general gap estimate applies. -/
theorem straddle (l : 2≤t) (hi : t*t<q) (u : q≤t*(t+1)) :
    q*(t-1)/t < q*t/(t+1) := by
  have p : t≤q := by nlinarith
  apply lt_of_lt_of_le (b:=q-t)
  · rw [Nat.div_lt_iff_lt_mul (by omega),Nat.mul_sub,Nat.sub_mul,mul_one]
    have h := Nat.le_mul_of_pos_right q (show 0<t by omega)
    omega
  rw [Nat.le_div_iff_mul_le (by omega),Nat.sub_mul,Nat.mul_succ]
  omega

theorem enough (v : visible t) (l : 2≤t) (hi : t*t<q) : resolves t q := by
  have size : t+1<q := by nlinarith
  refine ⟨by omega,?_⟩
  intro r f a e
  have d := v r f a
  obtain ⟨b,c⟩ := separation a size e
  obtain ⟨m,x,y,z⟩ := a
  have close : q<r*(t+1) := by
    rcases lt_or_gt_of_ne d with h|h
    · have := Nat.mul_le_mul_left q (show f*(t+1)+1≤(f+1)*r from h)
      rw [Nat.mul_succ] at this
      omega
    have := Nat.mul_le_mul_left q (show (f+1)*r+1≤f*(t+1) from h)
    rw [Nat.mul_succ] at this
    omega
  have eq : r=t := by nlinarith
  subst r
  have pen : f=t-1 := by
    by_contra ne
    have h : f+2≤t := by omega
    have g : f*(t+1)+2≤(f+1)*t := by nlinarith
    have a := Nat.mul_le_mul_left q g
    rw [Nat.mul_add] at a
    nlinarith
  subst f
  rw [Nat.sub_add_cancel (by omega : 1≤t),bin,bin] at e
  have lo : q*t/(t+1)<q-1 := by
    rw [Nat.div_lt_iff_lt_mul (by omega),Nat.sub_mul,one_mul,Nat.mul_succ]
    omega
  have u := straddle l hi close.le
  rw [min_eq_right (by omega : q*(t-1)/t≤q-1),min_eq_right lo.le] at e
  omega

theorem last_bad (l : 2≤t) : ¬resolves t (t*t) := by
  intro h
  have m := h.2 t (t-1) (PaceGap.attained l).1
  rw [Nat.sub_add_cancel (by omega : 1≤t),bin,bin] at m
  have a : t*t*(t-1)/t=t*(t-1) := by
    rw [Nat.mul_assoc,Nat.mul_div_cancel_left _ (by omega)]
  have b : t*t*t/(t+1)=t*(t-1) := by
    apply Nat.div_eq_of_lt_le <;> rw [Nat.mul_sub,Nat.mul_one] <;>
      have e : t≤t*t := by nlinarith
    · rw [Nat.sub_mul]
      exact Nat.sub_le_iff_le_add.mpr (by nlinarith)
    rw [Nat.add_mul,Nat.sub_mul]
    have g : t*(t+1)≤t*t*(t+1) := Nat.mul_le_mul_right _ e
    rw [Nat.mul_succ (t*t) t,Nat.mul_succ t t]
    omega
  exact m (by rw [a,b])

end RateBins
