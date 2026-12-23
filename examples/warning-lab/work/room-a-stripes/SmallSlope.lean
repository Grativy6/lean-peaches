import ManyValues

noncomputable section
namespace Stripes.Slide
open Finset

variable {s : Finset ℕ} {f : ℕ → ℕ} {R l u v : ℕ} {A B : ℤ}

/-- One common congruence for all secants. -/
def Pencil (s : Finset ℕ) (f : ℕ → ℕ) (A B : ℤ) (u : ℕ) :=
  ∀ x ∈ s, ∀ y ∈ s,
    (2:ℤ)^u ∣ A*((f x:ℤ)-f y)-B*((x:ℤ)-y)

def cross (f : ℕ → ℕ) (x y z : ℕ) : ℤ :=
  ((f x:ℤ)-f y)*((z:ℤ)-y)-((f z:ℤ)-f y)*((x:ℤ)-y)

theorem cross_paid (p : Pencil s f A B u) {x y z : ℕ}
    (hx : x ∈ s) (hy : y ∈ s) (hz : z ∈ s) :
    (2:ℤ)^u ∣ A*cross f x y z := by
  have first := dvd_mul_of_dvd_left (p x hx y hy) ((z:ℤ)-y)
  have last := dvd_mul_of_dvd_left (p z hz y hy) ((x:ℤ)-y)
  convert dvd_sub first last using 1
  unfold cross
  ring

theorem cross_bound (small : ∀ i ∈ s, i ≤ 2^l) (height : ∀ i ∈ s, f i ≤ 2^R)
    {x y z : ℕ} (hx : x ∈ s) (hy : y ∈ s) (hz : z ∈ s) :
    (cross f x y z).natAbs < 2^(R+l+2) := by
  have one {i j : ℕ} (hi : i ∈ s) (hj : j ∈ s) :
      (((f i:ℤ)-f y)*((j:ℤ)-y)).natAbs ≤ 2^(R+l) := by
    rw [Int.natAbs_mul,pow_add]
    exact Nat.mul_le_mul (by have := height i hi;have := height y hy;omega)
      (by have := small j hj;have := small y hy;omega)
  unfold cross
  exact (Int.natAbs_sub_le _ _).trans_lt (by
    have := one hx hz
    have := one hz hx
    have pos := Nat.two_pow_pos (R+l)
    rw [pow_add _ (R+l) 2]
    omega)

theorem collinear (p : Pencil s f A B u) (small : ∀ i ∈ s, i ≤ 2^l)
    (height : ∀ i ∈ s, f i ≤ 2^R) (ord : OrderTwo v A) (room : v+(R+l+2) ≤ u)
    {x y z : ℕ} (hx : x ∈ s) (hy : y ∈ s) (hz : z ∈ s) :
    cross f x y z=0 := by
  apply small_zero _ (cross_bound small height hx hy hz)
  exact ord.cancel_lower (dvd_trans (pow_dvd_pow _ room) (cross_paid p hx hy hz))

/-- After cancelling the power of two in the denominator of a
    secant, the same small rational line contains every sample. -/
structure Line (s : Finset ℕ) (f : ℕ → ℕ) (R l w : ℕ) (q r b : ℤ) : Prop where
  odd : ¬ 2 ∣ q
  short : q.natAbs ≤ 2^l
  steep : (2:ℤ)^w ∣ r
  size : b.natAbs ≤ 2^(R+l+1)
  on_line : ∀ t ∈ s, q*(f t:ℤ)=b+r*t

theorem line_of_two (small : ∀ i ∈ s, i ≤ 2^l) (height : ∀ i ∈ s, f i ≤ 2^R)
    {w x y : ℕ} (hx : x ∈ s) (hy : y ∈ s) (diff : x ≠ y)
    (close : (2:ℤ)^(w+l) ∣ (f x:ℤ)-f y)
    (agree : ∀ z ∈ s, cross f x y z=0) :
    ∃ q r b, Line s f R l w q r b := by
  obtain ⟨g,two⟩ := OrderTwo.exists_of_ne (show (x:ℤ)-y ≠ 0 by omega)
  have limited : g ≤ l := by
    by_contra! big
    exact short_inputs small x hx y hy diff (dvd_trans (pow_dvd_pow _ big) two.lower)
  obtain ⟨q,eq,odd⟩ := two.factors
  have dv := dvd_trans (pow_dvd_pow (2:ℤ) (show g ≤ w+l by omega)) close
  obtain ⟨r,slope⟩ := dv
  have unit : (2:ℤ)^g ≠ 0 := by positivity
  have qle : q.natAbs ≤ 2^l := by
    have bound : ((x:ℤ)-y).natAbs ≤ 2^l := by have := small x hx;have := small y hy;omega
    rw [eq,Int.natAbs_mul] at bound
    exact le_trans (Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr unit)) bound
  have rle : r.natAbs ≤ 2^R := by
    have bound : ((f x:ℤ)-f y).natAbs ≤ 2^R := by
      have := height x hx;have := height y hy;omega
    rw [slope,Int.natAbs_mul] at bound
    exact le_trans (Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr unit)) bound
  refine ⟨q,r,q*f y-r*y,odd,qle,?_,?_,?_⟩
  · rw [slope] at close
    exact (OrderTwo.pow g).cancel_lower (dvd_trans (pow_dvd_pow _ (by omega)) close)
  · apply (Int.natAbs_sub_le _ _).trans
    simp only [Int.natAbs_mul,Int.natAbs_natCast]
    rw [pow_succ,pow_add,mul_two]
    apply Nat.add_le_add
    · rw [mul_comm]
      exact Nat.mul_le_mul (height y hy) qle
    · exact Nat.mul_le_mul rle (small y hy)
  · intro t ht
    have same := agree t ht
    rw [cross,eq,slope] at same
    apply mul_left_cancel₀ unit
    linear_combination -same

theorem recover (p : Pencil s f A B u) (small : ∀ i ∈ s, i ≤ 2^l)
    (height : ∀ i ∈ s, f i ≤ 2^R) (ord : OrderTwo v A) (room : v+(R+l+2) ≤ u)
    {w : ℕ} (near : ∀ x ∈ s, ∀ y ∈ s, (2:ℤ)^(w+l) ∣ (f x:ℤ)-f y)
    (two : 1 < s.card) : ∃ q r b, Line s f R l w q r b := by
  obtain ⟨x,hx,y,hy,diff⟩ := one_lt_card.mp two
  exact line_of_two small height hx hy diff (near x hx y hy)
    (fun _ member => collinear p small height ord room hx hy member)

end Stripes.Slide
