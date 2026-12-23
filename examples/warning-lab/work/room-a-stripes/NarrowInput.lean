import SmallSlope

noncomputable section
namespace Stripes.Stride
open Finset Slide

variable {R L w v u d x y z : ℕ} {s : Finset ℕ} {f : ℕ → ℕ} {q r c A B : ℤ}

/-- A cluster of multipliers can lie far from zero. The short
    distances inside the cluster control the cross product. -/
def Narrow (s : Finset ℕ) (w : ℕ) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, ((x:ℤ)-y).natAbs ≤ 2^w

theorem cross_small (close : Narrow s w) (hi : ∀ t ∈ s, f t ≤ 2^R)
    (hx : x ∈ s) (hy : y ∈ s) (hz : z ∈ s) :
    (cross f x y z).natAbs < 2^(R+w+2) := by
  have one {t j : ℕ} (ht : t ∈ s) (hj : j ∈ s) :
      (((f t:ℤ)-f y)*((j:ℤ)-y)).natAbs ≤ 2^(R+w) := by
    rw [Int.natAbs_mul,pow_add]
    exact Nat.mul_le_mul (by have := hi t ht;have := hi y hy;omega) (close j hj y hy)
  unfold cross
  apply (Int.natAbs_sub_le _ _).trans_lt
  have := one hx hz
  have := one hz hx
  have pos := Nat.two_pow_pos (R+w)
  rw [pow_add _ (R+w) 2]
  omega

theorem gain (original : Line s f R L 0 q r c) (close : Narrow s w)
    (hx : x ∈ s) (hy : y ∈ s) (diff : x ≠ y)
    (high : (2:ℤ)^(d+w) ∣ (f x:ℤ)-f y) :
    Line s f R L d q r c := by
  refine ⟨original.odd,original.short,?_,original.size,original.on_line⟩
  have under : ¬(2:ℤ)^(w+1) ∣ (x:ℤ)-y := by
    intro big
    have small := close x hx y hy
    have pos := Nat.two_pow_pos w
    have eq := small_zero big (by rw [pow_succ];omega)
    omega
  apply cancel_short under
  convert dvd_mul_of_dvd_right high q using 1
  linear_combination -(original.on_line x hx) + original.on_line y hy

theorem local_line (p : Pencil s f A B u) (small : ∀ t ∈ s, t ≤ 2^L)
    (height : ∀ t ∈ s, f t ≤ 2^R) (ord : OrderTwo v A) (room : v+(R+w+2) ≤ u)
    (close : Narrow s w) (size : L ≤ d+w)
    (near : ∀ x ∈ s, ∀ y ∈ s, (2:ℤ)^(d+w) ∣ (f x:ℤ)-f y)
    (two : 1 < s.card) : ∃ q r c, Line s f R L d q r c := by
  obtain ⟨x,hx,y,hy,diff⟩ := one_lt_card.mp two
  have agree (z : ℕ) (hz : z ∈ s) : cross f x y z=0 :=
    small_zero (ord.cancel_lower (dvd_trans (pow_dvd_pow _ room) (cross_paid p hx hy hz)))
      (cross_small close height hx hy hz)
  have first : (2:ℤ)^(0+L) ∣ (f x:ℤ)-f y :=
    dvd_trans (pow_dvd_pow _ (by omega)) (near x hx y hy)
  obtain ⟨q,r,c,base⟩ := line_of_two small height hx hy diff first agree
  exact ⟨q,r,c,gain base close hx hy diff (near _ hx _ hy)⟩

end Stripes.Stride
