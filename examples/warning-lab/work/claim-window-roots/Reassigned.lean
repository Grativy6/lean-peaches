import SmallerBills
import Certified
noncomputable section
namespace Window.Roots
open Window.K Window.Settling Window.Warning Window.Slots Window.FiniteHits Polynomial Finset

-- The earlier split at v = 4ku is unchanged. The weighted coefficient
-- construction replaces the two input lists in each range.
theorem earlier_pair {k x y : ℕ} {T : Type} [CommRing T] [IsDomain T] [CharZero T]
    {R : Finset T} (hk : 16≤k) (full : R.card=k) (zeros : Zeros (cleared k) R)
    (hx : Extra x k) (hy : Extra y k) (big : bound k≤x.log2)
    (near : (2:ℤ)^((k-1)*x.log2) ∣ (y:ℤ)-x)
    (lower : (k-1)*x.log2 ≤ y.log2) : False := by
  have pk : 0<k := by omega
  have px : 0<x := by have := (power_iff _ _).mp hx;omega
  by_cases split : y.log2 < 4*k*x.log2
  · obtain ⟨A,B,p,q,ne,diag⟩ := tight_short pk
    obtain ⟨j,le,win⟩ := short_survivor (y:=y) hk zeros full diag ne p q big
    obtain ⟨left,right⟩ := near_bill hk big lower split
    exact test_value p q diag px hy near win left
      (right.trans (Nat.mul_le_mul_left _ (by omega)))
  · have pu : 0<x.log2 := by
      have t := (max_le_iff.mp big).1
      unfold threshold at t
      omega
    obtain ⟨t,gt,high,lo,up⟩ := wide_scale hk pu (le_of_not_gt split)
    have pt : 0<t := by omega
    obtain ⟨A,B,p,q,ne,diag⟩ := tight_long pk pt
    have small : (16*k+1)*t < (R.card-1)*(32*t) := by
      rw [full,←Nat.mul_assoc]
      exact Nat.mul_lt_mul_of_pos_right (by omega) pt
    have room : 2*((16*k+1)*t) < R.card*(32*t-1)+(2*t+k+1) := by
      rw [full]
      exact (scale_room (by omega : 3≤k) pt).2
    obtain ⟨j,le,win⟩ := witness zeros (by omega) diag ne p.deg q.deg small room
      x y (nonzero_row k x)
    obtain ⟨left,right⟩ := far_bill hk big pt lo up
    exact test_value p q diag px hy near win left
      (right.trans (Nat.mul_le_mul_left _ (by omega)))

theorem earlier_suffix {k x y : ℕ} (hk : 16≤k)
    (hx : Extra x k) (hy : Extra y k) (big : bound k≤x.log2)
    (xy : x<y) (e : x ≡ y [MOD 2^depth k]) : False := by
  have two : 2≤k := by omega
  have h := (max_le_iff.mp big).1
  obtain ⟨R,c,z⟩ := earned_roots two hx h
  exact earlier_pair hk c z hx hy big (extend two xy.le hx hy h e)
    (farther two xy hx hy h e)

theorem early_injection {k : ℕ} (hk : 16≤k) (s : Finset ℕ)
    (h : ∀ n∈s, bound k≤n.log2 ∧ Extra n k) : s.card ≤ (places k).card :=
  inject_at (by omega : 2≤k) (le_max_left _ _) (earlier_suffix hk) s h

theorem early_bound {k B r : ℕ} (hk : 16≤k) (cert : Certificate k B r)
    (s : Finset ℕ) (hits : ∀ n∈s, bound k≤n.log2 ∧ Extra n k) : s.card ≤ r :=
  (early_injection hk s hits).trans_eq (cert.equal (by omega))

theorem whole_list {k B r : ℕ} (hk : 16≤k) (cert : Certificate k B r)
    (small : ∀ n, n<2^bound k → Extra n k → n=2*k+1)
    (s : Finset ℕ) (hits : ∀ n∈s, Extra n k) : s.card ≤ r+1 := by
  have tail : (s.erase (2*k+1)).card ≤ r := by
    apply early_bound hk cert
    intro n hn
    obtain ⟨ne,mem⟩ := mem_erase.mp hn
    have h := hits _ mem
    have lo := (power_iff _ _).mp h
    exact ⟨(Nat.le_log2 (by omega : n≠0)).mpr (le_of_not_gt fun lt => ne (small n lt h)),h⟩
  by_cases same : 2*k+1∈s
  · rw [card_erase_of_mem same] at tail
    omega
  · rw [erase_eq_of_notMem same] at tail
    omega

end Window.Roots
