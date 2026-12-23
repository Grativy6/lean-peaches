import OldSlots

noncomputable section
namespace Stripes.Mass
open Finset Polynomial Center Moments Slide Phase Window.Settling

variable {b m l R J H e z n i u h d p t a y : ℕ}

theorem positive (price : old b p a) (big : 1 ≤ p) : 0 < b := by
  by_contra! low
  have := old_of_le price big
  simp [old,Nat.eq_zero_of_le_zero low,cleared] at this

theorem around_final (odd : Odd b) (price : old b p a) (room : d+horizon b ≤ p)
    (last : key b a=finalWord b) : 2^d ∣ a+1 := by
  let y := 2^p-1
  have sum : y+1=2^p := Nat.sub_add_cancel (Nat.two_pow_pos p)
  have root : old b p y := by
    have dv : (2:ℤ)^p ∣ (y:ℤ)-(-1) := by
      rw [sub_neg_eq_add]
      exact_mod_cast dvd_of_eq sum.symm
    have := dvd_trans dv (sub_dvd_eval_sub _ _ (cleared b))
    rwa [minus_identity odd,sub_zero] at this
  have same : a%2^horizon b=y%2^horizon b := by
    rw [← show key b a=a%2^horizon b from rfl,last,finalWord]
    have rem : y+1 ≡ 0 [MOD 2^horizon b] :=
      Nat.modEq_zero_iff_dvd.mpr (by rw [sum];exact pow_dvd_pow _ (by omega))
    have eq : 2^horizon b-1+1 ≡ 0 [MOD 2^horizon b] := by
      rw [Nat.sub_add_cancel (Nat.two_pow_pos _)]
      exact Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)
    have live := Nat.two_pow_pos (horizon b)
    have match0 := Nat.ModEq.add_right_cancel' 1 (eq.trans rem.symm)
    exact (Nat.mod_eq_of_lt (by omega : 2^horizon b-1 < 2^horizon b)).symm.trans match0
  have pos : 0 < b := by obtain ⟨k,eq⟩ := odd;omega
  have near := approach pos price root same room
  have final : (2:ℤ)^d ∣ (y:ℤ)+1 := by
    exact_mod_cast (by rw [sum];exact pow_dvd_pow _ (by omega) : 2^d ∣ y+1)
  have result := dvd_add near final
  rw [← add_assoc,sub_add_cancel] at result
  exact_mod_cast result

theorem belongs (budget : Budget b m l R J H e z n)
    (cut : Depth b m l R H e z p d u)
    (g : Reading b m R J H a t) (safe : Clear a J e) : key b a ∈ slots b := by
  have price := old_root budget.start g safe cut.takes cut.costs
  have large : horizon b*b < p := by
    have := cut.classes
    rw [add_mul,one_mul,mul_comm b] at this
    omega
  have member := detected _ price large
  unfold slots
  split
  · rename_i odd
    refine mem_erase.mpr ⟨?_,member⟩
    intro last
    have near := around_final odd price cut.brings last
    have paid := dvd_trans (pow_dvd_pow 2 (by have := cut.near;omega : e+z ≤ d)) near
    have add : 2^(e+z) ∣ 2^m*t := dvd_mul_of_dvd_left (pow_dvd_pow _ budget.deep) _
    have even : 2 ∣ 2^m*t := dvd_trans (dvd_pow_self _ (by have := budget.positive;omega)) add
    have parity : Odd (row b m t) := by
      rw [Nat.odd_iff,row]
      rw [Nat.odd_iff] at odd
      omega
    exact negative_exclusion budget.start g.above g.inside parity g.top budget.tail budget.narrow
      (Nat.le_add_right _ _) budget.old budget.last (by simpa [row] using add) paid g.hit
  · exact member

/-- Two readings for the same multiplier in a common old class
    agree to more bits than their entire ordinary address length. -/
theorem separate (budget : Budget b m l R J H e z n)
    (cut : Depth b m l R H e z p d u)
    (x : Reading b m R J H a t) (w : Reading b m R J H y t)
    (left : Clear a J e) (right : Clear y J e) (same : key b a=key b y) : a=y := by
  have la := old_root budget.start x left cut.takes cut.costs
  have ly := old_root budget.start w right cut.takes cut.costs
  have pos := positive la (by have := cut.classes;omega)
  have close := approach pos la ly same cut.brings
  have wide : d ≤ m := by have := cut.brings;have := cut.costs;omega
  have first := tangent budget.start x left right close wide cut.first cut.second
  have second := tangent budget.start w right right
    (by simp : (2:ℤ)^d ∣ (y:ℤ)-y) wide cut.first cut.second
  have high : (2:ℤ)^u ∣ (cleared b).derivative.eval (y:ℤ)*((a:ℤ)-y) := by
    rw [← high_int]
    convert first.sub second using 1
    push_cast
    ring
  obtain ⟨v,small,order⟩ := derivative_cap pos (old_of_le ly (by have := cut.brings;omega))
  have bound : ((a:ℤ)-y).natAbs < 2^R := by
    have := x.inside.trans_lt x.top
    have := w.inside.trans_lt w.top
    omega
  have zero := small_zero (order.cancel_lower (dvd_trans
    (pow_dvd_pow _ (by have := cut.width;omega : v+R ≤ u)) high)) bound
  omega

end Stripes.Mass
