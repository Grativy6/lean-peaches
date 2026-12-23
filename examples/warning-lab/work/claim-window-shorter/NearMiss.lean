import SameSlot
noncomputable section
namespace Window.Shorter
open Window.Roots Window.FiniteHits Window.Settling Window.Warning Window.K
open Window.Derivative Window.Missing Finset

variable {k n x y a b d : ℕ} {z : D}

def rare (k n : ℕ) : Prop :=
  start k≤n.log2 ∧ ∃ d, 31*(k*n.log2) ≤ 32*d ∧ 2^d ∣ ways n k

-- Only a divisibility condition, even on nonsaturated rows.
def request (k n : ℕ) := (31*(k*n.log2)+31)/32

theorem ask (k n : ℕ) : rare k n ↔ start k≤n.log2 ∧ 2^request k n ∣ ways n k := by
  rw [rare,request,and_congr_right_iff]
  intro _
  constructor
  · rintro ⟨d,lo,p⟩
    exact dvd_trans (Nat.pow_dvd_pow _ (by omega : (31*(k*n.log2)+31)/32≤d)) p
  · exact fun p => ⟨_,by omega,p⟩

theorem hit_is_rare (hk : 16≤k) (high : start k≤n.log2) (hit : Extra n k) :
    rare k n := by
  obtain ⟨lt,b,e⟩ := (power_iff _ _).mp hit
  have h := (Nat.pow_le_pow_left (Nat.log2_self_le (by omega : n≠0)) k).trans
    (Window.Difference.growth n k (by have := lower_half _ _ hit;omega))
  rw [←pow_mul,e,←pow_add,Nat.mul_comm n.log2] at h
  have paid := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp h
  have room := (fee_room hk high).2
  exact ⟨high,b,by omega,e.symm ▸ dvd_refl _⟩

theorem value {n k d : ℕ} (pass : 2^d ∣ ways n k) :
    (2:ℤ)^d ∣ (cleared k).eval (n:ℤ) := by
  rw [cleared_at]
  exact dvd_mul_of_dvd_right (by exact_mod_cast pass : (2:ℤ)^d ∣ (ways n k:ℤ)) _

-- At each row the precision increases automatically with its length.
theorem headroom (hk : 16≤k) (high : start k≤n.log2) (paid : 31*(k*n.log2)≤32*d) :
    Deep k (cutoff k) d ∧ 29*(k*n.log2) ≤ 32*(last k d) := by
  have cap := price_safe (by omega : 2≤k)
  have limit := peak_le cap
  have s := (fee_room hk high).1
  have a : 0<n.log2 := by unfold start at high;omega
  have t := Nat.mul_pos (by omega : 0<k) a
  unfold Deep last
  omega

theorem shows (hk : 16≤k) (h : rare k n) :
    ∃ z∈places k, ∃ a, 29*(k*n.log2)≤32*a ∧ first k≤a ∧ n%2^a=addr a z := by
  obtain ⟨high,d,paid,go⟩ := h
  have cap := price_safe (by omega : 2≤k)
  obtain ⟨dep,lo⟩ := headroom hk high paid
  obtain ⟨r,⟨m,al⟩,_⟩ := (all_passes cap dep n).mp go
  exact ⟨r,m,last k d,lo,(first_le cap).trans (wide cap dep),
    (at_address _ _ _).mp (coarsen (last_le m d) al)⟩

theorem excludes (hk : 16≤k) (h : rare k y) (xy : x<y) (high : start k≤x.log2)
    (save : 29*(k*x.log2)≤32*a) (near : x%2^a=y%2^a) : False := by
  have px : 0<x := by
    by_contra! z
    have : x=0 := by omega
    rw [this] at high
    change start k≤0 at high
    unfold start at high
    omega
  obtain ⟨_,d,pay,go⟩ := h
  have eq := Nat.modEq_iff_dvd.mp (show x ≡ y [MOD 2^a] from near)
  exact cannot_follow hk px xy high save (by exact_mod_cast eq) (by omega) (value go)

end Window.Shorter
