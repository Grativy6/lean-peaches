import FirstMatch
import OneToOne
noncomputable section
namespace Window.Derivative
open scoped Classical
open Window.K Window.Roots Window.Settling Window.Missing Polynomial Stripes.Phase

def height (k : ℕ) (z : D) := ((binaryPolynomial k).derivative.eval z).valuation

-- Alternative certificates may use a smaller q than the resultant.
def Safe (k q : ℕ) : Prop :=
  ∀ n : ℕ, (2:ℤ)^(q+(q+1)) ∣ (cleared k).eval (n:ℤ) →
    ¬(2:ℤ)^(q+1) ∣ (cleared k).derivative.eval (n:ℤ)

def orderCap (k : ℕ) := (testNumber k 0).natAbs.trailingZeros
def Deep (k q d : ℕ) := q+(q+1)≤fee k+d

variable {k q d n : ℕ} {z : D}

theorem default_safe (hk : 0<k) : Safe k (orderCap k) := by
  intro n h
  exact slope_cost hk (dvd_trans (pow_dvd_pow _
    (by unfold Stripes.Phase.horizon orderCap;omega : horizon k ≤ orderCap k+(orderCap k+1))) h)

theorem root_value (h : z∈places k) : (binaryPolynomial k).eval z=0 :=
  (mem_roots (binary_monic k).ne_zero).mp (Multiset.mem_toFinset.mp h)

theorem pass_iff (k n d : ℕ) :
    2^d ∣ ways n k ↔ view (fee k+d) ((binaryPolynomial k).eval (n:D))=0 := by
  rw [←clearing,eval_nat,view_dvd,cleared_at]
  norm_cast

theorem derivative_visible (cert : Safe k q) (h : z∈places k) :
    view (q+1) ((binaryPolynomial k).derivative.eval z)≠0 := by
  let u := q+(q+1)
  let n := (view u z).val
  have paid : (2:ℤ)^u ∣ (cleared k).eval (n:ℤ) := by
    rw [cleared_at]
    exact_mod_cast root_to_nat h u
  have near : view (q+1) (n:D) = view (q+1) z :=
    coarsen (by unfold u;omega : q+1≤u) (residue z u)
  intro a
  apply cert n paid
  rw [←view_dvd,←eval_slope,←eval_map_apply,near,eval_map_apply,a]

theorem at_root (cert : Safe k q) (h : z∈places k) :
    height k z≤q ∧ ‖(binaryPolynomial k).derivative.eval z‖=radius (height k z) :=
  (visible_order (derivative_visible cert h)).2

theorem distinct (cert : Safe k q) {x y : D} (a : x∈places k) (b : y∈places k)
    (same : view (q+1) x=view (q+1) y) : x=y := by
  have near := ((same_view x y _).mp same).trans_lt
    (smaller.mpr (Nat.lt_succ_self q))
  have eq := linear_near (root_value b) (near.trans_le (lower_norm (derivative_visible cert b)))
  rw [root_value a,norm_zero] at eq
  have nz := (pos q).trans_le (lower_norm (derivative_visible cert b))
  exact sub_eq_zero.mp (norm_eq_zero.mp ((mul_eq_zero.mp eq.symm).resolve_right nz.ne'))

theorem finds (cert : Safe k q) (deep : Deep k q d) (pass : 2^d ∣ ways n k) :
    ∃ z ∈ places k, view (q+1) (n:D)=view (q+1) z := by
  have paid : (2:ℤ)^(q+(q+1)) ∣ (cleared k).eval (n:ℤ) := by
    rw [cleared_at]
    exact_mod_cast dvd_trans (Nat.pow_dvd_pow 2 deep) ((clearing _ _ _).mpr pass)
  obtain ⟨r,root,near⟩ := lift_one paid (cert _ paid)
  exact ⟨r,(places_iff _ _).mpr root,near.symm⟩

end Window.Derivative
