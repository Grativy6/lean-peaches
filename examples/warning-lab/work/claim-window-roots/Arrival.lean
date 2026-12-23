import Single
import Mathlib.NumberTheory.Padics.Hensel
noncomputable section
namespace Window.Roots
open Window.Slots Window.Settling Window.Warning Window.FiniteHits Window.Difference
open Finset Polynomial

-- The equation in the binary integers is the same cleared polynomial
-- as in the earlier hit study. Count each root just once.
open scoped Classical in
def places (k : ℕ) := (binaryPolynomial k).roots.toFinset

theorem binary_monic (k : ℕ) : (binaryPolynomial k).Monic :=
  (cleared_degree k).1.map _

theorem binary_degree (k : ℕ) : (binaryPolynomial k).natDegree=k :=
  ((cleared_degree k).1.natDegree_map _).trans (cleared_degree k).2

theorem places_iff (k : ℕ) (z : D) : z∈places k ↔ aeval z (cleared k)=0 := by
  classical
  rw [places,Multiset.mem_toFinset,mem_roots (binary_monic k).ne_zero,IsRoot,
      aeval_def,←eval_map]
  rfl

theorem view_dvd (x : ℤ) (b : ℕ) :
    view b (x:D) = 0 ↔ (2:ℤ)^b ∣ x := by
  rw [map_intCast,ZMod.intCast_zmod_eq_zero_iff_dvd]
  norm_cast

theorem norm_dvd (x : ℤ) (b : ℕ) :
    ‖(x:D)‖ ≤ ((2:ℕ):ℝ)^(-(b:ℤ)) ↔ (2:ℤ)^b ∣ x := by
  rw [PadicInt.norm_le_pow_iff_mem_span_pow,←PadicInt.ker_toZModPow,RingHom.mem_ker]
  exact view_dvd x b


theorem distance_eq {x z : D} {P : ℤ[X]} (root : aeval z P=0)
    (close : ‖z-x‖ < ‖aeval x P.derivative‖) :
    ‖aeval x P‖=‖z-x‖ * ‖aeval x P.derivative‖ := by
  obtain ⟨u,e⟩ := (P.map (Int.castRingHom D)).binomExpansion x (z-x)
  rw [add_sub_cancel,derivative_map,eval_map,eval_map,eval_map] at e
  change aeval z P=aeval x P+aeval x P.derivative*(z-x)+u*(z-x)^2 at e
  rw [root] at e
  have a : -aeval x P = (z-x)*(aeval x P.derivative+u*(z-x)) := by
    linear_combination e
  have b : ‖u*(z-x)‖ < ‖aeval x P.derivative‖ := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)).trans_lt close
  rw [←norm_neg (aeval x P),a,norm_mul,PadicInt.norm_add_eq_max_of_ne b.ne',max_eq_left b.le]

-- Hensel supplies a root inside the derivative scale. The distance
-- identity puts that very root in the required, smaller binary class.
theorem nearby {x q : ℕ} {P : ℤ[X]}
    (value : (2:ℤ)^(q+q) ∣ P.eval (x:ℤ))
    (slope : ¬ (2:ℤ)^q ∣ P.derivative.eval (x:ℤ)) :
    ∃ z : D, aeval z P = 0 ∧ view q z = view q (x:D) := by
  let b := ((2:ℕ):ℝ)^(-(q:ℤ))
  have pos : 0<b := by unfold b;positivity
  have eval (f : ℤ[X]) : aeval (x:D) f = ((f.eval (x:ℤ) : ℤ):D) := by
    rw [aeval_def,←eval_map];simp
  have small : ‖aeval (x:D) P‖ ≤ b*b := by
    have e := (norm_dvd _ _).mpr value
    rw [Nat.cast_add,neg_add,zpow_add₀ (by positivity : ((2:ℕ):ℝ)≠0)] at e
    rw [eval]
    exact e
  have large : b<‖aeval (x:D) P.derivative‖ := by
    rw [eval]
    exact lt_of_not_ge (fun le => slope ((norm_dvd _ _).mp le))
  have hyp : ‖aeval (x:D) P‖ < ‖aeval (x:D) P.derivative‖^2 := by
    rw [sq]
    exact small.trans_lt (mul_self_lt_mul_self pos.le large)
  obtain ⟨z,root,dst,_,_⟩ := hensels_lemma hyp
  have near : ‖z-(x:D)‖ ≤ b := by
    apply le_of_mul_le_mul_right _ (pos.trans large)
    rw [←distance_eq root dst]
    exact small.trans (mul_le_mul_of_nonneg_left large.le pos.le)
  have h := (PadicInt.norm_le_pow_iff_mem_span_pow (p:=2) _ q).mp near
  rw [←PadicInt.ker_toZModPow,RingHom.mem_ker,map_sub,sub_eq_zero] at h
  exact ⟨z,root,h⟩

theorem place_at_hit {k n : ℕ} (hk : 2≤k) (hit : Extra n k)
    (lo : threshold k≤n.log2) :
    ∃ z ∈ places k, view (depth k) z = view (depth k) (n:D) := by
  have pay : depth k+depth k+cost k ≤ k*n.log2 := by
    unfold threshold at lo
    rw [sample_eq] at lo
    have u := Nat.mul_le_mul_right n.log2 hk
    omega
  obtain ⟨z,root,eq⟩ := nearby (hit_size hit pay) (visible_derivative hk hit lo)
  exact ⟨z,(places_iff k z).mpr root,eq⟩

theorem inject_at {k L : ℕ} (hk : 2≤k) (wide : threshold k≤L)
    (sep : ∀ {x y : ℕ}, Extra x k → Extra y k → L≤x.log2 →
      x<y → x ≡ y [MOD 2^depth k] → False)
    (s : Finset ℕ) (h : ∀ n∈s, L≤n.log2 ∧ Extra n k) : s.card ≤ (places k).card := by
  classical
  have pick (n : ℕ) : ∃ z : D, n∈s →
      z∈places k ∧ view (depth k) z=view (depth k) (n:D) := by
    by_cases mem : n∈s
    · obtain ⟨z,a,b⟩ := place_at_hit (by omega : 2≤k) (h n mem).2
        (wide.trans (h n mem).1)
      exact ⟨z,fun _ => ⟨a,b⟩⟩
    · exact ⟨0,fun u => (mem u).elim⟩
  choose f ok using pick
  apply card_le_card_of_injOn f (fun _ mem => (ok _ mem).1)
  intro x hx y hy e
  have a := (ok x hx).2
  rw [e] at a
  have same := a.symm.trans (ok y hy).2
  rw [map_natCast,map_natCast,ZMod.natCast_eq_natCast_iff] at same
  rcases lt_trichotomy x y with lt|eq|gt
  · exact (sep (h x hx).2 (h y hy).2 (h x hx).1 lt same).elim
  · exact eq
  · exact (sep (h y hy).2 (h x hx).2 (h y hy).1 gt same.symm).elim

theorem tail_injects {k : ℕ} (hk : 16≤k) (s : Finset ℕ)
    (h : ∀ n∈s, budget k≤n.log2 ∧ Extra n k) : s.card ≤ (places k).card :=
  inject_at (by omega : 2≤k) (budget_base hk) (unique_suffix hk) s h

end Window.Roots
