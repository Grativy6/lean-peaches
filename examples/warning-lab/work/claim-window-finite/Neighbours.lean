import Minimal
noncomputable section
namespace Window.FiniteHits
open Window.K Window.Warning Window.Settling Polynomial

def Close (z : D) (q n : ℕ) := view q z = view q (n:D)

theorem arbitrarily_close {k : ℕ} {z : D} (h : Accumulates k z) (q L : ℕ) :
    ∃ n ≥ L, Extra n k ∧ Close z q n := by
  obtain ⟨_,⟨n,ge,hit,rfl⟩,lt⟩ := Metric.mem_closure_iff.mp (h L)
    (((2:ℕ):ℝ)^(-(q:ℤ))) (by positivity)
  refine ⟨n,ge,hit,?_⟩
  rw [dist_eq_norm] at lt
  have e := (PadicInt.norm_le_pow_iff_mem_span_pow (p:=2) _ q).mp lt.le
  rw [← PadicInt.ker_toZModPow,RingHom.mem_ker,map_sub,sub_eq_zero] at e
  exact e

theorem visible_slope {k : ℕ} {z : D} (h : Accumulates k z) (hk : 0<k) :
    ∃ q, ∀ n : ℕ, Close z q n → ¬ (2:ℤ)^q ∣ (cleared k).derivative.eval (n:ℤ) := by
  have ex : ∃ q, view q (aeval z (cleared k).derivative) ≠ view q 0 := by
    by_contra! all
    exact simple h hk (PadicInt.ext_of_toZModPow.mp all)
  obtain ⟨q,hq⟩ := ex
  refine ⟨q,?_⟩
  intro n e d
  apply hq
  have v : view q (aeval (n:D) (cleared k).derivative) = 0 := by
    rw [aeval_def,←eval_map,←derivative_map]
    change view q ((binaryPolynomial k).derivative.eval (n:D)) = 0
    rw [eval_slope,map_intCast,ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact_mod_cast d
  rw [map_zero,←v,aeval_def,aeval_def,←eval_map,←eval_map,
    ←eval_map_apply,←eval_map_apply,e]

theorem take_out {q m : ℕ} {x y : ℤ} (h : (2:ℤ)^(q+m) ∣ x*y) (small : ¬(2:ℤ)^q ∣ y) :
    (2:ℤ)^m ∣ x := by
  have conv (b : ℕ) (a : ℤ) : (2:ℤ)^b ∣ a ↔ 2^b ∣ a.natAbs := by
    rw [←Nat.cast_ofNat (R:=ℤ) (n:=2),←Nat.cast_pow,Int.natCast_dvd]
  rw [conv] at small ⊢
  rw [conv,Int.natAbs_mul] at h
  obtain ⟨d,v,odd,e⟩ := Nat.exists_eq_two_pow_mul_odd (n:=y.natAbs)
    (by intro zero;rw [zero] at small;exact small (dvd_zero _))
  have lo : d < q := by
    by_contra! ge
    exact small (e.symm ▸ dvd_mul_of_dvd_left (Nat.pow_dvd_pow _ ge) v)
  rw [e,mul_left_comm] at h
  have u := dvd_trans (Nat.pow_dvd_pow _ (Nat.add_le_add_right lo.le m)) h
  rw [Nat.pow_add] at u
  exact ((Nat.coprime_two_left.mpr odd).pow_left m).dvd_of_dvd_mul_right
    (Nat.dvd_of_mul_dvd_mul_left (Nat.two_pow_pos d) u)

theorem step_large (f : ℤ[X]) (x y q m : ℕ)
    (same : (2:ℤ)^q ∣ (y:ℤ)-x)
    (slope : ¬ (2:ℤ)^q ∣ f.derivative.eval (x:ℤ))
    (high : (2:ℤ)^(q+m) ∣ f.eval (y:ℤ)-f.eval (x:ℤ)) :
    (2:ℤ)^m ∣ (y:ℤ)-x := by
  obtain ⟨u,e⟩ := remainder f (x:ℤ) (y:ℤ)
  have eq : f.eval (y:ℤ)-f.eval (x:ℤ) =
      ((y:ℤ)-x)*(f.derivative.eval (x:ℤ)+((y:ℤ)-x)*u) := by
    linear_combination e
  rw [eq] at high
  exact take_out high (fun d => slope ((dvd_add_left (dvd_mul_of_dvd_left same u)).mp d))

theorem hit_size {n k : ℕ} (h : Extra n k) {b : ℕ} (le : b+Difference.cost k ≤ k*n.log2) :
    (2:ℤ)^b ∣ (cleared k).eval (n:ℤ) := by
  obtain ⟨gt,j,hj⟩ := (power_iff _ _).mp h
  have g := (Nat.pow_le_pow_left (Nat.log2_self_le (by omega : n≠0)) k).trans
    (Difference.growth n k (by have := lower_half _ _ h;omega))
  rw [←Nat.pow_mul,hj,←Nat.pow_add,Nat.mul_comm n.log2] at g
  have c := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp g
  rw [cleared_at,hj,Nat.cast_pow,Nat.cast_ofNat]
  exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega : b≤j)) _

theorem neighbours {k : ℕ} {z : D} (h : Accumulates k z) (hk : 0<k) :
    ∃ q, ∀ x y m : ℕ, x ≤ y → Extra x k → Extra y k →
      Close z q x → Close z q y → m+(q+Difference.cost k) ≤ k*x.log2 →
      (2:ℤ)^m ∣ (y:ℤ)-x := by
  obtain ⟨q,slope⟩ := visible_slope h hk
  refine ⟨q,?_⟩
  intro x y m le hx hy cx cy big
  have e := (show view q (x:D) = view q (y:D) from cx.symm.trans cy)
  rw [map_natCast,map_natCast,ZMod.natCast_eq_natCast_iff,Nat.modEq_iff_dvd] at e
  have le' : x.log2 ≤ y.log2 :=
    (Nat.le_log2 (by have := (power_iff _ _).mp hy;omega : y≠0)).mpr
      ((Nat.log2_self_le (by have := (power_iff _ _).mp hx;omega : x≠0)).trans le)
  have kl := Nat.mul_le_mul_left k le'
  exact step_large (cleared k) _ _ q _ (by exact_mod_cast e)
    (slope _ cx) (dvd_sub (hit_size hy (by omega)) (hit_size hx (by omega)))

end Window.FiniteHits
