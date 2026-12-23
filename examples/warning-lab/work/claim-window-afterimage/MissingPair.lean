import PeakTest
noncomputable section
namespace Window.Spill
open Window.Addresses Window.OddSurvey Finset Polynomial Window.K Window.Warning Window.Block Window.High

variable {p : Plan} {Q T : R[X]} {c d h M x : ℕ}

def Ceiling (p : Plan) (c d h M : ℕ) :=
  Separate p.S c d ∧ Peak p.u p.v c h ∧ p.w=gapSum p.S c+M ∧
    h<p.m ∧ gapSum p.S c+h<p.E

instance (p : Plan) (c d h M : ℕ) : Decidable (Ceiling p c d h M) := by
  unfold Ceiling; infer_instance

theorem roof (law : Fits p Q T) (ok : Ceiling p c d h M)
    (a : x≡c [MOD 2^d]) (b : ℕ) :
    2^b∣ways x p.k ↔ b+M≤h ∧ x≡c [MOD 2^half (b+M)] := by
  obtain ⟨sep,pk,bill,digits,high⟩ := ok
  obtain ⟨z,oz,Z⟩ := living_product sep a
  have stop := (peak_iff pk.1).mp pk x
  have nz : 0<val p.u p.v x := by
    by_contra! q;exact stop ((Nat.eq_zero_of_le_zero q).symm ▸ dvd_zero _)
  obtain ⟨e,f⟩ := depth_exists _ nz
  have le : e≤h := by
    by_contra! gt;exact stop (dvd_trans (Nat.pow_dvd_pow _ gt) f.1)
  have closeQ : (2:R)^(e+1)∣Q.eval (x:R)-val p.u p.v x := by
    obtain ⟨P,A⟩ := law.approx
    rw [A,cast_val,add_sub_cancel_left]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega : e+1≤p.m)) _
  have real := (gap_exact sep).mul (tight f)
  have close := mul_dvd_mul (dvd_mul_of_dvd_left (gap_exact sep).1 z) closeQ
  rw [←pow_add,←Nat.add_assoc] at close
  have small := dvd_trans (pow_dvd_pow (2:R)
    (by omega : gapSum p.S c+e+1≤p.E)) (fit_eval law x)
  rw [Z] at small
  have both := dvd_add small close
  rw [mul_sub,sub_add_sub_cancel,show distProd p.S (c:R)*z*(val p.u p.v x:R) =
      distProd p.S (c:R)*val p.u p.v x*z by ring] at both
  have limit : 2^(b+M)∣val p.u p.v x ↔ b+M≤e := by
    refine ⟨fun j => ?_,fun l => dvd_trans (Nat.pow_dvd_pow _ l) f.1⟩
    by_contra! gt;exact f.2 (dvd_trans (Nat.pow_dvd_pow _ gt) j)
  rw [←pk.all_rows,limit,←cast_dvd,←factorial_cancel law.fact,←Nat.cast_mul,
      ←reports_at,with_unit real oz both];omega

theorem Ceiling.sharp (law : Fits p Q T) (ok : Ceiling p c d h M) (le : M≤h) :
    HasDepth (ways c p.k) (h-M) ∧
    ∀ x, x≡c [MOD 2^d] → ¬ 2^(h-M+1) ∣ ways x p.k := by
  have cap : ∀ x, x≡c [MOD 2^d] → ¬ 2^(h-M+1) ∣ ways x p.k := by
    intro x X f
    have := ((roof law ok X _).mp f).1
    omega
  exact ⟨⟨(roof law ok (Nat.ModEq.refl c) _).mpr ⟨by omega,Nat.ModEq.refl c⟩,
    cap _ (Nat.ModEq.refl c)⟩,cap⟩

end Window.Spill
