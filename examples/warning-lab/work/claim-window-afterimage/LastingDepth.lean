import ThreeProbes
noncomputable section
namespace Window.Spill
open Window.Addresses Window.OddSurvey Finset Polynomial Window.K Window.Warning Window.Block Window.High

variable {p : Plan} {Q T : R[X]} {x y i d e t h : ℕ}

theorem with_unit {a b z : R} (real : Exact a e) (one : Block.One z)
    (later : (2:R)^(e+1) ∣ b-a*z) (j : ℕ) :
    (2:R)^j ∣ b ↔ j≤e := by
  have close := mul_dvd_mul real.1 (show (2:R)∣z-1 from one)
  rw [←pow_succ,mul_sub,mul_one] at close
  exact retain real (by simpa using dvd_add later close) _

def gapSum (s : Finset ℕ) (a : ℕ) := ∑ j∈s, common a j

def Separate (s : Finset ℕ) (a d : ℕ) :=
  ∀ j∈s, a≠j ∧ common a j<d

instance (s : Finset ℕ) (a d : ℕ) : Decidable (Separate s a d) := by
  unfold Separate; infer_instance

theorem gap_exact {s : Finset ℕ} (no : Separate s i d) :
    Exact (distProd s (i:R)) (gapSum s i) := by
  rw [Exact,distProd,gapSum,←prod_pow_eq_pow_sum]
  exact ⟨prod_dvd_prod_of_dvd _ _ (fun j hj => (common_price (no j hj).1).1),
    prod_dvd_prod_of_dvd _ _ (fun j hj => (common_price (no j hj).1).2)⟩

theorem living_product {s : Finset ℕ} (no : Separate s i d) (a : x≡i [MOD 2^d]) :
    ∃ z : R, Block.One z ∧ (rootsAt s).eval (x:R)=distProd s (i:R)*z := by
  have inside : Inside s (i:R) (x:R) := by
    intro j hj
    obtain ⟨ne,l⟩ := no _ hj
    have f := (cast_same ..).mpr a
    apply dvd_trans _ ((pow_dvd_pow (2:R) l).trans f)
    rw [pow_succ']
    exact mul_dvd_mul_left _ (common_price ne).2
  rw [product_at]
  exact inside.unit

theorem fit_eval (law : Fits p Q T) (x : ℕ) :
    (2:R)^p.E ∣ (reports p.k).eval (x:R) -
      (rootsAt p.S).eval (x:R)*Q.eval (x:R) := by
  rw [law.split,eval_add,eval_mul,eval_mul,eval_C,add_sub_cancel_left]
  exact dvd_mul_right _ _

theorem bounded_zone (law : Fits p Q T) (no : Separate p.S i d)
    (zone : Quiet p.u p.v p.m i d e t) (eq : h+p.w=gapSum p.S i+e)
    (bound : h+p.w<p.E) (a : x≡i [MOD 2^d]) :
    HasDepth (ways x p.k) h := by
  obtain ⟨z,oz,Z⟩ := living_product no a
  have real := (gap_exact no).mul (tight zone.1)
  have close := mul_dvd_mul (dvd_mul_of_dvd_left (gap_exact no).1 z)
    (at_x law.approx zone a)
  rw [←pow_add,←Nat.add_assoc] at close
  have small := dvd_trans (pow_dvd_pow (2:R)
    (by omega : gapSum p.S i+e+1≤p.E)) (fit_eval law x)
  rw [Z] at small
  have all (b : ℕ) : 2^b ∣ ways x p.k ↔ b≤h := by
    rw [←cast_dvd,←factorial_cancel law.fact,←Nat.cast_mul,←reports_at]
    have c := dvd_add small close
    rw [mul_sub,sub_add_sub_cancel] at c
    rw [show distProd p.S (i:R)*z*(val p.u p.v i:R) =
        distProd p.S (i:R)*val p.u p.v i*z by ring] at c
    rw [with_unit real oz c];omega
  exact ⟨(all _).mpr le_rfl,fun v => Nat.not_succ_le_self _ ((all _).mp v)⟩

end Window.Spill
