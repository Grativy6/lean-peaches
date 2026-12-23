import LastingDepth
noncomputable section
namespace Window.Spill
open Window.Addresses Window.OddSurvey Finset Polynomial Window.K Window.Warning Window.Block Window.High

variable {p : Plan} {Q T : R[X]} {x y i d e t a b j : ℕ}

theorem local_error (law : Fits p Q T) (hi : i∈p.S)
    (zone : Quiet p.u p.v p.m i d e t) (wide : radius p.S i≤d)
    (X : x≡i [MOD 2^d]) (Y : y≡i [MOD 2^d]) :
    (2:R)^(rent p.S i+e+1)*((x:R)-y) ∣
    (rootsAt p.S).eval (y:R)*(Q.eval (x:R)-Q.eval (y:R)) := by
  have v := inside_product hi wide Y
  have q := mul_dvd_mul v (smooth_step law.approx zone X Y)
  have h := zone.2.2.2.2.2
  rw [←mul_assoc,←pow_add] at q
  exact dvd_trans (mul_dvd_mul_right (pow_dvd_pow _ (by omega)) _) q

theorem leading (law : Fits p Q T) (hi : i∈p.S)
    (zone : Quiet p.u p.v p.m i d e t) (wide : radius p.S i≤d)
    (X : x≡i [MOD 2^d]) (Y : y≡i [MOD 2^d]) (cost : rent p.S i+e<p.E) :
    ∃ z : R, Block.One z ∧
      (2:R)^(rent p.S i+e+1)*((x:R)-y) ∣
      (reports p.k).eval (x:R)-(reports p.k).eval (y:R) -
      (((x:R)-y)*(differences p.S i*(val p.u p.v i:R))*z) := by
  obtain ⟨z,oz,Z⟩ := (inside wide X).step (inside wide Y) hi
  refine ⟨z,oz,?_⟩
  have c := dvd_trans (mul_dvd_mul_right (pow_dvd_pow (2:R) cost) ((x:R)-y))
    (error_step law.split _ _)
  have v := dvd_add c (local_error law hi zone wide X Y)
  have r := mul_dvd_mul (rent_exact p.S i).1 (at_x law.approx zone X)
  rw [←pow_add,←Nat.add_assoc] at r
  have r' := dvd_mul_of_dvd_left (mul_dvd_mul_right r ((x:R)-y)) z
  rw [eval_mul,eval_mul] at v
  convert dvd_add v r' using 1
  linear_combination Q.eval (x:R)*Z

theorem cancel_error (A B X : R) (Z : Exact A a)
    (error : (2:R)^(a+1)*X ∣ B-X*A) (j : ℕ) :
    (2:R)^(a+j) ∣ B ↔ (2:R)^j∣X := by
  obtain ⟨c,C⟩ := error
  obtain ⟨u,U⟩ := Z.1
  have unit : ¬(2:R)∣u := by
    intro bad
    have q := (Z.iff_dvd (a+1)).mp (by rw [U,pow_succ];exact mul_dvd_mul_left _ bad)
    omega
  have odd : Block.One (u+2*c) := by
    apply Block.One.add _ (dvd_mul_right _ _)
    exact both_odd unit (show Block.One (1:R) from by simp [Block.One]).nodiv
  have eq : B=2^a*(X*(u+2*c)) := by
    rw [pow_succ] at C
    linear_combination C+X*U
  rw [eq,pow_add,mul_dvd_mul_iff_left (pow_ne_zero a two_ne),odd.cancel]

theorem with_odd (A X B z : R) (Z : Exact A a) (unit : Block.One z)
    (error : (2:R)^(a+1)*X ∣ B-X*A*z) (j : ℕ) :
    (2:R)^(a+j) ∣ B ↔ (2:R)^j∣X := by
  have r := mul_dvd_mul Z.1 (show (2:R)∣z-1 from unit)
  rw [←pow_succ] at r
  have w := dvd_add error (mul_dvd_mul_right r X)
  apply cancel_error _ _ _ Z _ _
  convert w using 1
  ring

theorem live_rate (law : Fits p Q T) (hi : i∈p.S)
    (zone : Quiet p.u p.v p.m i d e t) (wide : radius p.S i≤d)
    (X : x≡i [MOD 2^d]) (Y : y≡i [MOD 2^d]) (cost : rent p.S i+e<p.E)
    (pay : b+p.w=rent p.S i+e+j) :
    ways x p.k≡ways y p.k [MOD 2^b] ↔ x≡y [MOD 2^j] := by
  obtain ⟨z,oz,v⟩ := leading law hi zone wide X Y cost
  have t := with_odd _ _ _ z ((rent_exact p.S i).mul (tight zone.1)) oz v j
  rw [←pay,reports_at,reports_at,Nat.cast_mul,Nat.cast_mul,←mul_sub,
    factorial_cancel law.fact,cast_same,cast_same] at t
  exact t

end Window.Spill
