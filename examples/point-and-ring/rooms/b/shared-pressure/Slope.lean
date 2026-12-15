import LossLaw

/-! The squared center acceleration after a waiting time d, multiplied
by d², costs at most 3/16 of the earlier quadratic form. -/
noncomputable section
namespace RingLab.SharedPressure
open Real Finset Set MeasureTheory RingLab.Mixture
variable {ι : Type} [Fintype ι]

private theorem kernel {d : ℝ} (hd : 0<d) :
    let k := fun x : ℝ => (1-d*x)*exp (-(2*d*x))
    IntegrableOn (fun x => x*k x^2) (Ioi (0:ℝ)) ∧
    (∫ x in Ioi (0:ℝ), x*k x^2) = 3/(128*d^2) := by
  let y := fun (n : ℕ) (x : ℝ) => x^n*exp (-(4*d*x))
  have R (n : ℕ) := Band.moment n (by positivity : 0<4*d)
  have h (n : ℕ) : IntegrableOn (y n) (Ioi (0:ℝ)) := (R n).1
  have eq : (fun x : ℝ => x*((1-d*x)*exp (-(2*d*x)))^2) =
      fun x => y 1 x-2*d*y 2 x+d^2*y 3 x := by
    funext x
    unfold y
    rw [mul_pow,sq (exp _),←exp_add,show -(2*d*x)+-(2*d*x) = -(4*d*x) by ring]
    ring
  dsimp only
  rw [eq]
  refine ⟨((h 1).sub ((h 2).const_mul (2*d))).add ((h 3).const_mul _),?_⟩
  have z : IntegrableOn (fun x => y 1 x-2*d*y 2 x) (Ioi (0:ℝ)) :=
    (h 1).sub ((h 2).const_mul (2*d))
  rw [integral_add z ((h 3).const_mul (d^2)),
    integral_sub (h 1) ((h 2).const_mul _),integral_const_mul,integral_const_mul]
  unfold y
  rw [(R 1).2,(R 2).2,(R 3).2]
  norm_num [Nat.factorial]
  field_simp
  ring

private theorem entry {d u : ℝ} (hd : 0<d) (hu : 0<u) (v : ℝ) :
    let r := fun x : ℝ => x*(v/u*exp (-(u*x)))*((1-d*x)*exp (-(2*d*x)))
    IntegrableOn r (Ioi (0:ℝ)) ∧
    (∫ x in Ioi (0:ℝ), r x) = v/(u+2*d)^3 := by
  have p := Band.moment 1 (by positivity : 0<u+2*d)
  have q := Band.moment 2 (by positivity : 0<u+2*d)
  have eq : (fun x : ℝ => x*(v/u*exp (-(u*x)))*((1-d*x)*exp (-(2*d*x)))) =
      fun x => v/u*(x^1*exp (-((u+2*d)*x))-d*(x^2*exp (-((u+2*d)*x))) ) := by
    funext x
    rw [show -((u+2*d)*x) = -(u*x)+-(2*d*x) by ring,exp_add]
    ring
  dsimp only
  rw [eq]
  refine ⟨(p.1.sub (q.1.const_mul d)).const_mul _,?_⟩
  rw [integral_const_mul,integral_sub p.1 (q.1.const_mul _),integral_const_mul,p.2,q.2]
  norm_num [Nat.factorial]
  field_simp
  ring

private theorem square (F G : ℝ → ℝ) {s e r : ℝ}
    (f : IntegrableOn (fun x => x * (F x)^2) (Ioi (0:ℝ)))
    (g : IntegrableOn (fun x => x * (G x)^2) (Ioi (0:ℝ)))
    (k : IntegrableOn (fun x => x * F x * G x) (Ioi (0:ℝ)))
    (a : (∫ x in Ioi (0:ℝ), x * (F x)^2) = s)
    (b : (∫ x in Ioi (0:ℝ), x * (G x)^2) = e)
    (c : (∫ x in Ioi (0:ℝ), x * F x * G x) = r)
    (he : 0 < e) : r^2 ≤ s*e := by
  have z : 0 ≤ ∫ x in Ioi (0:ℝ), x*(e*F x-r*G x)^2 := by
    apply setIntegral_nonneg measurableSet_Ioi
    intro x hx
    exact mul_nonneg (le_of_lt hx) (sq_nonneg _)
  have eq : (fun x => x*(e*F x-r*G x)^2) = fun x =>
      e^2*(x*(F x)^2)-2*e*r*(x*F x*G x)+r^2*(x*(G x)^2) := by
    funext x;ring
  have h : IntegrableOn (fun x => e^2*(x*(F x)^2)-2*e*r*(x*F x*G x)) (Ioi (0:ℝ)) :=
    (f.const_mul (e^2)).sub (k.const_mul (2*e*r))
  rw [eq,integral_add h (g.const_mul (r^2)),
      integral_sub (f.const_mul _) (k.const_mul _),integral_const_mul,
      integral_const_mul,integral_const_mul,a,b,c] at z
  apply le_of_mul_le_mul_left _ he
  linarith only [z]

variable (c a : ι → ℝ)
def changeH (t : ℝ) := -4*∑ i, c i/(w a t i)^3

theorem h_rate (ha : ∀ i, 0<a i) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (h c a) (changeH c a t) t := by
  unfold changeH
  rw [Finset.mul_sum]
  apply HasDerivAt.fun_sum
  intro i _
  have p := w_pos a ha ht i
  have d := (hasDerivAt_const t (c i)).fun_div ((w_deriv a t i).fun_pow 2) (by positivity)
  convert d using 1 <;> try rfl
  norm_num
  field_simp
  ring

theorem slope (ha : ∀ i, 0<a i) {s t : ℝ} (hs : 0 ≤ s) (ht : s < t) :
    (changeH c a t * (t-s))^2 ≤ 3/16 * j c a s := by
  let d := t-s
  have hd : 0 < d := sub_pos.mpr ht
  let f := Band.mix (m c a s) (w a s)
  let g := fun x : ℝ => (1-d*x)*exp (-(2*d*x))
  let val := ∑ i, c i/(w a t i)^3
  let y := fun i (x : ℝ) => x*(m c a s i*exp (-(w a s i*x)))*g x
  have int (i) : IntegrableOn (y i) (Ioi (0:ℝ)) := (entry hd (w_pos a ha hs i) (c i)).1
  have eq : (fun x => x*f x*g x) = fun x => ∑ i, y i x := by
    funext x
    unfold f Band.mix y
    rw [Finset.mul_sum,Finset.sum_mul]
  have hi : IntegrableOn (fun x => x*f x*g x) (Ioi (0:ℝ)) := by
    rw [eq]
    exact integrable_finsetSum _ (fun i _ => int i)
  have hv : (∫ x in Ioi (0:ℝ), x*f x*g x) = val := by
    rw [eq,integral_finsetSum _ (fun i _ => int i)]
    apply Finset.sum_congr rfl
    intro i _
    have e : w a t i = w a s i + 2*d := by unfold w width d;ring
    rw [e]
    exact (entry hd (w_pos a ha hs i) (c i)).2
  have M := Band.moments 1 (m c a s) (w a s) (w_pos a ha hs)
  simp only [pow_one] at M
  have z := square f g M.1 (kernel hd).1 hi M.2 (kernel hd).2 hv (by positivity)
  rw [←mul_div_assoc,le_div_iff₀ (by positivity : 0 < 128*d^2)] at z
  change (-4*val*d)^2 ≤ 3/16*(2*gram 1 (m c a s) (w a s))
  unfold gram
  linarith only [z]

#print axioms h_rate
#print axioms slope
end RingLab.SharedPressure
