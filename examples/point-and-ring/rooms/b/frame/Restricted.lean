import AnyReader

/-! Keep the nuisance constant and the second harmonic free, but fix
the cosine-four coefficient to zero. This is the obstruction needed for
opposite frame offsets. It is stronger than allowing all nuisance terms. -/
noncomputable section
namespace RingLab.Frame

open Real AngularPower
open scoped BigOperators
open private mass allocation from AllPositions

variable {ι : Type*}

abbrev Lower := Fin 4 → ℝ

/-- Coefficients in probe coordinates. Coordinate 3 is twice sine-four. -/
def wave (x : Lower) (s : ℝ) :=
  x 0+x 1*cos (2*s)+x 2*sin (2*s)+x 3/2*sin (4*s)

private def observe (t J : ι → ℝ) : Lower →ₗ[ℝ] (ι → ℝ) where
  toFun x i := √(J i)*wave x (t i)
  map_add' x y := by
    ext i
    simp only [Pi.add_apply,wave]
    ring
  map_smul' r x := by
    ext i
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,wave]
    ring

variable [Fintype ι]

/-- If a closed noise ball misses coordinate V, there is a linear reader
of strictly smaller norm than V/h on the whole observation space. -/
private theorem reader {h V : ℝ} (hh : 0<h) (hv : 0<V) (M : Lower →ₗ[ℝ] (ι → ℝ))
    (miss : ∀ x : Lower, x 3=V → h<‖M x‖) :
    ∃ g : Module.Dual ℝ (ι → ℝ), (∀ x : Lower, g (M x)=x 3) ∧
      ∃ L : ℝ, 0≤L ∧ L*h<V ∧ ∀ y, |g y| ≤ L*‖y‖ := by
  have below (x : Lower) (hx : ‖M x‖≤h) : |x 3| <V := by
    by_contra! bad
    have nz : x 3≠0 := abs_pos.mp (lt_of_lt_of_le hv bad)
    have large := miss ((V/(x 3)) • x) (by
      rw [Pi.smul_apply,smul_eq_mul,div_mul_cancel₀ _ nz])
    rw [map_smul,norm_smul,Real.norm_eq_abs,abs_div,abs_of_pos hv] at large
    have le : V / |x 3| ≤ 1 := (div_le_one (abs_pos.mpr nz)).mpr bad
    exact large.not_ge ((mul_le_of_le_one_left (norm_nonneg _) le).trans hx)
  have unique {x y : Lower} (same : M x=M y) : x 3=y 3 := by
    by_contra ne
    have a := miss ((V/(x 3-y 3)) • (x-y)) (by
      rw [Pi.smul_apply,smul_eq_mul,Pi.sub_apply,div_mul_cancel₀ _ (sub_ne_zero.mpr ne)])
    rw [map_smul,map_sub,same,sub_self,smul_zero,norm_zero] at a
    exact hh.not_ge a.le
  let S := LinearMap.range M
  have pre (z : S) : ∃ x, M x=z.val := z.property
  choose x hx using pre
  let f : Module.Dual ℝ S := {
    toFun := fun z => x z 3
    map_add' := by
      intro v w
      exact unique (x:=x (v+w)) (y:=x v+x w) (by rw [hx,map_add,hx,hx];rfl)
    map_smul' := by
      intro r v
      exact unique (x:=x (r • v)) (y:=r • x v) (by rw [hx,map_smul,hx];rfl) }
  let _ : ProperSpace S := FiniteDimensional.proper_real S
  obtain ⟨z,hz,maximum⟩ := (isCompact_closedBall (0:S) 1).exists_isMaxOn
    (Set.nonempty_of_mem (Metric.mem_closedBall_self (by norm_num : (0:ℝ)≤1)))
    f.continuous_of_finiteDimensional.abs.continuousOn
  have hz' : ‖z‖≤1 := by simpa using hz
  have small := below (h • x z) (by
    rw [map_smul,hx,norm_smul,Real.norm_eq_abs,abs_of_pos hh]
    exact mul_le_of_le_one_right hh.le hz')
  rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos hh,mul_comm] at small
  let L := |f z|
  have dom (y : S) : |f y| ≤ L*‖y‖ := by
    by_cases zero : y=0
    · simp [zero]
    have big := norm_pos_iff.mpr zero
    have ok : ‖(‖y‖⁻¹ : ℝ) • y‖≤1 := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr big),inv_mul_cancel₀ big.ne']
    have e : |f ((‖y‖⁻¹ : ℝ) • y)| ≤L := maximum (by simpa using ok)
    rwa [map_smul,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr big),
      ←div_eq_inv_mul,div_le_iff₀ big] at e
  let w : NNReal := ⟨L,abs_nonneg _⟩
  have ok (y : S) : ‖f y‖ ≤ (w • normSeminorm ℝ (ι → ℝ)) y.val := by
    rw [Real.norm_eq_abs]
    exact dom y
  obtain ⟨g,agrees,cap⟩ := Module.Dual.exists_extension_of_le_seminorm S f ok
  refine ⟨g,fun y => ?_,L,abs_nonneg _,small,fun y => by rw [←Real.norm_eq_abs];exact cap y⟩
  let z : S := ⟨M y,⟨y,rfl⟩⟩
  exact (agrees z).trans (unique (hx z))

private theorem restricted_cost {t J : ι → ℝ} (pos : ∀ i, 0<J i)
    {L : ℝ} (nz : 0≤L)
    (g : Module.Dual ℝ (ι → ℝ)) (recovers : ∀ x : Lower, g (observe t J x)=x 3)
    (bound : ∀ y, |g y| ≤ L*‖y‖) :
    16 ≤ L^2 * ∑ i, J i := by
  classical
  let a (i : ι) := g (Pi.single i 1)
  have linear (y : ι → ℝ) : g y=∑ i, a i*y i := by
    calc
      _ = g (∑ i, Pi.single i (y i)) := by rw [Finset.univ_sum_single]
      _ = _ := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro i _
        have eq : Pi.single (M:=fun _ : ι => ℝ) i (y i) = y i • (Pi.single i (1:ℝ)) := by
          ext j
          simp only [Pi.smul_apply,smul_eq_mul,Pi.single_apply]
          split <;> simp
        rw [eq,map_smul,smul_eq_mul,mul_comm]
  let w (i : ι) := a i*√(J i)
  have reads (x : Lower) : (∑ i, w i*wave x (t i))=x 3 := by
    have h := recovers x
    rw [linear] at h
    simpa only [w,observe,LinearMap.coe_mk,AddHom.coe_mk,mul_assoc] using h
  have price : expense w J≤L := by
    let signs (i : ι) : ℝ := if 0≤a i then 1 else -1
    have size : ‖signs‖≤1 := by
      apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
      intro i
      rw [Real.norm_eq_abs]
      unfold signs
      split <;> norm_num
    have hit : expense w J=g signs := by
      rw [linear,expense]
      apply Finset.sum_congr rfl
      intro i _
      have root := Real.sqrt_pos.mpr (pos i)
      rw [show w i=a i*√(J i) by rfl,abs_mul,abs_of_pos root,mul_div_cancel_right₀ _ root.ne']
      unfold signs
      split
      · next h => simp [abs_of_nonneg h]
      · next h => simp [abs_of_neg (lt_of_not_ge h)]
    rw [hit]
    exact le_trans (le_abs_self _) ((bound _).trans (mul_le_of_le_one_right nz size))
  have tests : Moments w (fun i => cos (2*t i)) (fun i => sin (2*t i)) := by
    refine ⟨fun _ => cos_sq_add_sin_sq _,?_,?_,?_,?_⟩
    · simpa [wave] using reads (fun j => if j=0 then 1 else 0)
    · simpa [wave] using reads (fun j => if j=1 then 1 else 0)
    · simpa [wave] using reads (fun j => if j=2 then 1 else 0)
    · have e : (∑ i, w i*sin (4*t i)) = 2 := by
        simpa [wave] using reads (fun j => if j=3 then 2 else 0)
      refine Eq.trans ?_ e
      apply Finset.sum_congr rfl
      intro i _
      rw [show 4*t i=2*(2*t i) by ring,sin_two_mul (2*t i)]
      ring
  obtain ⟨lo,hi⟩ := mass tests
  let T := ∑ i, |w i|
  have strictly : 0<T^4 := pow_pos (lt_of_lt_of_le (by norm_num : (0:ℝ)<2) lo) _
  have js : 0≤ ∑ i, J i := Finset.sum_nonneg (fun i _ => (pos i).le)
  have step := allocation w J pos
  have m := mul_le_mul_of_nonneg_left hi (mul_nonneg (sq_nonneg (expense w J)) js)
  have lower : 16 ≤ (expense w J)^2 * (∑ i, J i) := by
    apply le_of_mul_le_mul_right _ strictly
    unfold T
    linarith
  have p : 0≤expense w J := Finset.sum_nonneg (fun _ _ => by positivity)
  exact lower.trans (mul_le_mul_of_nonneg_right ((sq_le_sq₀ p nz).mpr price) js)

/-- The factor 16 is needed even on profiles with no cosine-four term,
and even when the sine-four coefficient has a fixed prescribed magnitude. -/
theorem concealed {h V : ℝ} {J : ι → ℝ} (pos : ∀ i, 0<J i)
    (hh : 0<h) (hv : 0<V) (limit : V^2*(∑ i, J i) ≤ 16*h^2) (t : ι → ℝ) :
    ∃ x : Lower, x 3=V ∧ ∀ i, |wave x (t i)| ≤ h/√(J i) := by
  by_contra no
  have miss (x : Lower) (h3 : x 3=V) : h<‖observe t J x‖ := by
    by_contra! small
    apply no
    refine ⟨x,h3,fun i => ?_⟩
    have q : ‖√(J i)*wave x (t i)‖ ≤ h := (pi_norm_le_iff_of_nonneg hh.le).mp small i
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.sqrt_pos.mpr (pos i)),mul_comm] at q
    exact (le_div_iff₀ (Real.sqrt_pos.mpr (pos i))).mpr q
  obtain ⟨g,recovers,L,nz,lt,cap⟩ := reader hh hv (observe t J) miss
  have cost := restricted_cost (t:=t) pos nz g recovers cap
  have js : 0 < ∑ i, J i := by
    by_contra! bad
    linarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg L) bad]
  have strict := mul_lt_mul_of_pos_right
    ((sq_lt_sq₀ (mul_nonneg nz hh.le) hv.le).mpr lt) js
  nlinarith [mul_le_mul_of_nonneg_right cost (sq_nonneg h)]

#print axioms concealed

end RingLab.Frame
