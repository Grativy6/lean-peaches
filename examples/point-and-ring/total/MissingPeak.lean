import GaussianMarks

/-! A finite collection of measured radii at time three. Even reading the
entire velocity vector on every circle leaves radial derivatives open. -/
noncomputable section
namespace RingLab.Mixture
open Real Set
variable {F H : ℝ → ℝ} {L m : ℝ}

def speed (F : ℝ → ℝ) (q : ℝ) := q*(F q)^2
def PeakAtFour (F : ℝ → ℝ) := ∀ q ≥ 0, speed F q ≤ speed F 4
def Record (S : Finset ℝ) (F G : ℝ → ℝ) :=
  ∀ x y : ℝ, x^2+y^2 ∈ S →
    (-y*F (x^2+y^2),x*F (x^2+y^2)) = (-y*G (x^2+y^2),x*G (x^2+y^2))

theorem reference_peak : PeakAtFour (ω 1 8) := by
  intro q _
  change speedSq 1 8 q ≤ speedSq 1 8 4
  rw [show (4:ℝ)=8/2 by norm_num]
  rcases eq_or_ne q (8/2) with e|e
  · rw [e]
  exact (unique (by norm_num) (by norm_num) e).le

theorem detected (a : ℝ) (ha : a≠0) (zero : H 4 = 0)
    (hm : HasDerivAt H m 4) (ne : m ≠ 0) :
    ¬PeakAtFour (fun q => ω 1 8 q + a*H q) := by
  let G := fun q => ω 1 8 q + a*H q
  have at4 : G 4 = ω 1 8 4 := by simp [G,zero]
  have d : HasDerivAt (speed G) (8*ω 1 8 4*a*m) 4 := by
    have g : HasDerivAt G (-ω 1 8 4/8 + a*m) 4 := (first 1 8 4).fun_add (hm.const_mul a)
    convert (hasDerivAt_id' (4:ℝ)).fun_mul (g.fun_pow 2) using 1 <;>
      first | rfl | (rw [at4];norm_num;ring)
  intro peak
  have loc : IsLocalMax (speed G) 4 :=
    Filter.eventually_of_mem (Ici_mem_nhds (by norm_num : (0:ℝ)<4)) fun q hq => peak q hq
  have pos : 0<ω 1 8 4 := by unfold ω;positivity
  exact (mul_ne_zero (mul_ne_zero (by positivity : 8*ω 1 8 4≠0) ha) ne)
    (loc.hasDerivAt_eq_zero d)

theorem mark_deriv (L q : ℝ) : HasDerivAt (mark L) (mark L q * (-1/L)) q := by
  exact ((hasDerivAt_id' q).fun_neg.div_const L).exp

theorem null_profile (S : Finset ℝ) :
    ∃ H : ℝ → ℝ, Achieved H ∧ (∀ q ∈ S, H q=0) ∧ H 4=0 ∧
      ∃ m : ℝ, HasDerivAt H m 4 ∧ m≠0 := by
  classical
  let T := insert (4:ℝ) S
  let L : ℝ := 8*(T.card+1:ℝ)
  have hL : 6*(T.card+1:ℝ)<L := by unfold L;linarith [Nat.cast_nonneg (α:=ℝ) T.card]
  have pos : 0<L := by unfold L;positivity
  let H := fun q => mark L q * wall T L q
  have z (q : ℝ) (hq : q ∈ T) : H q = 0 := by
    have w : wall T L q = 0 := Finset.prod_eq_zero hq (by exact sub_self _)
    simp [H,w]
  have h4 : (4:ℝ)∈T := Finset.mem_insert_self ..
  refine ⟨H,interpolate T hL,fun q hq => z q (Finset.mem_insert_of_mem hq),z 4 h4,?_⟩
  let B := fun q => mark L q * wall (T.erase 4) L q
  have nonzero : B 4 ≠ 0 := by
    refine mul_ne_zero (exp_pos _).ne' (Finset.prod_ne_zero_iff.mpr ?_)
    intro i hi
    apply sub_ne_zero.mpr
    intro e
    have eq := exp_injective e
    have k := (div_left_inj' pos.ne').mp eq
    exact (Finset.mem_erase.mp hi).1 (by linarith)
  have dif : DifferentiableAt ℝ B 4 := by
    unfold B wall mark
    fun_prop
  have e : H = fun q => (mark L q - mark L 4)*B q := by
    funext q
    unfold H B wall
    rw [←Finset.mul_prod_erase T (fun i => mark L q-mark L i) h4]
    ring
  rw [e]
  have d := ((mark_deriv L 4).sub_const (mark L 4)).fun_mul dif.hasDerivAt
  refine ⟨_,d,?_⟩
  rw [sub_self,zero_mul,add_zero]
  exact mul_ne_zero (mul_ne_zero (exp_pos _).ne' (by exact div_ne_zero (by norm_num) pos.ne')) nonzero

theorem finite_circles (S : Finset ℝ) :
    ∃ G, Achieved G ∧ Record S (ω 1 8) G ∧ ¬PeakAtFour G := by
  obtain ⟨H,ok,hidden,z,m,d,ne⟩ := null_profile S
  refine ⟨_,add base (scaled ok 1),?_,detected 1 one_ne_zero z d ne⟩
  intro x y h
  simp [hidden _ h]

end RingLab.Mixture
