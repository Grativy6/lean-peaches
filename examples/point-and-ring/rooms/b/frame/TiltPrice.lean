import Geometry
import Restricted

/-! Energy for the external sign when an unknown common angular error
is fixed during the experiment. The comparison is over all finite layouts. -/
noncomputable section
namespace RingLab.Frame

open Real AngularPower
open scoped BigOperators
variable {ι : Type*} {V W d h B : ℝ}

def Report (t J : ι → ℝ) (h : ℝ) (x : Profile) (δ : ℝ) (y : ι → ℝ) :=
  ∀ i, |y i-speed x (t i+δ)| ≤ h/√(J i)

/-- Each possible world has just one offset, shared by all its channels.
The same instrument report y must be allowed under both signs. -/
def Common (V W d h : ℝ) (t J : ι → ℝ) :=
  ∃ (x z : Profile) (δ ε : ℝ) (y : ι → ℝ),
    V ≤ x.v ∧ z.v ≤ -V ∧ |x.u| ≤ W ∧ |z.u| ≤ W ∧ |δ| ≤ d ∧ |ε| ≤ d ∧
    Report t J h x δ y ∧ Report t J h z ε y

def effective (V W d : ℝ) := margin V W (min d (π/8))

def positions (i : Fin 4) : ℝ :=
  match i.val with
  | 0 => π/8
  | 1 => 3*π/8
  | 2 => -(3*π/8)
  | _ => -(π/8)

theorem sufficient (hv : 0<V) (hw : 0≤W) (hh : 0<h) (hb : 0<B)
    (live : 0<effective V W d) (enough : 16*h^2<B*(effective V W d)^2) :
    ¬Common V W d h positions (fun _ => B/4) := by
  have small : d≤π/8 := by
    by_contra! big
    rw [effective,margin,min_eq_right big.le,show 4*(π/8)=π/2 by ring,
      cos_pi_div_two,sin_pi_div_two] at live
    linarith
  have valid {x : Profile} {δ : ℝ} {y : Fin 4 → ℝ}
      (r : Report positions (fun _ => B/4) h x δ y) :
      Allowed (h/√(B/4)) (asSignal (rotate x δ)) y := by
    intro i
    have eq : atFour (asSignal (rotate x δ)) i=speed x (positions i+δ) := by
      rw [rotated,←read_signal]
      rfl
    rw [eq]
    exact r i
  have protect := (budget live hh hb).mpr enough
  rintro ⟨x,z,δ,ε,y,xv,zv,xw,zw,dx,dz,m,n⟩
  apply protect
  rw [effective,min_eq_left small]
  exact ⟨_,_,(guaranteed hv small dx xw).1 xv,(guaranteed hv small dz zw).2 zv,
    _,valid m,valid n⟩

/-- Invert the rotation on the two nuisance coordinates. -/
private def external (a : Lower) (U F δ : ℝ) : Profile :=
  ⟨a 0,a 1*cos (2*δ)-a 2*sin (2*δ),a 1*sin (2*δ)+a 2*cos (2*δ),U,F⟩

private theorem seen {a : Lower} {U F δ : ℝ}
    (ea : a 3=margin F U δ) (t : ℝ) :
    speed (external a U F δ) (t+δ) =
      ((U*cos (4*δ)+F*sin (4*δ))/2)*cos (4*t) + wave a t := by
  have pair : rotate (external a U F δ) δ =
      ⟨a 0,a 1,a 2,U*cos (4*δ)+F*sin (4*δ),a 3⟩ := by
    rw [ea]
    simp only [external,rotate,margin,Profile.mk.injEq,true_and,and_true]
    constructor
    · linear_combination a 1*cos_sq_add_sin_sq (2*δ)
    · linear_combination a 2*cos_sq_add_sin_sq (2*δ)
  rw [rotated,pair]
  unfold speed wave
  ring

private theorem hide {δ U : ℝ} {a : Lower} {t J : ι → ℝ}
    (d0 : 0≤δ) (le : δ≤d) (u0 : 0≤U) (uw : U≤W)
    (same : a 3=margin V U δ) (small : ∀ i, |wave a (t i)| ≤ h/√(J i)) :
    Common V W d h t J := by
  let y := fun i => (U*cos (4*δ)+V*sin (4*δ))/2*cos (4*t i)
  have cross : (-a) 3=margin (-V) U (-δ) := by
    rw [Pi.neg_apply,same,margin,margin,mul_neg,cos_neg,sin_neg]
    ring
  refine ⟨external a U V δ,external (-a) U (-V) (-δ),δ,-δ,y,le_rfl,le_rfl,
    (abs_of_nonneg u0).trans_le uw,(abs_of_nonneg u0).trans_le uw,
    (abs_of_nonneg d0).trans_le le,by rw [abs_neg,abs_of_nonneg d0];exact le,?_,?_⟩
  · intro i
    rw [seen same]
    change |y i-(y i+wave a (t i))| ≤ _
    rw [show y i-(y i+wave a (t i))= -wave a (t i) by ring,abs_neg]
    exact small i
  · intro i
    rw [seen cross,mul_neg,cos_neg,sin_neg,neg_mul_neg]
    have eq : wave (-a) (t i)= -wave a (t i) := by simp only [wave,Pi.neg_apply];ring
    rw [eq]
    change |y i-(y i+ -wave a (t i))| ≤ _
    rw [show y i-(y i+ -wave a (t i))=wave a (t i) by ring]
    exact small i

theorem no_clearance (hv : 0<V) (hd : 0≤d)
    (lost : effective V W d≤0) :
    ∃ δ U, 0≤δ ∧ δ≤d ∧ 0≤U ∧ U≤W ∧ margin V U δ=0 := by
  let δ := min d (π/8)
  have low : 0≤δ := le_min hd (by linarith [pi_pos])
  have high : δ≤π/8 := min_le_right _ _
  change V*cos (4*δ)-W*sin (4*δ)≤0 at lost
  have pos : 0<δ := lt_of_le_of_ne low (by
    intro zero
    rw [←zero,mul_zero,cos_zero,sin_zero] at lost
    linarith)
  have c := cos_nonneg_of_mem_Icc (show 4*δ ∈ Set.Icc (-(π/2)) (π/2) from
    ⟨by linarith [pi_pos],by linarith⟩)
  have s := sin_pos_of_pos_of_lt_pi (by linarith : 0<4*δ) (by linarith [pi_pos])
  refine ⟨δ,V*cos (4*δ)/sin (4*δ),low,min_le_left _ _,div_nonneg (mul_nonneg hv.le c) s.le,
    (div_le_iff₀ s).mpr (by linarith),?_⟩
  rw [margin,div_mul_cancel₀ _ s.ne',sub_self]

/-- In the overlap case the two entire observed angular profiles agree,
including any additional angles one might ask for. -/
theorem identical (hv : 0<V) (hd : 0≤d) (lost : effective V W d≤0) :
    ∃ (x z : Profile) (δ : ℝ), x.v=V ∧ z.v= -V ∧ |x.u| ≤ W ∧ |z.u| ≤ W ∧
    0≤δ ∧ δ≤d ∧ ∀ t, speed x (t+δ)=speed z (t+ -δ) := by
  obtain ⟨δ,U,lo,le,u0,uw,eq⟩ := no_clearance hv hd lost
  have a : (0 : Lower) 3=margin V U δ := eq.symm
  have b : (0 : Lower) 3=margin (-V) U (-δ) := by
    rw [margin,mul_neg,cos_neg,sin_neg,Pi.zero_apply]
    unfold margin at eq
    linarith
  refine ⟨external 0 U V δ,external 0 U (-V) (-δ),δ,rfl,rfl,
    (abs_of_nonneg u0).trans_le uw,(abs_of_nonneg u0).trans_le uw,lo,le,fun t => ?_⟩
  rw [seen a,seen b,mul_neg,cos_neg,sin_neg,neg_mul_neg]

theorem necessary [Fintype ι] {J : ι → ℝ} (t : ι → ℝ)
    (hv : 0<V) (hw : 0≤W) (hd : 0≤d) (hh : 0<h) (power : ∀ i, 0<J i)
    (sep : ¬Common V W d h t J) :
    0<effective V W d ∧ 16*h^2<(∑ i, J i)*(effective V W d)^2 := by
  have live : 0<effective V W d := by
    by_contra! bad
    obtain ⟨δ,U,lo,le,u0,uw,eq⟩ := no_clearance hv hd bad
    apply sep
    apply hide (a:=0) lo le u0 uw eq.symm
    intro i
    simp only [wave,Pi.zero_apply,zero_mul,zero_div,add_zero,abs_zero]
    positivity
  refine ⟨live,?_⟩
  by_contra! lim
  rw [mul_comm] at lim
  obtain ⟨a,eq,fit⟩ := concealed power hh live lim t
  exact sep (hide (le_min hd (by linarith [pi_pos])) (min_le_left d (π/8)) hw le_rfl eq fit)

def Funded (V W d h B : ℝ) :=
  ∃ (n : ℕ) (t J : Fin n → ℝ), (∀ i, 0<J i) ∧ (∑ i, J i)≤B ∧ ¬Common V W d h t J

/-- Exact price over all finite point layouts and budget splits. -/
theorem price (hv : 0<V) (hw : 0≤W) (hd : 0≤d) (hh : 0<h) (hb : 0<B) :
    Funded V W d h B ↔ 0<effective V W d ∧ 16*h^2<B*(effective V W d)^2 := by
  constructor
  · rintro ⟨n,t,J,pos,sum,works⟩
    obtain ⟨live,need⟩ := necessary t hv hw hd hh pos works
    exact ⟨live,need.trans_le (mul_le_mul_of_nonneg_right sum (sq_nonneg _))⟩
  · rintro ⟨live,paid⟩
    refine ⟨4,positions,fun _ => B/4,fun _ => by linarith,?_,sufficient hv hw hh hb live paid⟩
    simp
    linarith

#print axioms sufficient
#print axioms identical
#print axioms necessary
#print axioms price

end RingLab.Frame
