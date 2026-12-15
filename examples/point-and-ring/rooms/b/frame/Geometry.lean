import FourReadings

/-! Coordinates in the external frame and in the instrument frame.
Delta is a common angular offset, measured in radians. The coefficients
u and v are twice the cosine-four and sine-four amplitudes, respectively. -/
noncomputable section
namespace RingLab.Frame
open Real TwoTones AngularPower

structure Profile where
  c : ℝ
  p : ℝ
  q : ℝ
  u : ℝ
  v : ℝ

def speed (x : Profile) (t : ℝ) : ℝ :=
  x.c+x.p*cos (2*t)+x.q*sin (2*t)+x.u/2*cos (4*t)+x.v/2*sin (4*t)

def rotate (x : Profile) (δ : ℝ) : Profile :=
  ⟨x.c, x.p*cos (2*δ)+x.q*sin (2*δ), x.q*cos (2*δ)-x.p*sin (2*δ),
    x.u*cos (4*δ)+x.v*sin (4*δ), x.v*cos (4*δ)-x.u*sin (4*δ)⟩

theorem rotated (x : Profile) (t δ : ℝ) :
    speed x (t+δ)=speed (rotate x δ) t := by
  unfold speed rotate
  rw [mul_add,mul_add,cos_add,cos_add,sin_add,sin_add]
  ring

def asSignal (x : Profile) : Signal :=
  ⟨x.c,x.p+x.u/2,x.q-x.v/2,-x.u,x.v⟩

theorem read_signal (x : Profile) (t : ℝ) :
    value (asSignal x) t=speed x t := by
  rw [frequencies]
  unfold asSignal speed
  ring

/-- A target that can be read relative to a second-harmonic reference.
It is the imaginary component of (u+iv) times (p-iq)^2. -/
def relative (x : Profile) : ℝ := (x.p^2-x.q^2)*x.v-2*x.p*x.q*x.u

theorem relative_fixed (x : Profile) (δ : ℝ) :
    relative (rotate x δ)=relative x := by
  unfold relative rotate
  rw [show 4*δ=2*(2*δ) by ring,cos_two_mul (2*δ),sin_two_mul (2*δ)]
  have h := sin_sq_add_cos_sq (2*δ)
  generalize cos (2*δ) = c at *
  generalize sin (2*δ) = s at *
  linear_combination
    ((2*c^2+1)*(x.p^2-x.q^2)*x.v - (2*c^2+1)*2*x.p*x.q*x.u +
     2*s*c*((x.p^2-x.q^2)*x.u+2*x.p*x.q*x.v)) * h

theorem reference_energy (x : Profile) (δ : ℝ) :
    (rotate x δ).p^2+(rotate x δ).q^2=x.p^2+x.q^2 := by
  unfold rotate
  linear_combination (x.p^2+x.q^2)*cos_sq_add_sin_sq (2*δ)

def margin (V W d : ℝ) := V*cos (4*d)-W*sin (4*d)

private theorem limits {d δ : ℝ} (small : d≤π/8) (err : |δ| ≤d) :
    0≤cos (4*δ) ∧ cos (4*d)≤cos (4*δ) ∧ |sin (4*δ)| ≤sin (4*d) := by
  have bound : |4*δ| ≤ 4*d := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)];linarith
  obtain ⟨lo,hi⟩ := abs_le.mp bound
  have a := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos]) bound
  rw [cos_abs] at a
  refine ⟨cos_nonneg_of_mem_Icc ⟨by linarith,by linarith⟩,a,?_⟩
  rw [abs_le]
  constructor
  · rw [←sin_neg]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  · exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hi

/-- The fourth harmonic turns through four times the instrument angle. -/
theorem guaranteed {x : Profile} {V W d δ : ℝ}
    (hv : 0<V) (small : d≤π/8) (err : |δ| ≤d) (cap : |x.u| ≤W) :
    (V≤x.v → margin V W d≤(rotate x δ).v) ∧
    (x.v≤ -V → (rotate x δ).v≤ -margin V W d) := by
  obtain ⟨pos,ang,ss⟩ := limits small err
  have mul : |x.u * sin (4*δ)| ≤W*sin (4*d) := by
    rw [abs_mul]
    exact mul_le_mul cap ss (abs_nonneg _) ((abs_nonneg _).trans cap)
  have each := abs_le.mp mul
  have floor := mul_le_mul_of_nonneg_left ang hv.le
  unfold margin rotate
  constructor <;> intro v <;> have h := mul_le_mul_of_nonneg_right v pos <;> linarith

/-- Exact readings in the instrument frame still recover the phase
relative to the order-two reference, even when the offset is unknown. -/
def chart (z : Profile × ℝ) := asSignal (rotate z.1 z.2)

private theorem inject : Function.Injective asSignal := by
  rintro ⟨c,p,q,u,v⟩ ⟨a,b,d,e,f⟩ same
  simp only [asSignal,Signal.mk.injEq,neg_inj] at same
  obtain ⟨rfl,one,two,rfl,rfl⟩ := same
  rw [add_left_inj] at one
  rw [sub_left_inj] at two
  rw [one,two]

theorem relative_readable :
    CleanPeaches.CorpusReceipt.Decodes
      (fun z => seven golden (chart z)) (fun z => relative z.1)
      (fun z => value (chart z) (2*golden)) := by
  apply (CleanPeaches.CorpusReceipt.decodes_iff ..).mpr
  intro x y h k
  have same : chart x=chart y :=
    (CleanPeaches.CorpusReceipt.decodes_iff ..).mp golden_repair _ _ h k
  have eq := congrArg relative (inject same)
  simpa only [relative_fixed] using eq

/-- A concrete exact collision at 11.25 degrees. -/
theorem opposite (V c t : ℝ) :
    speed ⟨c,0,0,V,V⟩ (t+π/16)=speed ⟨c,0,0,V,-V⟩ (t+ -(π/16)) := by
  rw [rotated,rotated]
  simp only [speed,rotate,show 4*(π/16)=π/4 by ring,mul_neg,cos_neg,sin_neg,
    cos_pi_div_four,sin_pi_div_four]
  ring

#print axioms rotated
#print axioms guaranteed
#print axioms relative_readable
#print axioms opposite

end RingLab.Frame
