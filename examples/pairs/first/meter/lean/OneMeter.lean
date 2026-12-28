import BridgeAPCI
import SixPoints

noncomputable section
namespace OneMeter
open APCILeanAudit CleanPeaches.Precision SixPoints

def allType (p : Type → Prop) := ∀ X, p X
def allOf (X : Type) (p : X → Prop) := ∀ x, p x
def allMap (X Z : Type) (p : (X → Z) → Prop) := ∀ f, p f
def allSignal (X : Type) (p : (X → ℝ) → Prop) := ∀ f, p f
def allR (p : ℝ → Prop) := ∀ x, p x
def different (X : Type) (x y : X) := x ≠ y
def either (p q : Prop) := p ∨ q
def leR (x y : ℝ) := x ≤ y
def ltR (x y : ℝ) := x < y
def distance (x y : ℝ) := |x-y|
def mag (x : ℝ) := |x|
def one := (1:ℝ)
def exactMeter (X Z : Type) (f : X → ℝ) (ask : X → Z) (e : ℝ) :=
  ExactOnReachable (shown (allows := within f e)) (answer ask)
def named (w : Point) (flag : Bool) := if flag then edited w else original w
def identified (w : Point) (e : ℝ) := exactMeter Bool Bool (named w) id e
def scalarReader (u v e t : ℝ) := ∃ read : ℝ → ℝ,
  ∀ a y : ℝ, |a*u-y| ≤ e → |a*v-read y| ≤ t
def probeReader (w v : Point) (e t : ℝ) := ∃ read : ℝ → ℝ,
  ∀ (q : Coeff) (y : ℝ), vanishes q → |value q w-y| ≤ e → |value q v-read y| ≤ t

abbrev Scalar := ℝ
def aMid (x y : ℝ) := (x+y)/2
def multiple := (81:ℝ)

def ClosedLaw : Prop :=
allType (fun X => allType (fun Z =>
  allSignal X (fun f => allMap X Z (fun ask => allR (fun eps =>
    iffP (exactMeter X Z f ask eps)
      (allOf X (fun u => allOf X (fun v => implies (different Z (ask u) (ask v))
        (ltR (mul two eps) (distance (f u) (f v)))))))))))

def TouchLaw : Prop :=
allR (fun a => allR (fun b => allR (fun eps =>
  iffP (leR (distance a b) (mul two eps))
       (both (leR (distance a (aMid a b)) eps) (leR (distance b (aMid a b)) eps)))))

def NamedLaw : Prop :=
allPoint (fun w => allR (fun eps =>
  iffP (identified w eps) (ltR (mul two eps) (mag (residual w)))))

def BoundaryLaw : Prop :=
allR (fun eps => iffP (identified extra eps) (ltR eps one))

def ScaledLaw : Prop :=
allR (fun k => allR (fun eps =>
  iffP (identified (scale k extra) eps) (ltR eps (mul k k))))

def price : Scalar → Scalar → Scalar → Scalar → Prop :=
fun u v eps tol =>
  either (eqR v zero)
    (both (deny (eqR u zero)) (leR (mul eps (mag v)) (mul tol (mag u))))

def SharpLaw : Prop :=
allR (fun u => allR (fun v => allR (fun eps => allR (fun tol =>
  implies (leR zero eps) (implies (leR zero tol)
    (iffP (scalarReader u v eps tol) (price u v eps tol)))))))

def ModelLaw : Prop :=
allPoint (fun w => allPoint (fun v => allR (fun eps => allR (fun tol =>
  iffP (probeReader w v eps tol) (scalarReader (residual w) (residual v) eps tol)))))

def TransferLaw : Prop :=
allPoint (fun w => allPoint (fun v => allR (fun eps => allR (fun tol =>
  implies (leR zero eps) (implies (leR zero tol)
    (iffP (probeReader w v eps tol) (price (residual w) (residual v) eps tol)))))))

def NoisyLaw : Prop :=
allPoint (fun w => allPoint (fun v => allR (fun eps =>
  implies (ltR zero eps)
    (iffP (probeReader w v eps zero) (swept v)))))

def EightyOneLaw : Prop :=
allR (fun eps => allR (fun tol =>
  implies (leR zero eps) (implies (leR zero tol)
    (iffP (probeReader extra missed eps tol) (leR (mul multiple eps) tol)))))

theorem closed_law : ClosedLaw := by
  intro X Z f ask eps
  exact PrecisionBridge.closed_interval ask f eps

theorem touch_law : TouchLaw := by
  intro a b eps
  simp only [iffP, leR, distance, mul, two, aMid, both, abs_sub_le_iff]
  constructor
  · rintro ⟨h,k⟩
    exact ⟨⟨by linarith, by linarith⟩,⟨by linarith,by linarith⟩⟩
  · rintro ⟨⟨h,k⟩,i,j⟩
    exact ⟨by linarith,by linarith⟩

theorem named_law : NamedLaw := by
  intro w eps
  constructor
  · intro ok
    exact (closed_law Bool Bool (named w) id eps).mp ok true false (by decide : true ≠ false)
  · intro gap
    apply (closed_law Bool Bool (named w) id eps).mpr
    intro i j ne
    cases i <;> cases j
    · exact False.elim (ne rfl)
    · change 2*eps < |original w - edited w|
      rw [abs_sub_comm]
      exact gap
    · exact gap
    · exact False.elim (ne rfl)

theorem at_extra : residual extra = -2 := by
  have a : original extra = 2 := point_law.2.1
  have b : edited extra = 0 := point_law.2.2
  rw [SixPoints.residual, a, b, zero_sub]

theorem boundary_law : BoundaryLaw := by
  intro eps
  refine (Iff.trans (named_law extra eps) ?_)
  simp only [mul, ltR, two, mag, at_extra, abs_neg, one, abs_of_pos (by norm_num : (0:ℝ)<2)]
  constructor <;> intro h <;> linarith

theorem scaled_law : ScaledLaw := by
  intro k eps
  refine Iff.trans (named_law (scale k extra) eps) ?_
  simp only [ltR, mul, two, mag, SixPoints.scale_residual, at_extra, abs_mul, abs_neg,
    abs_of_pos (by norm_num : (0:ℝ)<2), abs_of_nonneg (sq_nonneg k)]
  constructor <;> intro h <;> nlinarith

/-- Opposite amplitudes produce the same zero reading. -/
theorem sharp_law : SharpLaw := by
  intro u v eps tol he ht
  change 0 ≤ eps at he
  change 0 ≤ tol at ht
  constructor
  · rintro ⟨read,ok⟩
    by_cases hv : v=0
    · exact Or.inl hv
    right
    have hu : u ≠ 0 := by
      intro z
      subst u
      have bad := ok ((read 0+tol+1)/v) 0 (by simpa using he)
      rw [div_mul_cancel₀ _ hv] at bad
      linarith [(abs_le.mp bad).2]
    refine ⟨hu,?_⟩
    let a := eps/u
    have atTop : a*u = eps := div_mul_cancel₀ _ hu
    have top := ok a 0 (by rw [atTop, sub_zero, abs_of_nonneg he])
    have low := ok (-a) 0 (by rw [neg_mul,atTop,sub_zero,abs_neg,abs_of_nonneg he])
    rw [neg_mul] at low
    have bound : |a*v| ≤ tol := by
      have x := abs_le.mp top
      have y := abs_le.mp low
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    change eps*|v| ≤ tol*|u|
    calc
      eps*|v| = |a*v| * |u| := by
        have z := congrArg abs atTop
        rw [abs_mul, abs_of_nonneg he] at z
        rw [abs_mul, ← z]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right bound (abs_nonneg _)
  · rintro (hv|⟨hu,lim⟩)
    · refine ⟨fun _ => 0, ?_⟩
      intro a y _
      simp [show v = 0 from hv,ht]
    · have h : u ≠ 0 := hu
      change eps*|v| ≤ tol*|u| at lim
      refine ⟨fun y => y*v/u, ?_⟩
      intro a y near
      apply le_of_mul_le_mul_right _ (abs_pos.mpr h)
      rw [← abs_mul, sub_mul, div_mul_cancel₀ _ h, show a*v*u-y*v=(a*u-y)*v by ring,abs_mul]
      exact (mul_le_mul_of_nonneg_right near (abs_nonneg _)).trans lim

def form (a : ℝ) : Coeff := ⟨0, 2*a, 2*a, -2*a, -a, 0⟩

theorem realizes (a : ℝ) (p : Point) : value (form a) p = a * residual p := by
  rw [← as_form]
  simp [value, form, rival]
  ring

theorem fits (a : ℝ) : vanishes (form a) := by
  have h (p : Point) (zeroed : eqR (value rival p) zero) : eqR (value (form a) p) zero := by
    change value (form a) p = 0
    rw [realizes, ← as_form, show value rival p = 0 from zeroed, mul_zero]
  obtain ⟨ha,hb,hc,hd,he⟩ := rival_five
  exact ⟨h _ ha,h _ hb,h _ hc,h _ hd,h _ he⟩

theorem model_law : ModelLaw := by
  intro w v eps tol
  constructor
  · rintro ⟨read,ok⟩
    refine ⟨read, ?_⟩
    intro a y observed
    have h := ok (form a) y (fits a)
    rw [realizes, realizes] at h
    exact h observed
  · rintro ⟨read,ok⟩
    refine ⟨read,?_⟩
    intro q y five observed
    have eq (s : Point) : value q s = (-value q extra/2)*residual s := by
      have law : 2*value q s + value q extra * residual s = 0 := residual_law q five s
      linarith
    rw [eq] at observed ⊢
    exact ok _ _ observed

theorem transfer_law : TransferLaw := by
  intro w v eps tol he ht
  exact Iff.trans (model_law _ _ _ _) (sharp_law _ _ _ _ he ht)

theorem noisy_law : NoisyLaw := by
  intro w v eps h
  have pos : 0 < eps := h
  refine Iff.trans (transfer_law w v eps zero pos.le (le_refl _)) ?_
  refine Iff.trans ?_ (cone_law v)
  constructor
  · rintro (x|⟨_,y⟩)
    · exact x
    · by_contra bad
      have t : 0 < eps*|residual v| := mul_pos pos (abs_pos.mpr bad)
      have u : eps*|residual v| ≤ 0*|residual w| := y
      linarith
  · exact Or.inl

theorem eighty_one_law : EightyOneLaw := by
  intro eps tol he ht
  refine Iff.trans (transfer_law extra missed eps tol he ht) ?_
  have far : residual missed = 162 := by
    norm_num [SixPoints.residual, missed, edited, original, WindowBridge.RoomA.CircleOnly, WindowBridge.lastX]
  simp only [price, either, eqR, both, deny, leR, mul, mag, zero, multiple, at_extra, far]
  norm_num
  constructor <;> intro h <;> linarith

end OneMeter
