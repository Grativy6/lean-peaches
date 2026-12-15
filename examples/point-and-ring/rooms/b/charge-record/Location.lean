import Charge
import Mathlib.Analysis.InnerProductSpace.Basic
import CleanPeaches.Translation.Permits

/-! Geometric separation and the exact observation retained by the reader.
The heat-kernel estimates entering Geometry are derived separately. -/
noncomputable section
namespace RingLab.Charge
open MeasureTheory
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def Outside (r : ℝ) : Prop := r ≤ 1 ∨ 3 ≤ r

def Peak (v : ℝ → ℝ) (r : ℝ) : Prop :=
  0 ≤ r ∧ ∀ s, 0 ≤ s → |v s| ≤ |v r|

def Located (v : ℝ → ℝ) : Prop :=
  (∃ r, Peak v r) ∧ ∀ r, Peak v r → r ∈ Set.Ioo (1 : ℝ) 3

def Separates (L Q : E) : Prop :=
  ∃ l : ℝ, 0 < l ∧ ‖L - l • Q‖ < 0.958 - 0.01 * l

theorem margin {L Q X : E} (unit : ‖X‖ ≤ 1) (readout : 0.958 < ⟪L,X⟫)
    (sep : Separates L Q) : 0.01 < ⟪Q,X⟫ := by
  obtain ⟨l,hl,hd⟩ := sep
  have h := ((real_inner_le_norm (L-l • Q) X).trans
    (mul_le_of_le_one_right (norm_nonneg _) unit)).trans_lt hd
  rw [inner_sub_left, real_inner_smul_left] at h
  apply lt_of_mul_lt_mul_left _ hl.le
  linarith only [h,readout]

/-- This is the squared inequality checked on the finite intervals.
The tail uses a direct triangle bound. -/
theorem squared {L Q : E} {l : ℝ} (h : 0 < l) (c : 0 < 0.958 - 0.01*l)
    (ok : ‖L‖^2 - 2*l*⟪L,Q⟫ + l^2*‖Q‖^2 < (0.958 - 0.01*l)^2) :
    Separates L Q := by
  refine ⟨l,h,?_⟩
  have d : ‖L - l • Q‖^2 < (0.958 - 0.01*l)^2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos h, mul_pow]
    linarith only [ok]
  nlinarith only [d,c,norm_nonneg (L-l • Q)]

/-- X and v share a sign choice, made after locating the contact.
Here v is the loaded signed speed and R its family of free representers. -/
theorem beats {L X : E} {R : ℝ → E} {v : ℝ → ℝ} {u r : ℝ}
    (unit : ‖X‖ ≤ 1) (strong : 0.969 < |u|)
    (drift : |u| - ⟪L,X⟫ ≤ 0.0103)
    (err : ∀ s, 0 ≤ s → |v s - ⟪R s,X⟫| ≤ 0.005)
    (hr : 0 ≤ r)
    (p : Separates L (R 2 - R r)) (n : Separates L (R 2 - -R r)) :
    |v r| < |v 2| := by
  have h : 0.958 < ⟪L,X⟫ := by linarith
  have plus := margin unit h p
  have minus := margin unit h n
  rw [inner_sub_left] at plus
  rw [inner_sub_left, inner_neg_left] at minus
  have et := (abs_le.mp (err 2 (by norm_num))).1
  obtain ⟨el,er⟩ := abs_le.mp (err r hr)
  apply lt_of_lt_of_le _ (le_abs_self (v 2))
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

theorem band {v : ℝ → ℝ} (cont : ContinuousOn v (Set.Icc 1 3))
    (beat : ∀ r, 0 ≤ r → Outside r → |v r| < |v 2|) : Located v := by
  have mem : (2 : ℝ) ∈ Set.Icc (1 : ℝ) 3 := by constructor <;> norm_num
  obtain ⟨r,hr,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨2,mem⟩ cont.abs
  constructor
  · refine ⟨r,le_trans (by norm_num : (0:ℝ) ≤ 1) hr.1,?_⟩
    intro s hs
    by_cases h : s ∈ Set.Icc (1:ℝ) 3
    · exact hmax h
    · have ho : Outside s := by
        simp only [Set.mem_Icc, not_and] at h
        unfold Outside
        exact or_iff_not_imp_left.mpr fun h' => (lt_of_not_ge (h (le_of_not_ge h'))).le
      exact le_trans (beat s hs ho).le (hmax mem)
  · intro s hs
    have h : ¬ Outside s := fun ho => (beat s hs.1 ho).not_ge (hs.2 2 (by norm_num))
    exact ⟨lt_of_not_ge (fun a => h (.inl a)), lt_of_not_ge (fun a => h (.inr a))⟩

/-- A contact can determine the sign convention. Only magnitudes are used
when making a claim about the actual velocity f. -/
def Geometry (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ (L X : E) (R : ℝ → E) (v : ℝ → ℝ),
    ‖X‖ ≤ 1 ∧ |u| - ⟪L,X⟫ ≤ 0.0103 ∧
    (∀ s, 0 ≤ s → |v s| = |f s|) ∧
    (∀ s, 0 ≤ s → |v s - ⟪R s,X⟫| ≤ 0.005) ∧
    ∀ s, 0 ≤ s → Outside s →
      Separates L (R 2 - R s) ∧ Separates L (R 2 - -R s)

theorem locate {T : Type*} [MeasurableSpace T] {μ : Measure T} {u : T → ℝ}
    {first last A D gain : ℝ} {f : ℝ → ℝ}
    (meter : Meter first last A D gain) (pass : Pass first last)
    (sq : Integrable (fun t => u t ^ 2) μ)
    (mass : Integrable (fun _ : T => (1 : ℝ)) μ)
    (base : (∫ _ : T, (1 : ℝ) ∂μ) = A)
    (work : (∫ t, u t ^ 2 ∂μ) = D)
    (cont : ContinuousOn f (Set.Icc 1 3))
    (shape : ∀ t, Geometry E (u t) f) : Located f := by
  obtain ⟨pos,paid⟩ := payment meter pass
  obtain ⟨t,strong⟩ := contact sq mass base work pos paid
  obtain ⟨L,X,R,v,unit,drift,same,err,bounds⟩ := shape t
  apply band cont
  intro r hr ho
  obtain ⟨p,n⟩ := bounds r hr ho
  rw [← same r hr, ← same 2 (by norm_num)]
  exact beats unit strong drift err hr p n

/-- Keeping the earlier mark can permit a positive conclusion that the
last display by itself leaves open. W includes the possible meter errors. -/
theorem retained {W : Type*} {first last : W → ℝ} {f : W → ℝ → ℝ}
    {x y : W} (valid : ∀ z, Pass (first z) (last z) → Located (f z))
    (yes : Pass (first x) (last x)) (matchLast : last y = last x)
    (miss : ¬ Located (f y)) :
    CleanPeaches.Layer.Permits last first (fun z => Located (f z)) x ∧
    CleanPeaches.Layer.OpenAt last (fun _ => ()) (fun z => Located (f z)) x := by
  refine ⟨fun z e d => valid z (by rw [e, d]; exact yes), ?_, ?_⟩
  · exact fun h => miss (h y matchLast rfl)
  · exact fun h => h x rfl rfl (valid x yes)

#print axioms squared
#print axioms margin
#print axioms beats
#print axioms band
#print axioms locate
#print axioms retained
end RingLab.Charge
