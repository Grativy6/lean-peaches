import Equalize

/-! The three trace comparison is sharp for bracketing *all* radial
maximizers under weak unimodality. At a tie build a profile with a flat top. -/
noncomputable section
namespace RingLab.Probe.Band

abbrev Profile := ℝ → Circle → ℝ

def Allowed (f : Profile) :=
  Continuous (Function.uncurry f) ∧ (∀ r, 0≤r → ∀ z, 0≤f r z) ∧
  (∀ z, f 0 z=0) ∧ ∃ ρ, (∀ z, 0≤ρ z) ∧ SinglePeak f ρ

def Inside (f : Profile) :=
  ∀ z r, 0≤r → (∀ t, 0≤t → f t z ≤ f r z) → 1<r ∧ r<3

def ramp (x : ℝ) := min 1 (max 0 x)

def through (a b c : Circle → ℝ) (r : ℝ) (z : Circle) :=
  ramp r * c z + ramp (r-1)*(a z-c z) -
  ramp (r-2)*(a z-b z) - ramp (r-3)*b z

theorem samples (a b c : Circle → ℝ) :
    through a b c 2=a ∧ through a b c 3=b ∧ through a b c 1=c ∧
    (∀ z, through a b c 0 z=0) ∧ (∀ r≥4, ∀ z, through a b c r z=0) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · ext;norm_num [through,ramp]
  · ext;norm_num [through,ramp]
  · ext;norm_num [through,ramp]
  · intro z;norm_num [through,ramp]
  intro r h z
  have top (x : ℝ) (hx : 1≤x) : ramp x=1 := min_eq_left (hx.trans (le_max_right _ _))
  rw [through,top _ (by linarith),top _ (by linarith),top _ (by linarith),top _ (by linarith)]
  ring

theorem peaks {a b c : Circle → ℝ}
    (left : ∀ z, 0≤c z ∧ c z≤a z) (right : ∀ z, 0≤b z ∧ b z≤a z) :
    SinglePeak (through a b c) (fun _ ↦ 2) := by
  have inc : Monotone ramp := monotone_const.min (monotone_const.max monotone_id)
  have bottom (x : ℝ) (h : x≤0) : ramp x=0 := by unfold ramp;rw [max_eq_left h];norm_num
  have top (x : ℝ) (h : 1≤x) : ramp x=1 := min_eq_left (h.trans (le_max_right _ _))
  intro z x y _ xy
  obtain ⟨pl,cl⟩ := left z
  obtain ⟨pr,br⟩ := right z
  constructor
  · intro h
    change y≤2 at h
    unfold through
    rw [bottom (x-2) (by linarith),bottom (x-3) (by linarith),
        bottom (y-2) (by linarith),bottom (y-3) (by linarith)]
    linarith [mul_le_mul_of_nonneg_right (inc xy) pl,
      mul_le_mul_of_nonneg_right (inc (show x-1≤y-1 by linarith)) (sub_nonneg.mpr cl)]
  intro h
  change 2≤x at h
  unfold through
  rw [top x (by linarith),top (x-1) (by linarith),top y (by linarith),top (y-1) (by linarith)]
  linarith [mul_le_mul_of_nonneg_right (inc (show x-2≤y-2 by linarith)) (sub_nonneg.mpr br),
    mul_le_mul_of_nonneg_right (inc (show x-3≤y-3 by linarith)) pr]

theorem reg_cont {a : Circle → ℝ} (r : Regular 4 a) : Continuous a := by
  apply LipschitzWith.continuous (K:=4)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq,abs_le]
  push_cast
  constructor <;> linarith [r x y,r y x,dist_comm x y]

theorem fits {a b c : Circle → ℝ} (ha : Regular 4 a) (hb : Regular 4 b) (hc : Regular 4 c)
    (left : ∀ z, 0≤c z ∧ c z≤a z) (right : ∀ z, 0≤b z ∧ b z≤a z) :
    Allowed (through a b c) := by
  have shape := peaks left right
  obtain ⟨_,_,_,zero,last⟩ := samples a b c
  refine ⟨?_,?_,zero,fun _ ↦ 2,by intro;norm_num,shape⟩
  · have ca := reg_cont ha
    have cb := reg_cont hb
    have cc := reg_cont hc
    unfold Function.uncurry through ramp
    fun_prop
  intro r hr z
  rcases le_total r 2 with h|h
  · exact (zero z).symm.le.trans ((shape z 0 r le_rfl hr).1 h)
  have high : 4≤max 4 r := le_max_left _ _
  exact (last _ high z).symm.le.trans ((shape z r _ hr (le_max_right 4 r)).2 h)

theorem excluded {a b c : Circle → ℝ} (left : ∀ z, 0≤c z ∧ c z≤a z)
    (right : ∀ z, 0≤b z ∧ b z≤a z) (z : Circle) (tie : a z=b z ∨ a z=c z) :
    ¬Inside (through a b c) := by
  intro ok
  have shape := peaks left right
  obtain ⟨one,two,three,_⟩ := samples a b c
  have high (r : ℝ) (hr : 0≤r) : through a b c r z ≤ a z := by
    conv => rhs;rw [←one]
    rcases le_total r 2 with h|h
    · exact (shape z _ _ hr h).1 le_rfl
    exact (shape z _ _ (by norm_num) h).2 le_rfl
  rcases tie with eq|eq
  · exact (lt_irrefl _) (ok z 3 (by norm_num) (fun r hr ↦ by rw [two,←eq];exact high r hr)).2
  exact (lt_irrefl _) (ok z 1 (by norm_num) (fun r hr ↦ by rw [three,←eq];exact high r hr)).1

theorem bracket_of_wins {f : Profile} (h : Allowed f)
    (out : ∀ z, f 3 z < f 2 z) (inside : ∀ z, f 1 z < f 2 z) : Inside f := by
  obtain ⟨_,_,_,ρ,_,shape⟩ := h
  intro z r hr peak
  have a : 1 < ρ z := lt_of_not_ge fun e ↦
    (inside z).not_ge ((shape z 1 2 (by norm_num) (by norm_num)).2 e)
  have b : ρ z < 3 := lt_of_not_ge fun e ↦
    (out z).not_ge ((shape z 2 3 (by norm_num) (by norm_num)).1 e)
  exact ⟨lt_of_not_ge (fun e ↦ (inside z).not_ge
    ((peak 2 (by norm_num)).trans ((shape z r 1 hr e).1 a.le))),
    lt_of_not_ge (fun e ↦ (out z).not_ge
    ((peak 2 (by norm_num)).trans ((shape z 3 r (by norm_num) e).2 b.le)))⟩

#print axioms peaks
#print axioms fits
#print axioms excluded
#print axioms bracket_of_wins
end RingLab.Probe.Band
