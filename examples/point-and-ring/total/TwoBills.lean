import MissingPeak

/-! Closure of finite mixtures and their energy pairing. We now keep the
whole time-dependent angular speed, not just the slice at time three. -/
noncomputable section
namespace RingLab.Mixture
open Real Set MeasureTheory
abbrev Flow := ℝ → ℝ → ℝ

def Realized (F : Flow) : Prop :=
  ∃ (ι : Type) (fi : Fintype ι) (c a : ι → ℝ), (∀ i, 0<a i) ∧ F = @g ι fi c a (1/2)

def classic (t : ℝ) := ω 1 (width 2 (1/2) t)

theorem realized_classic : Realized classic := by
  refine ⟨Unit,inferInstance,fun _ => 1,fun _ => 2,fun _ => by norm_num,?_⟩
  funext t q
  simp [g,classic]

theorem lift_slice {Q : ℝ → ℝ} (hq : Achieved Q) : ∃ F, Realized F ∧ F 3=Q := by
  obtain ⟨ι,fi,c,a,p,rfl⟩ := hq
  exact ⟨_,⟨ι,fi,c,a,p,rfl⟩,rfl⟩

variable {F G H : Flow} {t : ℝ}

theorem plus (f : Realized F) (h : Realized H) : Realized (F+H) := by
  classical
  obtain ⟨ι,fi,c,a,p,rfl⟩ := f
  obtain ⟨κ,fj,b,s,q,rfl⟩ := h
  refine ⟨ι ⊕ κ,inferInstance,Sum.elim c b,Sum.elim a s,?_,?_⟩
  · rintro (i|j)
    · exact p i
    exact q j
  funext t x
  simp [g,Fintype.sum_sum_type]

theorem times (m : ℝ) (f : Realized F) : Realized (m • F) := by
  obtain ⟨ι,fi,c,a,p,rfl⟩ := f
  refine ⟨ι,fi,fun i => m*c i,a,p,?_⟩
  funext t x
  simp only [Pi.smul_apply,smul_eq_mul,g,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold ω;ring

def dot (F G : Flow) (t : ℝ) := pairing (F t) (G t)
def energyAt (F : Flow) (t : ℝ) := dot F F t
def overlap (F : Flow) (t : ℝ) := dot classic F t

theorem integrable (ht : 0≤t) (f : Realized F) (h : Realized H) :
    IntegrableOn (fun r => π*r^3*F t (r^2)*H t (r^2)) (Ioi (0:ℝ)) := by
  obtain ⟨ι,fi,c,a,p,rfl⟩ := f
  obtain ⟨κ,fj,b,s,q,rfl⟩ := h
  let row (i : ι) (j : κ) (r : ℝ) :=
    π*r^3*ω (c i) (width (a i) (1/2) t) (r^2)*ω (b j) (width (s j) (1/2) t) (r^2)
  have eq (r : ℝ) : π*r^3*g c a (1/2) t (r^2)*g b s (1/2) t (r^2) =
      ∑ i, ∑ j, row i j r := by
    unfold g row
    conv => lhs;lhs;rw [Finset.mul_sum]
    rw [Finset.sum_mul_sum]
  simp_rw [eq]
  exact integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ =>
    (cross _ _ (positive (p i) (by norm_num) ht) (positive (q j) (by norm_num) ht)).1))

theorem comm (F G : Flow) (t : ℝ) : dot F G t = dot G F t := by
  unfold dot pairing
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun _ => by ring

theorem right_add (ht : 0≤t) (f : Realized F) (g : Realized G) (h : Realized H) :
    dot F (G+H) t = dot F G t + dot F H t := by
  unfold dot pairing
  simp only [Pi.add_apply,mul_add]
  exact integral_add (integrable ht f g) (integrable ht f h)

theorem right_scale (F H : Flow) (t m : ℝ) : dot F (m • H) t = m*dot F H t := by
  unfold dot pairing
  rw [←integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun _ => by simp only [Pi.smul_apply,smul_eq_mul];ring

theorem affine (ht : 0≤t) (f : Realized F) (g : Realized G) (h : Realized H) (s : ℝ) :
    dot F (G+s • H) t = dot F G t + s*dot F H t := by
  rw [right_add ht f g (times s h),right_scale]

theorem expand (ht : 0≤t) (f : Realized F) (h : Realized H) (s : ℝ) :
    energyAt (F+s • H) t = energyAt F t + 2*s*dot F H t + s^2*energyAt H t := by
  rw [energyAt,affine ht (plus f (times s h)) f h,comm _ F,comm (F+s • H) H,
    affine ht f f h,affine ht h f h,comm H F,energyAt,energyAt]
  ring

theorem nonnegative (F : Flow) (t : ℝ) : 0≤energyAt F t := by
  unfold energyAt dot pairing
  apply setIntegral_nonneg measurableSet_Ioi
  intro r hr
  have h : 0<r := hr
  rw [mul_assoc (π*r^3),←sq]
  positivity

theorem null_energy (ht : 0≤t) (h : Realized H) (zero : energyAt H t=0) :
    overlap H t=0 := by
  by_contra ne
  let s := -(energyAt classic t+1)/(2*overlap H t)
  have e := nonnegative (classic+s • H) t
  rw [expand ht realized_classic h,zero] at e
  change 0 ≤ energyAt classic t+2*s*overlap H t+s^2*0 at e
  have a : 2*s*overlap H t= -(energyAt classic t+1) := by
    unfold s;field_simp
  rw [a] at e
  linarith

theorem both_bills (h : Realized H)
    (positive : 0<overlap H 0 + overlap H 3)
    (matchup : overlap H 0 * energyAt H 3 = overlap H 3 * energyAt H 0) :
    ∃ s : ℝ, s ≠ 0 ∧ energyAt (classic+s • H) 0 = energyAt classic 0 ∧
      energyAt (classic+s • H) 3 = energyAt classic 3 := by
  have pos : energyAt H 0+energyAt H 3 ≠ 0 := by
    intro z
    have h0 := nonnegative H 0
    have h3 := nonnegative H 3
    have a := null_energy (t:=0) le_rfl h (by linarith)
    have b := null_energy (t:=3) (by norm_num) h (by linarith)
    linarith
  let s := -(2*(overlap H 0+overlap H 3))/(energyAt H 0+energyAt H 3)
  have e : s*(energyAt H 0+energyAt H 3) = -(2*(overlap H 0+overlap H 3)) :=
    div_mul_cancel₀ _ pos
  refine ⟨s,div_ne_zero (neg_ne_zero.mpr (mul_pos two_pos positive).ne') pos,?_,?_⟩
  · have eq : s*energyAt H 0 = -(2*overlap H 0) := by
      apply mul_right_cancel₀ pos
      linear_combination (energyAt H 0)*e + 2*matchup
    rw [expand le_rfl realized_classic h]
    unfold overlap at eq
    linear_combination s * eq
  have eq : s*energyAt H 3 = -(2*overlap H 3) := by
    apply mul_right_cancel₀ pos
    linear_combination (energyAt H 3)*e - 2*matchup
  rw [expand (by norm_num) realized_classic h]
  unfold overlap at eq
  linear_combination s * eq

theorem mixed_overlap (g : Realized G) (h : Realized H) (ht : 0≤t) (s : ℝ) :
    overlap (G+s • H) t = overlap G t + s*overlap H t :=
  affine ht realized_classic g h s

theorem choose_direction (g : Realized G) (h : Realized H)
    (g0 : 0<overlap G 0) (g3 : 0<overlap G 3)
    (h0 : 0<overlap H 0) (h3 : overlap H 3<0) :
    ∃ r s : ℝ, s ≠ 0 ∧
      energyAt (classic+s • (G+r • H)) 0 = energyAt classic 0 ∧
      energyAt (classic+s • (G+r • H)) 3 = energyAt classic 3 := by
  let l := -(overlap G 0)/overlap H 0
  let u := -(overlap G 3)/overlap H 3
  have neg : l<0 := div_neg_of_neg_of_pos (neg_neg_of_pos g0) h0
  have pos : 0<u := div_pos_of_neg_of_neg (neg_neg_of_pos g3) h3
  let d (r : ℝ) := overlap (G+r • H) 0*energyAt (G+r • H) 3 -
    overlap (G+r • H) 3*energyAt (G+r • H) 0
  have full (r : ℝ) : 0 < overlap (G+r • H) 0 + overlap (G+r • H) 3 ∨
      r<l ∨ u<r := by
    by_cases a : r<l
    · exact Or.inr (Or.inl a)
    by_cases b : u<r
    · exact Or.inr (Or.inr b)
    have lo : -(overlap G 0) ≤ r*overlap H 0 := (div_le_iff₀ h0).mp (le_of_not_gt a)
    have hi : -(overlap G 3) ≤ r*overlap H 3 := (le_div_iff_of_neg h3).mp (le_of_not_gt b)
    left
    rw [mixed_overlap g h le_rfl,mixed_overlap g h (by norm_num)]
    rcases le_total 0 r with hr|hr
    · linarith [mul_nonneg hr h0.le]
    linarith [mul_nonneg_of_nonpos_of_nonpos hr h3.le]
  have dl : d l ≤ 0 := by
    have zero : l*overlap H 0 = -overlap G 0 := div_mul_cancel₀ _ h0.ne'
    unfold d
    rw [mixed_overlap g h le_rfl, zero,add_neg_cancel,zero_mul,
      mixed_overlap g h (by norm_num),zero_sub]
    exact neg_nonpos.mpr (mul_nonneg (add_pos g3 (mul_pos_of_neg_of_neg neg h3)).le (nonnegative _ _))
  have du : 0 ≤ d u := by
    have zero : u*overlap H 3 = -overlap G 3 := div_mul_cancel₀ _ h3.ne
    unfold d
    rw [mixed_overlap g h (by norm_num : (0:ℝ)≤3),zero,add_neg_cancel,zero_mul,
      mixed_overlap g h le_rfl,sub_zero]
    exact mul_nonneg (add_pos g0 (mul_pos pos h0)).le (nonnegative _ _)
  have co : ContinuousOn d (Icc l u) := by
    unfold d
    simp_rw [mixed_overlap g h le_rfl,mixed_overlap g h (by norm_num : (0:ℝ)≤3),
      expand le_rfl g h,expand (by norm_num : (0:ℝ)≤3) g h]
    fun_prop
  obtain ⟨r,⟨a,b⟩,eq⟩ := intermediate_value_Icc (neg.trans pos).le co
    (show (0:ℝ) ∈ Icc _ _ from ⟨dl,du⟩)
  have both := (full r).resolve_right (not_or.mpr ⟨not_lt_of_ge a,not_lt_of_ge b⟩)
  exact ⟨r,both_bills (plus g (times r h)) both (sub_eq_zero.mp eq)⟩

end RingLab.Mixture
