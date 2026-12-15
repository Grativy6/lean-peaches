import Rate

/-! Three declared speed profiles. One added reading can decide perfection
on this finite board. It does not give a test for the full model. -/
noncomputable section
namespace RingLab.Probe.Round.Cards
open Real

def reference : Field := circle
def faded := dim 0 (1/4)
def bentOut := bent 0 (1/4)

def Listed (v : Field) := v=reference ∨ v=faded ∨ v=bentOut

theorem meaning :
    Perfect reference ∧ ¬Perfect faded ∧ ¬Perfect bentOut ∧
    (∀ x, faded 2 x=bentOut 2 x) ∧
    reference 2 0=1 ∧ faded 2 0=3/4 ∧ bentOut 2 0=3/4 := by
  obtain ⟨_,_,notOne,notTwo,same,_⟩ := split 0 (a:=1/4) (by norm_num) (by norm_num)
  have v : faded 2 0=3/4 := by
    rw [faded,dim,below (dim_bound _ (by norm_num : (0:ℝ)<1/4) (by norm_num)) le_rfl _
      (by norm_num) le_rfl,values.2,near_point (by norm_num)]
    norm_num
  exact ⟨(nominal le_rfl).2,notOne,notTwo,same,values.2,v,(same 0).symm.trans v⟩

theorem bound {r : ℝ} (hr : 0≤r) (x : Circle) :
    0≤ref r-faded r x ∧ ref r-faded r x≤1/4 := by
  have g := scale_range (by norm_num : (0:ℝ)≤1/4) 0 x
  have h : faded r x=ref r * scale 0 (1/4) x := by
    apply max_eq_left
    have le := mul_le_mul_of_nonneg_right (tent_le hr)
      (show 0≤scale 0 (1/4) x by linarith [g.1])
    have d := mul_le_of_le_one_right (abs_nonneg (r-2)) g.2
    rcases le_total r 2 with low|high
    · rw [abs_of_nonpos (by linarith : r-2≤0)] at le d
      exact (min_le_left _ _).trans (by nlinarith)
    rw [abs_of_nonneg (by linarith : 0≤r-2)] at le d
    exact (min_le_right _ _).trans (by nlinarith)
  rw [h]
  exact ⟨sub_nonneg.mpr (mul_le_of_le_one_right (ref_nonneg hr) g.2),
    by nlinarith [mul_le_of_le_one_left (sub_nonneg.mpr g.2) (ref_max hr),g.1]⟩

def CanCheck (E : ℝ) :=
  ∃ (n : ℕ) (r : Fin n → ℝ) (p : Fin n → Circle) (J : Fin n → ℝ),
    (∀ i, 0≤r i) ∧ (∀ i, 0<J i) ∧ (∑ i, J i) ≤ E ∧
    ∀ v, Listed v → ∀ y : Fin n → ℝ,
      (∀ i, |y i - ref (r i)|≤1/√(J i)) →
      (∀ i, |y i - v (r i) (p i)|≤1/√(J i)) → Perfect v

theorem price (E : ℝ) : CanCheck E ↔ 64<E := by
  constructor
  · rintro ⟨n,r,p,J,rp,jp,cap,ask⟩
    by_contra! small
    have room (i : Fin n) : 1/8≤1/√(J i) := by
      have le := Finset.single_le_sum (f:=J) (fun i _ ↦ (jp i).le) (Finset.mem_univ i)
      have s : √(J i)≤8 := (Real.sqrt_le_left (by norm_num)).mpr (by linarith)
      exact one_div_le_one_div_of_le (Real.sqrt_pos_of_pos (jp i)) s
    let y := fun i ↦ ref (r i)-1/8
    apply meaning.2.1
    apply ask faded (.inr (.inl rfl)) y
    · intro i;unfold y;rw [abs_le];constructor <;> linarith [room i]
    intro i
    have diff := bound (rp i) (p i)
    unfold y;rw [abs_le];constructor <;> linarith [room i,diff.1,diff.2]
  intro high
  have pos : 0<E := by linarith
  have root : 8<√E := by
    have := Real.sqrt_pos_of_pos pos
    nlinarith [Real.sq_sqrt pos.le]
  have e := one_div_lt_one_div_of_lt (by norm_num : (0:ℝ)<8) root
  refine ⟨1,fun _ ↦ 2,fun _ ↦ 0,fun _ ↦ E,by intro;norm_num,fun _ ↦ pos,by simp,?_⟩
  intro v listed y good fits
  have a : |y 0-1|≤1/√E := by simpa only [values.2] using good 0
  have b : |y 0-v 2 0|≤1/√E := fits 0
  rcases listed with rfl|rfl|rfl
  · exact meaning.1
  · rw [meaning.2.2.2.2.2.1] at b
    linarith [(abs_le.mp a).1,(abs_le.mp b).2]
  rw [meaning.2.2.2.2.2.2] at b
  linarith [(abs_le.mp a).1,(abs_le.mp b).2]

#print axioms meaning
#print axioms bound
#print axioms price
end RingLab.Probe.Round.Cards
