import Mathlib.Tactic

/-! A real angular offset moves with bounded drift. Recover the exact
endpoint interval of a consistent history, even when all readings share
one moving dial. All angles are unwrapped and measured in radians. -/
noncomputable section
namespace RingLab.Drift

def rate (w : ℝ) (f : ℝ → ℝ) := ∀ s t, |f s - f t| ≤ w * |s-t|

def fits {ι : Type} (t y e : ι → ℝ) (f : ℝ → ℝ) :=
  ∀ i, |f (t i) - y i| ≤ e i

def possible {ι : Type} (w T x : ℝ) (t y e : ι → ℝ) (d : ℝ) :=
  ∃ f : ℝ → ℝ, rate w f ∧ fits t y e f ∧ |f T| ≤ x ∧ f T = d

variable {ι : Type} {t y e : ι → ℝ} {f g : ℝ → ℝ} {w T x d : ℝ}

private theorem max_rate (p : rate w f) (q : rate w g) :
    rate w (fun s => max (f s) (g s)) := by
  intro s t
  obtain ⟨a,b⟩ := abs_le.mp (p s t)
  obtain ⟨c,k⟩ := abs_le.mp (q s t)
  rw [abs_le]
  constructor
  · rw [neg_le_sub_iff_le_add]
    apply max_le <;> linarith [le_max_left (f s) (g s), le_max_right (f s) (g s)]
  · rw [sub_le_iff_le_add]
    apply max_le <;> linarith [le_max_left (f t) (g t), le_max_right (f t) (g t)]

private theorem min_rate (p : rate w f) (q : rate w g) :
    rate w (fun s => min (f s) (g s)) := by
  intro s t
  obtain ⟨a,b⟩ := abs_le.mp (p s t)
  obtain ⟨c,k⟩ := abs_le.mp (q s t)
  rw [abs_le]
  constructor
  · rw [neg_le_sub_iff_le_add,← min_add_add_right]
    apply le_min <;> linarith [min_le_left (f t) (g t),min_le_right (f t) (g t)]
  · rw [sub_le_iff_le_add,← min_add_add_left]
    apply le_min <;> linarith [min_le_left (f s) (g s),min_le_right (f s) (g s)]

private theorem cone (hw : 0≤w) (d T : ℝ) :
    rate w (fun s => d - w*|T-s|) ∧ rate w (fun s => d + w*|T-s|) := by
  have diff (a b : ℝ) : |w*|T-a| - w*(|T-b|)| ≤ w*|a-b| := by
    rw [←mul_sub,abs_mul,abs_of_nonneg hw]
    apply mul_le_mul_of_nonneg_left _ hw
    exact (abs_abs_sub_abs_le_abs_sub _ _).trans_eq
      (by rw [show T-a-(T-b)=b-a by ring,abs_sub_comm])
  constructor
  · intro a b
    rw [show d-w*|T-a|-(d-w*|T-b|) = -(w*|T-a|-w*|T-b|) by ring,abs_neg]
    exact diff a b
  · intro a b
    rw [show d+w*|T-a|-(d+w*|T-b|) = w*|T-a|-w*|T-b| by ring]
    exact diff a b

theorem endpoint (hw : 0≤w) (old : rate w f) (ok : fits t y e f) :
    possible w T x t y e d ↔ |d| ≤ x ∧ ∀ i, |d-y i| ≤ e i + w*|T-t i| := by
  constructor
  · rintro ⟨g,r,p,h,rfl⟩
    refine ⟨h,fun i => ?_⟩
    have u := abs_le.mp (r T (t i))
    have v := abs_le.mp (p i)
    rw [abs_le]
    constructor <;> linarith
  rintro ⟨prior,h⟩
  let low := fun s => d-w*|T-s|
  let high := fun s => d+w*|T-s|
  let g := fun s => max (low s) (min (high s) (f s))
  obtain ⟨l,u⟩ := cone hw d T
  have final : g T = d := by simp [g,low,high]
  refine ⟨g,max_rate l (min_rate u old),?_,by rwa [final],final⟩
  intro i
  have a := abs_le.mp (h i)
  have b := abs_le.mp (ok i)
  unfold g low high
  rw [abs_le,le_sub_iff_add_le,sub_le_iff_le_add]
  constructor
  · exact le_max_of_le_right (le_min (by linarith) (by linarith))
  · exact max_le (by linarith) (min_le_of_right_le (by linarith))

/-- At the all-zero transcript there is no combining gain. Every endpoint
inside the smallest inflated error bar has a single realizing path. -/
theorem zero_record (hw : 0≤w) (he : ∀ i,0≤e i) :
    possible w T x t (fun _ => 0) e d ↔
      |d| ≤ x ∧ ∀ i, |d| ≤ e i + w*|T-t i| := by
  have p : rate w (fun _ => 0) := by
    intro a b; simp only [sub_self,abs_zero];positivity
  have h : fits t (fun _ => 0) e (fun _ => 0) := by simpa [fits]
  simpa using (endpoint (T:=T) (x:=x) (d:=d) hw p h)


variable [Fintype ι]

def caps (w T x : ℝ) (t e : ι → ℝ) :=
  insert x (Finset.univ.image (fun i => e i + w*|T-t i|))

def radius (w T x : ℝ) (t e : ι → ℝ) :=
  (caps w T x t e).min' ⟨x,Finset.mem_insert_self ..⟩

theorem winner : radius w T x t e = x ∨
    ∃ i, e i + w*|T-t i| = radius w T x t e := by
  have h : radius w T x t e ∈ caps w T x t e := Finset.min'_mem _ _
  simpa [caps] using h

theorem zero_interval (hw : 0≤w) (he : ∀ i, 0≤e i) :
    possible w T x t (fun _ => 0) e d ↔ |d| ≤ radius w T x t e := by
  rw [zero_record hw he]
  constructor
  · rintro ⟨hx,h⟩
    rcases winner (w:=w) (T:=T) (x:=x) (t:=t) (e:=e) with a|⟨i,b⟩
    · rwa [a]
    · rw [←b];exact h i
  intro h
  have lower (y : ℝ) (hy : y ∈ caps w T x t e) : |d| ≤ y :=
    h.trans (Finset.min'_le _ _ hy)
  refine ⟨lower _ (Finset.mem_insert_self ..),fun i => lower _ ?_⟩
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)

#print axioms winner
#print axioms zero_interval

#print axioms endpoint
#print axioms zero_record
end RingLab.Drift
