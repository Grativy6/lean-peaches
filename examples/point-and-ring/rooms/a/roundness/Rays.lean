import Roof

/-! Two indistinguishable profiles on any finite list of rays.
One varies peak height alone, the other varies peak location alone. -/
noncomputable section
namespace RingLab.Probe.Round
open Finset

def opposite (z : Circle) := (((1:ℝ)/2 : ℝ) : Circle)+z

theorem apart (z : Circle) : dist (opposite z) z=1/2 := by
  rw [opposite,dist_eq_norm,add_sub_cancel_right,AddCircle.norm_half_period_eq]
  norm_num

def clip (z : Circle) (a r : ℝ) (y : Circle) := 1-a+min r (4*dist y z)
def scale (z : Circle) (a : ℝ) := clip z a a

theorem clip_slope (z : Circle) (a r : ℝ) : Regular 4 (clip z a r) := by
  have constant : Regular 4 (fun _ ↦ r) :=
    fun _ _ ↦ le_add_of_nonneg_right (by positivity)
  intro x y
  have eq := notch constant (by norm_num) z x y
  unfold clip
  dsimp only [cone] at eq
  linarith

variable {a b c μ : ℝ} {z : Circle}

theorem scale_range (ha : 0≤a) (z x : Circle) :
    1-a≤scale z a x ∧ scale z a x≤1 := by
  have lo : 0≤min a (4*dist x z) := le_min ha (by positivity)
  unfold scale clip
  constructor <;> linarith [min_le_left a (4*dist x z)]

theorem near_point (ha : 0≤a) (z : Circle) : scale z a z=1-a := by
  simp [scale,clip,min_eq_right ha]

theorem far_point (cap : a≤2) (z : Circle) : scale z a (opposite z)=1 := by
  unfold scale clip
  rw [apart,min_eq_left (by linarith)];ring

theorem same_ray {g k : Circle → ℝ} {x : Circle} (a1 : g x=1) (a2 : k x=1) (hc : 1≤c)
    {r : ℝ} (hr : 0≤r) : roof g k c r x=ref r := by
  rw [roof,a1,a2,mul_one,max_eq_left]
  apply le_trans _ (tent_le hr)
  rcases le_total r 2 with h|h
  · rw [abs_of_nonpos (by linarith : r-2≤0)]
    exact (min_le_left _ _).trans (by nlinarith)
  rw [abs_of_nonneg (by linarith : 0≤r-2)]
  exact (min_le_right _ _).trans (by nlinarith)

theorem no_circle {v : Field} {ρ : Circle → ℝ} (h : Crest v ρ)
    (x y : Circle) (diff : ρ x≠ρ y ∨ v (ρ x) x≠v (ρ y) y) : ¬Perfect v := by
  rintro ⟨r,pos,all⟩
  have same (z : Circle) : r=ρ z := by
    have best := crest_best h z pos.le
    exact best.2 (best.1.antisymm (all z _ z (by linarith [(h.2 z).1])))
  have heights : v r x=v r y := (all y _ x pos.le).antisymm (all x _ y pos.le)
  rcases diff with bad|bad
  · exact bad ((same x).symm.trans (same y))
  exact bad (by rw [←same x,←same y];exact heights)

def dim (z : Circle) (a : ℝ) := roof (scale z a) (scale z a) 1
def bent (z : Circle) (a : ℝ) := roof (scale z a) (fun x ↦ 2-scale z a x) 1

theorem dim_bound (z : Circle) (p : 0<a) (q : a<1) :
    Bounds 0 (scale z a) (scale z a) :=
  ⟨clip_slope z a a,clip_slope z a a,
    fun x ↦ by linarith [(scale_range p.le z x).1],
    fun x ↦ (scale_range p.le z x).2,fun _ ↦ le_rfl,
    by intro;simp,fun x ↦ by unfold height;linarith [(scale_range p.le z x).2]⟩

theorem bent_bound (z : Circle) (p : 0<a) (q : a<1) :
    Bounds 0 (scale z a) (fun x ↦ 2-scale z a x) := by
  have g := dim_bound z p q
  refine ⟨g.reg,?_,g.gt,g.le,?_,?_,?_⟩
  · intro x y;linarith [g.reg y x,dist_comm x y]
  · intro x;linarith [g.le x]
  · intro x;linarith [g.gt x]
  intro x
  simp [height]

/-- At r=2 the full angular profiles also agree with each other.
The first has constant peak radius. The second has constant peak height. -/
theorem split (z : Circle) (p : 0<a) (q : a<1) :
    Admits 0 (dim z a) ∧ Admits 0 (bent z a) ∧
    ¬Perfect (dim z a) ∧ ¬Perfect (bent z a) ∧
    (∀ x, dim z a 2 x=bent z a 2 x) ∧
    Crest (dim z a) (fun _ ↦ 2) ∧
    Crest (bent z a) (fun x ↦ 3-scale z a x) ∧
    ∀ x, bent z a (3-scale z a x) x=1 := by
  have d := dim_bound z p q
  have e := bent_bound z p q
  have r1 : peak (scale z a) (scale z a) 1=(fun _ ↦ 2) := by funext x;unfold peak;ring
  have r2 : peak (scale z a) (fun x ↦ 2-scale z a x) 1=(fun x ↦ 3-scale z a x) := by
    funext x;unfold peak;ring
  refine ⟨valid d le_rfl,valid e le_rfl,?_,?_,?_,?_,?_,?_⟩
  · apply no_circle (turns d le_rfl) z (opposite z)
    right
    rw [top d le_rfl,top d le_rfl,height,height,near_point p.le,far_point (by linarith : a≤2)]
    linarith
  · apply no_circle (turns e le_rfl) z (opposite z)
    left
    rw [r2]
    dsimp
    rw [near_point p.le,far_point (by linarith : a≤2)]
    linarith
  · intro x
    rw [dim,bent,below d le_rfl _ (by norm_num) le_rfl,below e le_rfl _ (by norm_num) le_rfl]
  · rw [←r1];exact turns d le_rfl
  · rw [←r2];exact turns e le_rfl
  intro x
  have t := top e le_rfl x
  rw [r2] at t
  exact t.trans (by unfold height;ring)

theorem unseen {N : ℕ} (angles : Fin N → Circle) :
    ∃ z a, 0<a ∧ a<1 ∧ ∀ i r, 0≤r →
      dim z a r (angles i)=ref r ∧ bent z a r (angles i)=ref r := by
  obtain ⟨L,f,large,reg,_,samples,z,zero⟩ :=
    invisible angles (show (0:ℝ)<1 by norm_num)
  let a := min (1/2) (4/L)
  refine ⟨z,a,by unfold a;positivity,lt_of_le_of_lt (min_le_left _ _) (by norm_num),?_⟩
  intro i r hr
  have sep := reg (angles i) z
  rw [samples,zero,zero_add] at sep
  have gap : a≤4*dist (angles i) z :=
    (min_le_right _ _).trans ((div_le_iff₀ large).mpr (by nlinarith))
  have flat : scale z a (angles i)=1 := by unfold scale clip;rw [min_eq_left gap];ring
  exact ⟨same_ray flat flat le_rfl hr,same_ray flat
    (show 2-scale z a (angles i)=1 by rw [flat];norm_num) le_rfl hr⟩

#print axioms same_ray
#print axioms no_circle
#print axioms split
#print axioms unseen
end RingLab.Probe.Round
