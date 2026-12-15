import Ridge

/-! Normalize the nominal middle speed and h to one. The variable
a is twice the error radius. There is no statistical independence. -/
noncomputable section
namespace RingLab.Probe.Band
open Finset

def charge (a : ℝ) := 4/a^2

structure Array (I : Type) where
  p : I → Circle
  a : I → ℝ
  pos : ∀ i, 0 < a i

variable {I J K : Type} {A : Array I} {B : Array J} {C : Array K} {d D : ℝ}

def bill [Fintype I] (A : Array I) : ℝ := ∑ i, charge (A.a i)

def cost [Fintype I] [Fintype J] [Fintype K] (A : Array I) (B : Array J) (C : Array K) :=
  bill A + bill B + bill C

def loss (A : Array I) (i : I) (z : Circle) := A.a i + 4*dist (A.p i) z

def Covers (A : Array I) (B : Array J) (d : ℝ) :=
  ∀ z : Circle, ∃ i j, loss A i z + loss B j z < d

/-- The alternative is consistent with some admissible nominal
record iff the two error intervals intersect at each chosen point. -/
def Compatible (A : Array I) (u : ℝ) (f : Circle → ℝ) :=
  Regular 4 f ∧ ∀ i, |f (A.p i)-u| ≤ A.a i

theorem record_iff {f : Circle → ℝ} {u : ℝ} :
    Compatible A u f ↔ Regular 4 f ∧
      ∃ y : I → ℝ, ∀ i, |y i - u| ≤ A.a i/2 ∧ |y i - f (A.p i)| ≤ A.a i/2 := by
  constructor
  · rintro ⟨r,ok⟩
    refine ⟨r,fun i ↦ (u+f (A.p i))/2,fun i ↦ ?_⟩
    obtain ⟨a,b⟩ := abs_le.mp (ok i)
    rw [abs_le,abs_le];constructor <;> constructor <;> linarith
  rintro ⟨r,y,ok⟩
  refine ⟨r,fun i ↦ ?_⟩
  obtain ⟨a,b⟩ := ok i
  rw [abs_le] at a b ⊢
  constructor <;> linarith

theorem certifies (h : Covers A B d) {u : ℝ} {f g : Circle → ℝ}
    (hf : Compatible A u f) (hg : Compatible B (u-d) g) (z : Circle) :
    g z < f z := by
  obtain ⟨i,j,sep⟩ := h z
  have outer := hg.1 z (B.p j)
  rw [dist_comm] at outer
  unfold loss at sep
  linarith [(abs_le.mp (hf.2 i)).1,(abs_le.mp (hg.2 j)).2,hf.1 (A.p i) z]

def dent (r : ℝ) (z x : Circle) := max 0 (r-4*dist x z)

theorem dent_slopes (r : ℝ) (z x y : Circle) :
    dent r z x ≤ dent r z y + 4*dist x y := by
  have a : 0 ≤ dent r z y := le_max_left _ _
  have b : r-4*dist y z ≤ dent r z y := le_max_right _ _
  exact max_le (add_nonneg a (by positivity))
    (by linarith [dist_triangle y x z,dist_comm x y])

theorem dent_small {r : ℝ} {z : Circle} (h : ∀ i, r ≤ loss A i z) (i : I) :
    0 ≤ dent r z (A.p i) ∧ dent r z (A.p i) ≤ A.a i := by
  have a := h i
  unfold loss at a
  exact ⟨le_max_left _ _,max_le (A.pos _).le (by linarith)⟩

/-- The unsuccessful transcript is fixed before selecting a missing
angle. Each measured value is as close as possible to the other side. -/
theorem collision [Fintype I] (hd : 0<d) (fail : ¬Covers A B d) (u : ℝ) :
    ∃ f g z, Compatible A u f ∧ Compatible B (u-d) g ∧ f z=g z ∧
      (∀ x, u-d ≤ g x ∧ g x ≤ f x) ∧
      (∀ i, |(u-A.a i/2)-f (A.p i)| ≤ A.a i/2) ∧
      (∀ j, |(u-d+B.a j/2)-g (B.p j)| ≤ B.a j/2) := by
  unfold Covers at fail
  push Not at fail
  obtain ⟨z,miss⟩ := fail
  classical
  let vals := insert d (univ.image fun i ↦ loss A i z)
  have ne : vals.Nonempty := ⟨d,mem_insert_self _ _⟩
  let r := vals.min' ne
  have mem : r=d ∨ ∃ i, loss A i z=r := by
    simpa only [vals,mem_insert,mem_image,mem_univ,true_and] using (min'_mem vals ne)
  have rp : 0 ≤ r := by
    rcases mem with eq|⟨i,eq⟩
    · rw [eq];exact hd.le
    rw [←eq]
    exact add_nonneg (A.pos _).le (by positivity)
  have cap : r ≤ d := min'_le _ _ (mem_insert_self _ _)
  have lo (k) : r ≤ loss A k z :=
    min'_le _ _ (mem_insert_of_mem (mem_image_of_mem _ (mem_univ k)))
  have hi (j) : d-r ≤ loss B j z := by
    rcases mem with eq|⟨i,eq⟩
    · rw [eq,sub_self];exact add_nonneg (B.pos _).le (by positivity)
    linarith [miss i j]
  let f := fun x ↦ u - dent r z x
  let g := fun x ↦ u-d + dent (d-r) z x
  refine ⟨f,g,z,⟨?_,?_⟩,⟨?_,?_⟩,?_,?_,?_,?_⟩
  · intro x y;unfold f;linarith [dent_slopes r z y x,dist_comm x y]
  · intro k;unfold f;rw [abs_le];constructor <;> linarith [dent_small lo k]
  · intro x y;unfold g;linarith [dent_slopes (d-r) z x y]
  · intro j;unfold g;rw [abs_le];constructor <;> linarith [dent_small hi j]
  · simp [f,g,dent,max_eq_right rp,max_eq_right (sub_nonneg.mpr cap)]
  · intro x
    have nonneg : 0 ≤ dent (d-r) z x := le_max_left _ _
    have left : dent r z x ≤ r := max_le rp (by linarith [dist_nonneg (x:=x) (y:=z)])
    have right : dent (d-r) z x ≤ d-r := max_le (sub_nonneg.mpr cap)
      (by linarith [dist_nonneg (x:=x) (y:=z)])
    unfold f g
    constructor <;> linarith
  · intro k;unfold f;rw [abs_le];constructor <;> linarith [dent_small lo k]
  intro j;unfold g;rw [abs_le];constructor <;> linarith [dent_small hi j]

theorem exact_test [Fintype I] (hd : 0<d) (u : ℝ) :
    Covers A B d ↔ ∀ f g, Compatible A u f → Compatible B (u-d) g → ∀ z, g z<f z := by
  refine ⟨fun cover _ _ a b ↦ certifies cover a b,?_⟩
  intro all
  by_contra fail
  obtain ⟨f,g,z,hf,hg,eq,_⟩ := collision hd fail u
  exact (all f g hf hg z).ne eq.symm

#print axioms record_iff
#print axioms collision
#print axioms exact_test
end RingLab.Probe.Band
