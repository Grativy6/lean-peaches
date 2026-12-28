import Pairs
namespace Clues
open TwoCovers ThreeCovers

/-- Use signs 1 through d*(2*h) as d disjoint blocks, reserving sign 0.
Photo i omits block i. -/
def stop (h i : Nat) := 2*(i*h)
def block (h i : Nat) : Mask := fun j => decide (stop h i < j ∧ j ≤ stop h (i+1))
def pool (h i : Nat) : Mask := fun j => decide (j=0 ∨ block h i j=true)
def photos (h d : Nat) : Album :=
  fun i j => decide (j ≤ stop h d ∧ block h i j=false)
def upto (a : Nat) : Mask := fun j => decide (j≤a)

theorem cost (h i : Nat) : stop h i=i*(2*h) := by
  unfold stop
  rw [← Nat.mul_assoc,← Nat.mul_assoc, Nat.mul_comm 2 i]
theorem stepStop (h i : Nat) : stop h (i+1)=stop h i+2*h := by
  rw [cost,cost,Nat.succ_mul]
theorem ordered {i j : Nat} (h : Nat) (L : i≤j) : stop h i≤stop h j := by
  rw [cost,cost];exact Nat.mul_le_mul_right _ L

variable {d h i j m : Nat}
theorem together (m h i : Nat) : paired m (pool h i) := by
  intro j _
  unfold pool block stop
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq];omega

theorem width_block (M : stop h (i+1)<m) : Width m (block h i)=2*h := by
  have E : Width m (upto (stop h i)) + Width m (block h i) = Width m (upto (stop h (i+1))) := by
    change sum m _ + sum m _ = sum m _
    rw [← sum_add]
    apply equal
    intro j _
    have := stepStop h i
    unfold upto block asN
    simp only [decide_eq_true_eq]
    (repeat' split) <;> omega
  have z := stepStop h i
  unfold upto at E
  rw [width_prefix,width_prefix] at E
  omega

theorem width_pool (M : stop h (i+1)<m) : Width m (pool h i)=2*h+1 := by
  have E : Width m (pool h i)=Width m (block h i)+Width m (upto 0) := by
    change sum m _ = sum m _ + sum m _
    rw [← sum_add]
    apply equal
    intro j _
    by_cases e : j=0
    · subst j;simp [pool,block,upto,asN]
    · simp [pool,upto,e,asN]
  rw [E,width_block M]
  unfold upto
  rw [width_prefix];omega

theorem width_photo (I : i<d) (M : stop h d<m) :
    Width m (photos h d i)+2*h=stop h d+1 := by
  have U := ordered h (show i+1≤d from I)
  have E : Width m (photos h d i) + Width m (block h i) = Width m (upto (stop h d)) := by
    change sum m _ + sum m _ = sum m _
    rw [← sum_add]
    apply equal
    intro j _
    unfold photos upto
    cases c : block h i j with
    | false => simp [asN]
    | true =>
      unfold block at c
      simp only [decide_eq_true_eq] at c
      simp [asN,show j ≤ stop h d by omega]
  rw [width_block (show stop h (i+1)<m by omega)] at E
  unfold upto at E
  rw [width_prefix] at E;omega

theorem unique_block {t : Nat} (x : block h i j=true) (y : block h t j=true) : i=t := by
  simp only [block,decide_eq_true_eq] at x y
  rcases Nat.lt_trichotomy i t with lt|eq|gt
  · have := ordered h (show i+1≤t from lt);omega
  · exact eq
  · have := ordered h (show t+1≤i from gt);omega

theorem hidden (h d i j : Nat) (I : i<d) (x : pool h i j=true) : Keep d (photos h d) i j=true := by
  apply (keep_iff ..).mpr
  intro t _ T
  have := ordered h (show i+1≤d from I)
  simp only [pool,decide_eq_true_eq] at x
  rcases x with rfl|x
  · simp [photos,block]
  · have e : block h t j=false := by
      cases y : block h t j with
      | false => rfl
      | true => exact (T (unique_block y x)).elim
    simp only [block,decide_eq_true_eq] at x
    simp [photos,e,show j ≤ stop h d by omega]

theorem covers_all (H : 0<h) (J : 0<j) (U : j≤stop h d) :
    ∃ i<d, block h i j=true := by
  let i := (j-1)/(2*h)
  have W : 0<2*h := by omega
  have I : i<d := (Nat.div_lt_iff_lt_mul W).mpr (by rw [← cost];omega)
  have l : i*(2*h) ≤ j-1 := Nat.div_mul_le_self (j-1) _
  have r : j-1 < i*(2*h)+2*h := Nat.lt_div_mul_add W
  exact ⟨i,I,by simp only [block,decide_eq_true_eq,stepStop,cost];omega⟩

theorem one (H : 0<h) (D : 0<d) (M : stop h d<m) :
    sole m d 0 (photos h d) := by
  refine ⟨by omega,fun j _ => ?_⟩
  rw [all_iff]
  constructor
  · intro F
    have u := F 0 D
    simp only [photos,decide_eq_true_eq] at u
    by_cases J : j=0
    · exact J
    obtain ⟨i,I,B⟩ := covers_all H (show 0<j by omega) u.1
    have := F i I
    simp [photos,B] at this
  · rintro rfl i _
    simp [photos,block]

theorem plan (e : Bool) (s : Nat) (H : 0<h) (D : 0<d) (M : stop h d<m) :
    leaks e m d h s 0 (photos h d) := by
  refine ⟨one H D M,?_⟩
  intro i I
  have sub := ordered h (show i+1≤d from I)
  have W : Width (stop h d+1) (pool h i) = 2*h+1 := width_pool (by omega)
  have x : strong m h s 0 (Keep d (photos h d) i) :=
    give s (by simp [pool] : pool h i 0=true) (together _ _ _) W M (fun j _ => hidden h d i j I)
  cases e
  · exact x.1
  · exact x

theorem sharp (e : Bool) (m d h s b : Nat) (D : 0<d) (H : 0<h) :
    can e m d h s b ↔ 1 + d*(2*h) ≤ m ∧ 1+d*(2*h) ≤ b + 2*h := by
  constructor
  · rintro ⟨a,f,L,T⟩
    have P := limits L
    have := P.2 0 D
    have B : Width m (f 0)≤b := T 0 D
    omega
  · rintro ⟨A,B⟩
    rw [← cost] at A B
    refine ⟨0,_,plan e s H D (by omega : stop h d<m),?_⟩
    intro i I
    change Width m (photos h d i)≤b
    have := width_photo (h:=h) (m:=m) I (by omega)
    omega
end Clues
