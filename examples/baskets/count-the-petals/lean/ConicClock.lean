import FourSigns
import ImageForm
noncomputable section
namespace ConicClock
open ClockAlgebra ClockRank Crossings FourSigns ImageForm
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192


def stride (p d : Q) (s t : K) :=
  val p t*val d s - val p s*val d t

def surface (p q d : Q) (x y : K) :=
  equation (perp q d) (perp d p) (perp p q) x y 1

def outline (p q d : Q) :=
  partDisc (perp q d) (perp d p)

def regular (p q d : Q) :=
  fullDet (perp q d) (perp d p) (perp p q)

def Rising (p d : Q) := ∀ s t : K, 0≤s → s<t → t≤1 → 0 < stride p d s t
def Allowed (p q d : Q) := Legal d ∧ Rising p d ∧ Rising q d
def Drawn (p q d : Q) :=
  regular p q d ≠ 0 ∧ ∀ t : K, 0≤t → t≤1 → surface p q d (ratio p d t) (ratio q d t) = 0
def Hyper (p q d : Q) := Drawn p q d ∧ 0 < outline p q d
def Oval (p q d : Q) := Drawn p q d ∧ outline p q d < 0

theorem drawing_law (p q d : Q) (h : Legal d) (v : volume p q d ≠ 0) :
    Drawn p q d := by
  constructor
  · unfold regular
    rw [determinant_law,cofactor_law]
    have z := mul_pos (mul_self_pos.mpr v) (mul_self_pos.mpr v)
    linarith
  · intro t lo hi
    have nt := (h t lo hi).ne'
    apply mul_right_cancel₀ nt
    apply mul_right_cancel₀ nt
    unfold surface ratio
    rw [←scaling_law, div_mul_cancel₀ _ nt, div_mul_cancel₀ _ nt,one_mul,image_law]
    ring

theorem outline_law (p q d : Q) :
    outline p q d = volume p q d*volume p q d*area d := by
  unfold outline
  rw [infinity_law,scale_law]

theorem side_law (d : Q) (a : 0 < qa d) (b : val d 2000 < 0) : 0 < area d := by
  have t := mul_neg_of_pos_of_neg a b
  have u := sq_nonneg (qa d + 1000*qb d)
  unfold val at t
  unfold area
  nlinarith

theorem span_law (p q d : Q) (h : Rising p d) (l : chord p q d 0 < 0)
    (m : 0 < chord p q d (1/2)) (r : chord p q d 1 < 0) : volume p q d ≠ 0 := by
  have a := mul_neg_of_pos_of_neg (h 0 (1/2) (by norm_num) (by norm_num) (by norm_num)) r
  have b := mul_neg_of_pos_of_neg (h (1/2) 1 (by norm_num) (by norm_num) (by norm_num)) l
  have c := mul_pos (h 0 1 (by norm_num) (by norm_num) (by norm_num)) m
  intro z
  have e : stride p d 0 (1/2)*chord p q d 1 + stride p d (1/2) 1*chord p q d 0 -
      stride p d 0 1*chord p q d (1/2) = 25000 * volume p q d := by
    unfold stride chord val volume inner3 perp
    simp only [qa,qb,qc,mkQ];ring
  rw [z] at e
  linarith only [a,b,c,e]

theorem fit_law (p q d : Q) (ok : Allowed p q d) (l : chord p q d 0 < 0)
    (m : 0 < chord p q d (1/2)) (r : chord p q d 1 < 0) (b : val d 2000 < 0) :
    Hyper p q d := by
  have v := span_law _ _ _ ok.2.1 l m r
  refine ⟨drawing_law _ _ _ ok.1 v,?_⟩
  rw [outline_law]
  exact mul_pos (mul_self_pos.mpr v) (side_law d (by simpa [val] using ok.1 0 le_rfl (by norm_num)) b)
end ConicClock
