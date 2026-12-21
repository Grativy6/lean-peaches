import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
No rational sign reading on all three shells. This module formalizes the
real-coordinate contradiction, including arbitrary orthogonal changes of
frame via their norm equalities. The reduction from rational measurements
to the two real rows is given in the accompanying note.
-/
noncomputable section
namespace ThreeShells
abbrev Row := ℝ × ℝ × ℝ

def sq (v : Row) : ℝ := v.1^2 + v.2.1^2 + v.2.2^2
def mix (s t : ℝ) (u v : Row) : Row :=
  (s*u.1+t*v.1, s*u.2.1+t*v.2.1, s*u.2.2+t*v.2.2)
def X (u v : Row) := mix 1 1 u v
def P (s : ℝ) (u v : Row) := mix ((s-1)/2) ((-s-1)/2) u v
def L (s : ℝ) (u v : Row) := mix ((s+1)/2) ((-s+1)/2) u v

/-- Opposite representatives of a signed cube. -/
def Box (x : Row) : Prop :=
  (x.1 + x.2.1 + x.2.2)^2 = 1 ∧ (x.1 + x.2.1 - x.2.2)^2 = 1 ∧
  (x.1 - x.2.1 + x.2.2)^2 = 1 ∧ (x.1 - x.2.1 - x.2.2)^2 = 1

/-- The six lines of three signed coordinate rectangles. -/
def Rect (x y : Row) : Prop :=
  (x.1+y.2.1)^2 = 1 ∧ (x.1-y.2.1)^2 = 1 ∧
  (x.2.1+y.2.2)^2 = 1 ∧ (x.2.1-y.2.2)^2 = 1 ∧
  (x.2.2+y.1)^2 = 1 ∧ (x.2.2-y.1)^2 = 1

theorem box_total {x : Row} (h : Box x) : sq x = 1 := by
  obtain ⟨a,b,c,d⟩ := h
  unfold sq
  linarith

theorem rectangle_total {x y : Row} (h : Rect x y) : sq x + sq y = 3 := by
  obtain ⟨a,b,c,d,e,f⟩ := h
  unfold sq
  linarith

theorem d_identity {s : ℝ} (hs : s^2 = 5) (u v : Row) :
    4*sq (X u v) + 2*(sq (P s u v) + sq (L s u v)) = 10*(sq u + sq v) := by
  have scale : sq (mix 1 (-1) u v) * (s^2 - 5) = 0 := by rw [hs]; ring
  simp only [sq,X,L,P,mix] at scale ⊢
  linear_combination scale

/-- The sum of the six squared readings, divided by two, is determined
by the lengths of the two rows separately. -/
theorem i_identity {s : ℝ} (hs : s^2 = 5) (u v : Row) :
    4*(sq (P s u v) + sq (X u v)) = (10-2*s)*sq u + (10+2*s)*sq v := by
  have scale : sq (mix 1 (-1) u v) * (s^2 - 5) = 0 := by rw [hs]; ring
  simp only [sq,X,P,mix] at scale ⊢
  linear_combination scale

theorem c_identity {s : ℝ} (hs : s^2 = 5) (u v : Row) :
    sq (mix 3 2 (P s u v) (X u v)) + 3*sq (P s u v) + 14*sq (X u v)
       = 30*(sq u + sq v) := by
  have scale : sq (mix 1 (-1) u v) * (s^2 - 5) = 0 := by rw [hs]; ring
  simp only [sq,X,P,mix] at scale ⊢
  linear_combination 3 * scale

theorem minus_one {s : ℝ} (hs : s^2 = 5) (d d' i i' c c' : Row)
    (h₁ : sq d = sq i) (h₂ : sq d' = sq i') (h₃ : sq d = sq c) (h₄ : sq d' = sq c')
    (hd : Box (X d d')) (hr : Rect (P s d d') (L s d d'))
    (hi : Rect (P s i i') (X i i')) (hc : Box (P s c c')) :
    sq (mix 3 2 (P s c c') (X c c')) = -1 := by
  have S := d_identity hs d d'
  rw [box_total hd,rectangle_total hr,h₃,h₄] at S
  have I := i_identity hs i i'
  rw [rectangle_total hi,← h₁,← h₂,h₃,h₄,← i_identity hs c c'] at I
  linarith [box_total hc,c_identity hs c c']

theorem impossible {s : ℝ} (hs : s^2 = 5) (d d' i i' c c' : Row)
    (h₁ : sq d = sq i) (h₂ : sq d' = sq i') (h₃ : sq d = sq c) (h₄ : sq d' = sq c')
    (hd : Box (X d d')) (hr : Rect (P s d d') (L s d d'))
    (hi : Rect (P s i i') (X i i')) (hc : Box (P s c c')) : False := by
  have h := minus_one hs d d' i i' c c' h₁ h₂ h₃ h₄ hd hr hi hc
  have nn (v : Row) : 0 ≤ sq v := add_nonneg
    (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
  exact (by linarith [nn (mix 3 2 (P s c c') (X c c'))])
/- The last shifted-center check, with the axes in cyclic order.
(a,b) means a + b φ. -/
abbrev Q := Int × Int
abbrev Pt := Q × Q × Q
def Q.plus (p q : Q) : Q := (p.1 + q.1,p.2 + q.2)
def Q.times (p q : Q) : Q :=
  (p.1*q.1 + p.2*q.2,p.1*q.2 + p.2*q.1 + p.2*q.2)
def dot (u v : Pt) : Q :=
  Q.plus (Q.times u.1 v.1) (Q.plus (Q.times u.2.1 v.2.1) (Q.times u.2.2 v.2.2))

def ray (i : Fin 5) : Pt :=
  match i.val with
  | 0 => ((1,0),(0,0),(-2,1))
  | 1 => ((1,-1),(1,-1),(1,-1))
  | 2 => ((1,-1),(-1,1),(-1,1))
  | 3 => ((1,0),(0,0),(2,-1))
  | _ => ((0,0),(2,-1),(1,0))

def compatible (i j : Fin 5) : Bool :=
  dot (ray i) (ray j) == (2,-1) || dot (ray i) (ray j) == (-2,1)

theorem five_lengths : ∀ i, dot (ray i) (ray i) = (6,-3) := by decide +kernel

theorem five_cycle : ∀ i j, compatible i j = true ↔
    (i.val + 1) % 5 = j.val ∨ (j.val + 1) % 5 = i.val := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem not_even_three : ∀ i j k, compatible i j = true → compatible i k = true →
    compatible j k = false := by decide +kernel

theorem no_four (i j k l : Fin 5) :
    ¬ (compatible i j = true ∧ compatible i k = true ∧ compatible i l = true ∧
       compatible j k = true ∧ compatible j l = true ∧ compatible k l = true) := by
  rintro ⟨a,b,_,c,_,_⟩
  have bad := not_even_three i j k a b
  rw [c] at bad
  contradiction

/-- Evaluation in the real quadratic field. -/
def val (t : ℝ) (x : Q) : ℝ := x.1 + x.2*t

theorem evaluate_add (t : ℝ) (x y : Q) :
    val t (Q.plus x y) = val t x + val t y := by
  simp only [val,Q.plus,Int.cast_add]
  ring

theorem evaluate_product (t : ℝ) (ht : t^2=t+1) (x y : Q) :
    val t (Q.times x y) = val t x * val t y := by
  simp only [val,Q.times,Int.cast_add,Int.cast_mul]
  linear_combination -(x.2:ℝ)*(y.2:ℝ)*ht

/-- Orient the five axes so one cap has a common height. -/
def Q.neg (p : Q) : Q := (-p.1, -p.2)
def selectEnd (i : Fin 5) : Pt :=
  let v := ray i
  if i.val = 0 ∨ i.val = 2 then v else (v.1.neg, v.2.1.neg, v.2.2.neg)
def gap (v w : Pt) : Pt :=
  (v.1.plus w.1.neg, v.2.1.plus w.2.1.neg, v.2.2.plus w.2.2.neg)
def normal : Pt := ((0,0), (1,0), (1,-1))
def chord (i j : Fin 5) : Q :=
  let d := gap (selectEnd i) (selectEnd j)
  dot d d

theorem face_plane : ∀ i, dot (selectEnd i) normal = (-3,2) := by decide +kernel

theorem face_chords : ∀ i j, chord i j =
    if i = j then (0,0) else if compatible i j then (8,-4) else (4,0) := by
  decide +kernel

theorem matching_ruler (t : ℝ) (ht : t^2 = t+1) :
    val t (8,-4) = (2*(t-1))^2 := by
  simp only [val, Int.cast_ofNat, Int.cast_neg]
  linear_combination -4 * ht

theorem evaluate_negative (t : ℝ) (x : Q) :
    val t x.neg = - val t x := by
  simp only [val,Q.neg,Int.cast_neg]
  ring

end ThreeShells
