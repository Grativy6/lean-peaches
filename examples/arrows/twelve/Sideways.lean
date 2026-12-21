import Twelve
import Mathlib.Algebra.Module.Prod
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/- The horizontal parts have the same denominator 12 as all constant
   coordinates. The diagonal direction is (1,1,1), without normalization. -/
noncomputable section
namespace Twelve
abbrev Space := ℝ × ℝ × ℝ
def ev (x : C) : ℝ := x.1 + x.2.1 * Real.sqrt 5 + x.2.2 * Real.sqrt 2
def value (y : Q) : ℝ := y.1 + y.2.1 * Real.sqrt 5 + y.2.2.1 * Real.sqrt 2 +
  y.2.2.2 * Real.sqrt 5 * Real.sqrt 2
def norm (x : Space) : ℝ := x.1^2+x.2.1^2+x.2.2^2
def horizontal (x : Space) : Prop := x.1+x.2.1+x.2.2=0
def geom (x : V) : Space := (ev x.1, ev x.2.1, ev x.2.2)
def openMark (A B : Space) (x : Mark) : Space :=
  geom x.1 + (x.2.1 : ℝ) • A + (x.2.2 : ℝ) • B
def actual (A B : Space) (x : Mark) : Space := (1/12 : ℝ) • openMark A B x
def target : ℝ := 360 + 72*Real.sqrt 5
def left (x : C) : ℝ := target - 3*(ev x)^2

theorem reads_add (x y : C) : ev (plus x y) = ev x + ev y := by
  simp only [ev,plus,Int.cast_add]
  ring

theorem reads_neg (x : C) : ev (neg x) = -ev x := by
  simp only [ev,neg,Int.cast_neg]
  ring

theorem reads_square (x : C) : ev x ^ 2 = value (square x) := by
  have h₁ : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h₂ : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [ev,value,square,Int.cast_add,Int.cast_ofNat,Int.cast_mul]
  linear_combination (x.2.1:ℝ)^2 * h₁ + (x.2.2:ℝ)^2 * h₂

theorem reads_norm (x : V) : norm (geom x) = value (mag x) := by
  simp only [geom,norm,reads_square]
  simp only [value,mag,addQ,Int.cast_add]
  ring

theorem actual_sum (A B : Space) (x y : Mark) :
    actual A B (sum x y) = actual A B x + actual A B y := by
  ext <;> simp [actual,openMark,geom,sum,add,reads_add] <;> ring

theorem actual_just (A B : Space) (v : V) :
    actual A B (just v) = (1/12 : ℝ) • geom v := by
  simp [actual,openMark,just]

theorem scale_norm (k : ℝ) (P : Space) : norm (k • P) = k^2 * norm P := by
  simp [norm]
  ring

theorem actual_edge (A B : Space) (x y : V) (h : d2 x y = (576,0,0,0)) :
    norm (actual A B (just x) - actual A B (just y)) = 4 := by
  have q : geom (add x (rev y)) = geom x - geom y := by
    ext <;> simp [geom,add,rev,reads_add,reads_neg,sub_eq_add_neg]
  rw [actual_just,actual_just,← smul_sub,scale_norm,← q,reads_norm]
  unfold d2 at h
  rw [h]
  norm_num [value]

theorem triangle_bounds :
    500 < left u ∧ left u < 530 ∧ 320 < left v ∧ left v < 370 ∧
    455 < left w ∧ left w < 500 := by
  have a : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have b : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have ha := Real.sqrt_nonneg (5:ℝ)
  have hb := Real.sqrt_nonneg (2:ℝ)
  have l : (223:ℝ)/100 < Real.sqrt 5 := by nlinarith
  have h : Real.sqrt 5 < (224:ℝ)/100 := by nlinarith
  have j : (141:ℝ)/100 < Real.sqrt 2 := by nlinarith
  have k : Real.sqrt 2 < (142:ℝ)/100 := by nlinarith
  have m : 0 < ev u ∧ ev u < 1 := by norm_num [ev,u]; constructor <;> linarith
  have n : 15/2 < ev v ∧ ev v < 8 := by norm_num [ev,v]; constructor <;> linarith
  have o : 3 < ev w ∧ ev w < 4 := by norm_num [ev,w]; linarith
  have t : 520 < target ∧ target < 522 := by unfold target; constructor <;> linarith
  unfold left
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> nlinarith [m.1,m.2,n.1,n.2,o.1,o.2,t.1,t.2]

theorem close_triangle (a b c : ℝ) (ha : 0<a) (hh : (c-a-b)^2 < 4*a*b) :
    ∃ A B : Space, horizontal A ∧ horizontal B ∧ norm A=a ∧ norm B=b ∧ norm (-A-B)=c := by
  let t := Real.sqrt (a/2)
  have ht : 0<t := Real.sqrt_pos.2 (by linarith)
  have h₁ : t^2=a/2 := Real.sq_sqrt (by linarith)
  let s := (c-a-b)/(4*t)
  have h₂ : 4*t*s = c-a-b := by unfold s; field_simp
  have h₃ : 0 < b-2*s^2 := by
    have m : (4*t*s)^2=8*a*s^2 := by rw [mul_pow,mul_pow,h₁]; ring
    rw [← h₂,m] at hh
    exact pos_of_mul_pos_right (a:=4*a) (by linarith) (by linarith)
  let r := Real.sqrt ((b-2*s^2)/6)
  have h₄ : r^2=(b-2*s^2)/6 := Real.sq_sqrt (by linarith)
  refine ⟨(t,-t,0),(s+r,-s+r,-2*r),?_,?_,?_,?_,?_⟩
  · unfold horizontal; ring
  · unfold horizontal; ring
  · unfold norm; linarith
  · unfold norm; linarith
  · simp [norm]; linarith

theorem horizontal_parts :
    ∃ A B : Space, horizontal A ∧ horizontal B ∧ norm A=left u ∧
      norm B=left v ∧ norm (-A-B)=left w := by
  obtain ⟨a,b,c,d,e,f⟩ := triangle_bounds
  apply close_triangle
  · linarith
  · nlinarith [mul_pos (show 0 < left u-500 by linarith) (show 0 < left v-320 by linarith),
              mul_pos (show 0 < left w-left u-left v+445 by linarith)
                (show 0 < 445-(left w-left u-left v) by linarith)]

theorem diagonal_norm (x : C) (A : Space) (h : horizontal A) (l : norm A=left x) :
    norm (geom (diag x) + A)=target ∧ norm (geom (diag (neg x)) + A)=target := by
  simp only [diag,geom,reads_neg]
  unfold left norm at l
  unfold horizontal at h
  constructor <;> simp [norm] <;> nlinarith [congrArg (fun v => 2 * (ev x) * v) h]

theorem realize : ∃ A B : Space, ∀ t ∈ arrows, norm (actual A B t) = target / 144 := by
  obtain ⟨A,B,ah,bh,a,b,c⟩ := horizontal_parts
  have ch : horizontal (-A-B) := by
    simp [horizontal] at ah bh ⊢
    linarith
  have A0 := diagonal_norm u A ah a
  have B0 := diagonal_norm v B bh b
  have C0 := diagonal_norm w (-A-B) ch c
  simp only [sub_eq_add_neg] at C0
  refine ⟨A,B,?_⟩
  intro t ht
  unfold actual
  rw [scale_norm]
  suffices norm (openMark A B t)=target by rw [this]; ring
  rcases List.mem_append.mp ht with h|h
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
    have q := List.all_eq_true.mp first_six.1 v hv
    have g : mag v=(360,72,0,0) := by simpa using q
    simp only [openMark,just,Int.cast_zero,zero_smul,add_zero,reads_norm,g]
    norm_num [value,target]
  · simp [extra] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [openMark,add_assoc] <;>
      first | exact A0.1 | exact A0.2 | exact B0.1 | exact B0.2 | exact C0.1 | exact C0.2

def chosen (A B : Space) (m : Nat) : Space :=
  arrows.zipIdx.foldl (fun acc (x,i) =>
    if m.testBit i then acc + actual A B x else acc) 0

theorem fold_transfer (A B : Space) (m : Nat) (xs : List (Mark × Nat)) (s : Mark) :
    actual A B (xs.foldl (fun acc u => if m.testBit u.2 then sum acc u.1 else acc) s) =
    xs.foldl (fun acc u => if m.testBit u.2 then acc + actual A B u.1 else acc) (actual A B s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons y ys ih =>
    rw [List.foldl_cons,List.foldl_cons,ih]
    split <;> simp [actual_sum]

theorem selection (A B : Space) (m : Nat) : actual A B (selected m) = chosen A B m := by
  have hz : actual A B (just (diag z)) = 0 := by
    ext <;> simp [actual_just,geom,diag,z,ev]
  unfold selected chosen
  rw [fold_transfer,hz]

theorem centered_sum (A B : Space) (m : Nat) :
    chosen A B m - actual A B (just center) = actual A B (corner m) := by
  rw [← selection,corner,actual_sum,sub_eq_add_neg]
  congr 1
  ext <;> simp [actual_just,geom,rev,reads_neg]

theorem all_corners_real : ∃ A B : Space,
    (∀ t ∈ arrows, norm (actual A B t) = target/144) ∧
    (∀ m ∈ Twelve.all, 0 < m ∧ m < 4096 ∧
       chosen A B m - actual A B (just center) = (1/12:ℝ) • geom (corner m).1) := by
  obtain ⟨A,B,h⟩ := realize
  refine ⟨A,B,h,?_⟩
  intro m hm
  have ok : Twelve.all.all (fun i => 0 < i && i < 4096) = true := by decide +kernel
  have hm' : 0 < m ∧ m < 4096 := by simpa using List.all_eq_true.mp ok m hm
  have hs : (corner m).2 = (0,0) := by simpa using List.all_eq_true.mp fifty.2 m hm
  have hc : corner m = just (corner m).1 := Prod.ext rfl hs
  refine ⟨hm'.1,hm'.2,?_⟩
  rw [centered_sum]
  exact (congrArg (actual A B) hc).trans (actual_just _ _ _)

end Twelve
