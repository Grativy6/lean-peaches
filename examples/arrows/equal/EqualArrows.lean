import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- The base uses exact integer pairs a+bφ. These are coordinates after
subtracting the common center (1,1,1). Bit zero denotes A. -/
namespace EqualArrows
abbrev C := ℤ × ℤ
abbrev V := C × C × C

def X : C := (1,0)
def T : C := (0,1)
def Z : C := (0,0)
def O : V := (X,X,X)
def seats : List V :=
  [(Z,X,T),(Z,X,-T),(T,Z,X),(-T,Z,X),(X,T,Z),(X,-T,Z)]

def read (m : Nat) : V := seats.zipIdx.foldl
  (fun v (q,i) => if m.testBit i then v + q else v) (-O)

def cyclic (a b : C) : List V :=
  [a,-a].flatMap fun y => [b,-b].flatMap fun z => [(Z,y,z),(z,Z,y),(y,z,Z)]
def corners : List V :=
  [T,-T].flatMap fun x => [T,-T].flatMap fun y => [T,-T].map fun z => (x,y,z)
def alternate : List V := corners.filter (fun p => p.1.2*p.2.1.2*p.2.2.2 > 0)
def realizes (ms : List Nat) (target : List V) : Bool :=
  let pts := ms.map read
  ms.all (fun m => 0 < m && m < 64) && pts.length == target.length &&
    pts.eraseDups.length == pts.length && target.all pts.contains && pts.all target.contains

def ico := [9,10,18,23,27,29,34,36,40,45,53,54]
def dode := [2,8,11,13,19,21,22,25,26,31,32,37,38,41,42,44,50,52,55,61]
def cube := [21,22,25,26,37,38,41,42]
def tetra := [21,26,38,41]

theorem twelve : realizes ico (cyclic T (T+X)) = true := by decide +kernel
theorem twenty : realizes dode (corners ++ cyclic (T+X) X) = true := by decide +kernel
theorem eight : realizes cube corners = true := by decide +kernel
theorem four : realizes tetra alternate = true := by decide +kernel

theorem first_face :
    read 15 = (-X,X,X) ∧ read 60 = (X,-X,X) ∧ read 51 = (X,X,-X) := by decide +kernel
theorem opposite : ((List.range 64).all fun m => read (63-m) == -read m) = true := by
  decide +kernel

noncomputable section
local notation "φ" => Real.goldenRatio
def val (a : C) : ℝ := a.1 + a.2*φ
def L : ℝ := φ+2
def square (v : V) : ℝ := (val v.1)^2 + (val v.2.1)^2 + (val v.2.2)^2

theorem linear (a b : C) : val (a+b) = val a + val b := by
  simp [val]
  ring

theorem base_equal (v : V) (h : v ∈ seats) : square v = L := by
  simp only [seats,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [square,val,L,X,T,Z] <;> linarith [Real.goldenRatio_sq]

/-- Take two parallel triangular faces p_i and W-p_i with p_i a
permutation of (-1,1,1,0). W=(x,y,z,h). After centering, the dot product
for the first and second axes is W²/4 - z - 1. -/
def dot12 (x y z h : ℝ) : ℝ :=
  (-1-x/2)*(1-x/2)+(1-y/2)*(-1-y/2)+(1-z/2)^2 + (h/2)^2

theorem chord (x y z h : ℝ) :
    dot12 x y z h = (x^2+y^2+z^2+h^2)/4 - z - 1 := by
  unfold dot12
  ring

theorem forced (x y z h : ℝ)
    (ab : dot12 x y z h = 0) (bc : dot12 y z x h = 0) (ca : dot12 z x y h = 0) :
    x=y ∧ y=z := by
  rw [chord] at ab bc ca
  constructor <;> linarith

theorem radial (a h : ℝ) (right : dot12 a a a h = 0) :
    (-1-a/2)^2 + 2*(1-a/2)^2 + (h/2)^2 = 4 := by
  unfold dot12 at right
  linarith

theorem flat (a : ℝ) : dot12 a a a 0 = 0 ↔ a=2 ∨ a= -2/3 := by
  rw [chord]
  constructor
  · intro e
    have r : (a-2)*(a+2/3) = 0 := by linarith
    rcases mul_eq_zero.mp r with h|h
    · left; linarith
    · right; linarith
  · rintro (rfl|rfl) <;> norm_num

/-- Two equal 3D arrows sum to (-2/3,-2/3,-2/3). -/
def shift : ℝ := Real.sqrt ((L-1/3)/2)

theorem equal_pair :
    (-1/3+shift)^2 + (-1/3-shift)^2 + (-1/3:ℝ)^2 = L ∧
    (-1/3+shift) + (-1/3-shift) = (-2/3:ℝ) ∧ dot12 (-2/3) (-2/3) (-2/3) 0 = 0 := by
  have p : 0 ≤ (L-1/3)/2 := by unfold L; linarith [Real.goldenRatio_pos]
  have r : shift^2 = (L-1/3)/2 := Real.sq_sqrt p
  exact ⟨by linarith,by ring,(flat _).mpr (Or.inr rfl)⟩

/-- The fourth component supplies the whole remaining squared length. -/
def a : ℝ := L/4-1
def H : ℝ := Real.sqrt (L-3*a^2)

theorem boost : 0 < L-3*a^2 := by
  unfold a L
  linarith [Real.goldenRatio_pos,Real.goldenRatio_sq]

theorem tilted :
    0 < H ∧ 3*a^2 + H^2 = L ∧ dot12 a a a H = 0 ∧ dot12 a a a 0 ≠ 0 := by
  have h : H^2 = L-3*a^2 := Real.sq_sqrt (le_of_lt boost)
  refine ⟨Real.sqrt_pos_of_pos boost,by linarith,?_,?_⟩
  · rw [chord]
    unfold a at *
    linarith
  · rw [chord]
    have f := boost
    unfold a at *
    linarith

end
end EqualArrows
