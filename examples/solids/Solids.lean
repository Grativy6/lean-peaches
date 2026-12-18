import Chorus
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/- A change of metric on fictional counterfactual answers.
   The reader has no effect on the vote. -/
namespace OrchardSolids
open Chair Chorus
local notation "φ" => Real.goldenRatio

/-- The survival bit after every other seat reaffirms. -/
def bit {n : ℕ} (v : Votes n) (i : Fin n) := !(release v (onlyNo i))

theorem read_bit {n : ℕ} (v : Votes n) (i : Fin n) : bit v i = !(v i) := by
  rw [bit,all_except]

/-- A fixed No keeps the whole three-bit cube on the same public Hold. -/
def room (s : Fin 3 → Bool) : Votes 4 := Fin.cases false (fun j => !(s j))

theorem cube_bits (s : Fin 3 → Bool) :
    unanimous (room s) = false ∧ bit (room s) 0 = true ∧
      ∀ i : Fin 3, bit (room s) i.succ = s i := by
  refine ⟨?_,by simp [read_bit,room],fun i => by simp [read_bit,room]⟩
  apply Bool.eq_false_iff.mpr
  intro yes
  have h := (decide_eq_true_eq.mp yes) 0
  simp [room] at h

/-- The three nonconstant answers have exactly the cube's Hamming metric. -/
def disagreements {n : ℕ} (v w : Votes n) : ℕ :=
  ∑ i : Fin n, if bit v i = bit w i then 0 else 1

theorem cube_metric (s t : Fin 3 → Bool) :
    disagreements (room s) (room t) =
      ∑ i : Fin 3, if s i = t i then 0 else 1 := by
  rw [disagreements,Fin.sum_univ_succ]
  simp [read_bit, room]

/-- Equating the two proposed short squared chords forces phi for t > 0. -/
theorem forced {t : ℝ} (positive : 0 < t) :
    1 + (1-t)^2 + t^2 = 4 ↔ t = φ := by
  have gold := Real.goldenRatio_sq
  constructor
  · intro eq
    have z : (t-φ)*(t+φ-1) = 0 := by linarith
    have pos : 0 < t+φ-1 := by linarith [Real.one_lt_goldenRatio]
    exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_right (ne_of_gt pos))
  · rintro rfl; linarith

/-- No two integral squared distances, with a nonzero first one, have
ratio phi squared. The same obstruction applies after uniform rescaling. -/
theorem no_ratio (a b : ℕ) (ha : 0 < a) : (b : ℝ) ≠ φ^2 * (a : ℝ) := by
  intro eq
  rw [Real.goldenRatio_sq] at eq
  apply Real.goldenRatio_irrational.ne_rational ((b : ℤ) - a) a
  push_cast
  have pos : (0 : ℝ) < a := by exact_mod_cast ha
  apply (eq_div_iff (ne_of_gt pos)).mpr
  linarith

theorem binary_limit {n : ℕ} (x y z : Votes n) (h : 0 < disagreements x y) :
    (disagreements x z : ℝ) ≠ φ^2 * (disagreements x y : ℝ) :=
  no_ratio _ _ h

/-- The pair (a,b) denotes the real number a+b*phi. -/
abbrev Coeff := ℤ × ℤ
abbrev Point := Coeff × Coeff × Coeff
abbrev Pattern := List (Fin 12)
def plus (p q : Coeff) : Coeff := (p.1+q.1,p.2+q.2)
def minus (p q : Coeff) : Coeff := (p.1-q.1,p.2-q.2)
def sq (p : Coeff) : Coeff := (p.1*p.1+p.2*p.2,2*p.1*p.2+p.2*p.2)
def add (p q : Point) : Point := (plus p.1 q.1,plus p.2.1 q.2.1,plus p.2.2 q.2.2)

def d2 (p q : Point) : Coeff :=
  plus (sq (minus p.1 q.1))
    (plus (sq (minus p.2.1 q.2.1)) (sq (minus p.2.2 q.2.2)))

noncomputable def value (x : Coeff) : ℝ := x.1 + x.2 * φ

theorem value_plus (a b : Coeff) : value (plus a b) = value a + value b := by
  simp only [value,plus,Int.cast_add]
  ring

theorem value_sq (a : Coeff) : value (sq a) = (value a)^2 := by
  unfold value sq
  push_cast
  linear_combination -(a.2 : ℝ)^2 * Real.goldenRatio_sq

theorem value_minus (a b : Coeff) : value (minus a b) = value a - value b := by
  simp only [value,minus,Int.cast_sub]
  ring

theorem actual_distance (p q : Point) : value (d2 p q) =
    (value p.1 - value q.1)^2 + ((value p.2.1 - value q.2.1)^2 +
    (value p.2.2 - value q.2.2)^2) := by
  simp only [d2,value_plus,value_sq,value_minus]

/-- Three cyclic rotations of (0, ±1, ±φ), four sign choices each. -/
def seat (i : Fin 12) : Point :=
  let a : Coeff := (if i.val % 4 < 2 then 1 else -1,0)
  let b : Coeff := (0,if i.val % 2 = 0 then 1 else -1)
  if i.val < 4 then (0,a,b) else if i.val < 8 then (b,0,a) else (a,b,0)

def weight (f : Fin 12 → Bool) : Point :=
  (List.finRange 12).foldr (fun i v => if f i then add (seat i) v else v) 0

def report (s : Pattern) : Votes 12 := fun i => !(s.contains i)
def vertex (s : Pattern) : Point := weight (fun i => s.contains i)

theorem from_answers (s : Pattern) : weight (bit (report s)) = vertex s := by
  have eq : bit (report s) = fun i => s.contains i := by
    funext i; simp [read_bit,report]
  rw [eq]; rfl

theorem held (i : Fin 12) (tail : Pattern) : unanimous (report (i::tail)) = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  have h := (decide_eq_true_eq.mp yes) i
  simp [report] at h

def tetrahedron : List Pattern := [[0,4,8],[1,7,10],[2,5,11],[3,6,9]]
def cube : List Pattern := [[0,4,8],[0,5,10],[1,6,8],[1,7,10],[2,4,9],[2,5,11],[3,6,9],[3,7,11]]
def octahedron : List Pattern := [[0,2],[1,3],[4,6],[5,7],[8,10],[9,11]]
def icosahedron : List Pattern := [[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11]]
def dodecahedron : List Pattern := [[0,2,4],[0,2,5],[0,4,8],[0,5,10],[0,8,10],[1,3,6],[1,3,7],[1,6,8],[1,7,10],[1,8,10],[2,4,9],[2,5,11],[2,9,11],[3,6,9],[3,7,11],[3,9,11],[4,6,8],[4,6,9],[5,7,10],[5,7,11]]

/-- A closed finite check of each vertex's complete squared-distance
distribution. Exactly one point per row has zero distance. -/
def verify (sets : List Pattern) (size width : ℕ) (shells : List (Coeff × ℕ)) : Bool :=
  let points := sets.map vertex
  sets.length == size && sets.all (fun s => s.length == width && s.eraseDups == s) &&
    shells.unzip.2.sum == size &&
    points.all fun p =>
      let ds := points.map (d2 p)
      shells.all fun row => ds.count row.1 == row.2

set_option maxHeartbeats 4000000

theorem tetra : verify tetrahedron 4 3 [(0,1),((16,24),3)] = true := by decide +kernel

theorem box : verify cube 8 3 [(0,1),((8,12),3),((16,24),3),((24,36),1)] = true := by
  decide +kernel

theorem octa : verify octahedron 6 2 [(0,1),((8,8),4),((16,16),1)] = true := by
  decide +kernel

theorem icosa : verify icosahedron 12 1 [(0,1),((4,0),5),((4,4),5),((8,4),1)] = true := by
  decide +kernel

theorem dodeca : verify dodecahedron 20 3
    [(0,1),((4,4),3),((8,12),6),((16,24),6),((20,32),3),((24,36),1)] = true := by
  decide +kernel

theorem nested : tetrahedron.all cube.contains = true ∧
    cube.all dodecahedron.contains = true := by decide +kernel

theorem golden_chords :
    value (4,4) = φ^2 * value (4,0) ∧ value (8,12) = φ^2 * value (4,4) := by
  simp only [value]
  push_cast
  constructor
  · linear_combination -4 * Real.goldenRatio_sq
  · linear_combination (-4 * φ - 8) * Real.goldenRatio_sq


/-- Could *any* finite list of unweighted binary answers have these
distances, even allowing a common positive change of scale? Complementing
every bit does not change disagreements. -/
def CanKeep (family : List Pattern) : Prop :=
  ∃ (n : ℕ) (draw : Pattern → Votes n) (scale : ℝ), 0 < scale ∧
    ∀ s ∈ family, ∀ t ∈ family, (disagreements (draw s) (draw t) : ℝ) =
      scale * value (d2 (vertex s) (vertex t))

theorem obstruction {family : List Pattern} {a b c : Pattern}
    (ha : a ∈ family) (hb : b ∈ family) (hc : c ∈ family)
    (edge : 0 < value (d2 (vertex a) (vertex b)))
    (ratio : value (d2 (vertex a) (vertex c)) =
       φ^2 * value (d2 (vertex a) (vertex b))) : ¬ CanKeep family := by
  rintro ⟨_,f,k,pos,h⟩
  have p : (0 : ℝ) < disagreements (f a) (f b) := by
    rw [h a ha b hb]
    exact mul_pos pos edge
  apply binary_limit (f a) (f b) (f c) (by exact_mod_cast p)
  rw [h a ha c hc,h a ha b hb,ratio]
  ring

theorem ico_limit : ¬ CanKeep icosahedron := by
  apply obstruction (a := [0]) (b := [2]) (c := [1])
    (by decide) (by decide) (by decide)
  · rw [show d2 (vertex [0]) (vertex [2]) = (4,0) by decide +kernel]
    norm_num [value]
  · rw [show d2 (vertex [0]) (vertex [2]) = (4,0) by decide +kernel,
        show d2 (vertex [0]) (vertex [1]) = (4,4) by decide +kernel]
    exact golden_chords.1

theorem dodeca_limit : ¬ CanKeep dodecahedron := by
  apply obstruction (a := [0,2,4]) (b := [0,2,5]) (c := [0,5,10])
    (by decide) (by decide) (by decide)
  · rw [show d2 (vertex [0,2,4]) (vertex [0,2,5]) = (4,4) by decide +kernel]
    change (0 : ℝ) < ((4 : ℤ) : ℝ) + ((4 : ℤ) : ℝ) * φ
    push_cast
    linarith [Real.goldenRatio_pos]
  · rw [show d2 (vertex [0,2,4]) (vertex [0,2,5]) = (4,4) by decide +kernel,
        show d2 (vertex [0,2,4]) (vertex [0,5,10]) = (8,12) by decide +kernel]
    exact golden_chords.2

end OrchardSolids
