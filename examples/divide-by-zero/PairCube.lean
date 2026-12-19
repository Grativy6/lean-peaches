/- The bit order is P,C,Q for the first proof and then P,C,Q for
   the second. An edge changes just one coordinate. -/
namespace PairCube

def pack (a b : Fin 8) : Fin 64 := ⟨8*a.val + b.val, by omega⟩
def left (x : Fin 64) : Fin 8 := ⟨x.val / 8, by omega⟩
def right (x : Fin 64) : Fin 8 := ⟨x.val % 8, by omega⟩

theorem unpack_pack (a b : Fin 8) : left (pack a b) = a ∧ right (pack a b) = b := by
  simp only [left,right,pack,Fin.ext_iff]
  constructor <;> omega

theorem pack_unpack (x : Fin 64) : pack (left x) (right x) = x := by
  simp only [left,right,pack,Fin.ext_iff]
  omega

def bit (x i : Nat) := (x / 2^i) % 2
def changed (a b i : Nat) : Nat := if bit a i = bit b i then 0 else 1
def d3 (a b : Fin 8) := changed a b 2 + changed a b 1 + changed a b 0
def d6 (a b : Fin 64) := changed a b 5 + changed a b 4 + changed a b 3 +
    (changed a b 2 + changed a b 1 + changed a b 0)

theorem coordinates : ∀ x : Fin 64,
    bit x 5 = bit (left x) 2 ∧ bit x 4 = bit (left x) 1 ∧ bit x 3 = bit (left x) 0 ∧
    bit x 2 = bit (right x) 2 ∧ bit x 1 = bit (right x) 1 ∧ bit x 0 = bit (right x) 0 := by
  decide +kernel

theorem product_metric (x y : Fin 64) :
    d6 x y = d3 (left x) (left y) + d3 (right x) (right y) := by
  obtain ⟨a,b,c,d,e,f⟩ := coordinates x
  obtain ⟨g,h,i,j,k,l⟩ := coordinates y
  simp only [d6,d3,changed,a,b,c,d,e,f,g,h,i,j,k,l]

theorem same_corner : ∀ a b : Fin 8, d3 a b = 0 ↔ a = b := by decide +kernel

theorem one_edge (x y : Fin 64) : d6 x y = 1 ↔
    (d3 (left x) (left y) = 1 ∧ right x = right y) ∨
    (left x = left y ∧ d3 (right x) (right y) = 1) := by
  rw [product_metric, ← same_corner (right x) (right y), ← same_corner (left x) (left y)]
  omega

theorem coordinate_triangle (x y z i : Nat) :
    changed x z i ≤ changed x y i + changed y z i := by
  unfold changed
  split <;> split <;> split <;> omega

theorem triangle (x y z : Fin 64) : d6 x z ≤ d6 x y + d6 y z := by
  have a := coordinate_triangle x y z 5
  have b := coordinate_triangle x y z 4
  have c := coordinate_triangle x y z 3
  have d := coordinate_triangle x y z 2
  have e := coordinate_triangle x y z 1
  have f := coordinate_triangle x y z 0
  unfold d6
  omega

def walk (z : Fin 64) : Fin 64 → List (Fin 64) → Prop
  | x, [] => x = z
  | x, y :: ys => d6 x y = 1 ∧ walk z y ys

theorem distance_bound {x z : Fin 64} {xs : List (Fin 64)} (h : walk z x xs) :
    d6 x z ≤ xs.length := by
  induction xs generalizing x with
  | nil =>
    have e : x = z := h
    rw [e]
    simp [d6, changed]
  | cons y ys ih =>
    obtain ⟨edge,rest⟩ := (show d6 x y = 1 ∧ walk z y ys from h)
    have l := ih rest
    have tri := triangle x y z
    rw [List.length_cons]
    omega

theorem forty_two : pack 5 2 = 42 ∧ pack 2 5 = 21 ∧ d6 42 21 = 6 := by decide

theorem six_required {xs : List (Fin 64)} (h : walk 21 42 xs) : 6 ≤ xs.length := by
  exact forty_two.2.2 ▸ distance_bound h

/-- The observed union of the two dependency sets. The separate Lean
    audit checks the match to the 64 actual named comparisons. -/
def report (x : Fin 64) := (left x).val ||| (right x).val
def fibre (r : Nat) := ((List.finRange 64).filter (fun x => report x == r)).length

theorem fibre_counts : (List.range 8).map fibre = [1,3,3,9,3,9,9,27] := by decide +kernel

theorem report_never_changes :
    walk 21 42 [58,62,63,31,29,21] ∧
    [42,58,62,63,31,29,21].map report = [7,7,7,7,7,7,7] := by
  simp only [walk]
  decide

theorem via_zero :
    walk 21 42 [10,2,0,16,20,21] ∧
    [42,10,2,0,16,20,21].map report = [7,3,2,0,2,6,7] := by
  simp only [walk]
  decide

/-- For a single reported axiom there are three possible allocations.
    In order, left only, both, and right only. -/
def holders (i : Fin 3) : Fin 2 × Fin 2 :=
  (if i = 2 then 0 else 1, if i = 0 then 0 else 1)

theorem three_choices : ∀ a b : Fin 2,
    (a = 1 ∨ b = 1) ↔ ∃ i : Fin 3, holders i = (a,b) := by decide

theorem no_repetition : ∀ i j : Fin 3, holders i = holders j → i = j := by decide

theorem one_axis : ∀ i j : Fin 3,
    (if (holders i).1 = (holders j).1 then 0 else 1) +
    (if (holders i).2 = (holders j).2 then 0 else 1) =
    (i.val - j.val) + (j.val - i.val) := by decide

/-- Moving from 42 to 21, only flip bits that still differ from 21.
    Every recursive branch shortens the remaining Hamming distance. -/
def countDown (keep : Bool) : Nat → Nat → Nat
  | 0, x => if x == 21 then 1 else 0
  | k+1, x =>
    ([32,16,8,4,2,1] : List Nat).foldl (fun acc m =>
      let y := x ^^^ m
      if ((x ^^^ 21) &&& m != 0) && (!keep || ((y / 8) ||| (y % 8)) == 7)
      then acc + countDown keep k y else acc) 0

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem path_counts : countDown false 6 42 = 720 ∧ countDown true 6 42 = 90 := by
  decide +kernel

end PairCube
