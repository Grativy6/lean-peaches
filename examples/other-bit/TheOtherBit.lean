import Std

/-!
# The Other Bit · Lean PEACHES 42
Christopher D. Pang with Hearthline · 22 December 2026

The symmetric four-slice question in The Second Pass.
Source model: https://github.com/Grativy6/science-and-engineering/tree/0e56c2a3b6bece2247c28436c17eb0198b309135/graphene-reactor/second-pass

All units and the reduction from a continuous drum to the finite event
model are in README.md. Lean starts at the finite event model. It proves
the classification for all shares over any linearly ordered field with a
positive tick factor satisfying 2*r^240 = 1.

Read winner_iff, exact_bracket, original_pair, ends_bit_fails, one_bit_iff,
one_bit_suffices, three_messages, histogram and whole_percent.
The file uses only Std. Use lean -j2 -s65536 TheOtherBit.lean.
-/

open Lean.Grind
attribute [local instance] Semiring.natCast

/-! The tick lasts 1/80 of an interval. With a three-interval half-life,
240 ticks multiply the retained heat by 1/2. We bound every tick weight
by integers with a common denominator, rounding outwards at each step. -/


namespace OtherBit

def scale : Nat := 10^18

noncomputable def lo : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat) scale (fun _ acc => acc * 997116053334589197 / scale)
noncomputable def hi : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat) scale (fun _ acc => acc * 997116053334589198 / scale+1)
variable {R : Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R]
  [Std.IsLinearOrder R] [OrderedRing R]

theorem nat_nonneg_cast (a : Nat) : 0 ≤ (a : R) := by
  rw [← Semiring.ofNat_eq_natCast]
  exact OrderedRing.ofNat_nonneg a

theorem nat_le_cast {a b : Nat} (h : a ≤ b) : (a : R) ≤ (b : R) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Semiring.natCast_add]
  simpa only [Semiring.add_zero] using OrderedAdd.add_le_right (a : R) (nat_nonneg_cast k)

theorem nat_lt_cast {a b : Nat} (h : a < b) : (a : R) < (b : R) := by
  have hh := nat_le_cast (R := R) (Nat.succ_le_of_lt h)
  rw [Semiring.natCast_succ] at hh
  have one := OrderedAdd.add_lt_right (a : R) OrderedRing.zero_lt_one
  rw [Semiring.add_zero] at one
  exact Preorder.lt_of_lt_of_le one hh

theorem scale_pos : 0 < (scale : R) := by
  simpa only [Semiring.natCast_zero] using nat_lt_cast (R := R) (show 0 < scale by decide)

omit [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R] in
private theorem pow_mul_pair (a b : R) (k : Nat) : (a*b)^k = a^k*b^k := by
  induction k with
  | zero => simp only [Semiring.pow_zero, Semiring.mul_one]
  | succ k ih =>
    rw [Semiring.pow_succ, ih, Semiring.pow_succ, Semiring.pow_succ]
    grind

private theorem mono_pow {a b : R} (ha : 0 ≤ a) (hab : a ≤ b) (k : Nat) :
    a^k ≤ b^k := by
  suffices 0 ≤ a^k ∧ a^k ≤ b^k from this.2
  induction k with
  | zero => rw [Semiring.pow_zero, Semiring.pow_zero]; exact ⟨OrderedRing.zero_le_one, Std.le_refl _⟩
  | succ k ih =>
    rw [Semiring.pow_succ, Semiring.pow_succ]
    exact ⟨OrderedRing.mul_nonneg ih.1 ha,
      Std.le_trans (OrderedRing.mul_le_mul_of_nonneg_left hab ih.1)
        (OrderedRing.mul_le_mul_of_nonneg_right ih.2 (Std.le_trans ha hab))⟩

private theorem reflect_weight {a b : R} (hb : 0 ≤ b)
    (hlt : 2*a^240 < 2*b^240) : a ≤ b := by
  rcases Std.le_total (a := a) (b := b) with h | h
  · exact h
  · have two : (0:R) ≤ 2 := by grind
    exact (Preorder.not_ge_of_lt hlt
      (OrderedRing.mul_le_mul_of_nonneg_left (mono_pow hb h 240) two)).elim

/-- The only root comparison needed. Both 240th powers are tested in ℕ. -/
private theorem tick_bounds {r : R} (hr : 0 < r) (he : 2*r^240 = 1) :
    ((997116053334589197 : Nat) : R) ≤ (scale : R) * r ∧
    (scale : R) * r ≤ ((997116053334589198 : Nat) : R) := by
  have eq : 2*((scale : R)*r)^240 = (scale : R)^240 := by
    rw [pow_mul_pair, CommSemiring.mul_left_comm, he, Semiring.mul_one]
  constructor
  · apply reflect_weight (Preorder.le_of_lt (OrderedRing.mul_pos scale_pos hr))
    rw [eq]
    have low := nat_lt_cast (R := R) (show 2*997116053334589197^240 < scale^240 by decide)
    rw [Semiring.natCast_mul, Semiring.natCast_pow, Semiring.natCast_pow,
      ← Semiring.ofNat_eq_natCast 2] at low
    exact low
  · apply reflect_weight (nat_nonneg_cast _)
    rw [eq]
    have high := nat_lt_cast (R := R) (show scale^240 < 2*997116053334589198^240 by decide)
    rw [Semiring.natCast_mul, Semiring.natCast_pow, Semiring.natCast_pow,
      ← Semiring.ofNat_eq_natCast 2] at high
    exact high

private theorem remove_scale {a b : R} (h : a * (scale : R) ≤ b * (scale : R)) :
    a ≤ b := by
  rcases LinearOrder.trichotomy a b with h' | h' | h'
  · exact Preorder.le_of_lt h'
  · rw [h']; exact Std.le_refl _
  · exact (Preorder.not_ge_of_lt (OrderedRing.mul_lt_mul_of_pos_right h' scale_pos) h).elim

/-- Enclosure of every retained weight. No truncation of the time horizon. -/
theorem decay_bounds {r : R} (hr : 0 < r) (he : 2*r^240 = 1) (n : Nat) :
    (lo n : R) ≤ (scale : R) * r^n ∧ (scale : R) * r^n ≤ (hi n : R) := by
  obtain ⟨low, high⟩ := tick_bounds hr he
  induction n with
  | zero =>
    rw [Semiring.pow_zero, Semiring.mul_one]
    exact ⟨Std.le_refl (scale : R), Std.le_refl (scale : R)⟩
  | succ n ih =>
    have step : (scale : R)*r^(n+1)*(scale : R) = (scale : R)*r^n*((scale : R)*r) := by
      rw [Semiring.pow_succ]
      grind
    have pos := Preorder.le_of_lt (OrderedRing.mul_pos scale_pos hr)
    constructor
    · have lower : lo (n+1) * scale ≤ lo n * 997116053334589197 :=
        Nat.div_mul_le_self _ _
      have rounded := nat_le_cast (R := R) lower
      rw [Semiring.natCast_mul, Semiring.natCast_mul] at rounded
      apply remove_scale
      rw [step]
      exact Std.le_trans rounded <| Std.le_trans
        (OrderedRing.mul_le_mul_of_nonneg_left low (nat_nonneg_cast _))
        (OrderedRing.mul_le_mul_of_nonneg_right ih.1 pos)
    · have upper : hi n * 997116053334589198 ≤ hi (n+1) * scale := by
        rw [Nat.mul_comm (hi (n+1))]
        exact Nat.le_of_lt (Nat.lt_mul_div_succ _ (show 0 < scale by decide))
      have rounded := nat_le_cast (R := R) upper
      rw [Semiring.natCast_mul, Semiring.natCast_mul] at rounded
      apply remove_scale
      rw [step]
      exact Std.le_trans (OrderedRing.mul_le_mul_of_nonneg_right ih.2 pos) <| Std.le_trans
        (OrderedRing.mul_le_mul_of_nonneg_left high (nat_nonneg_cast _)) rounded

end OtherBit

/-!
# The Other Bit · Geometry and exact certificates
Christopher D. Pang with Hearthline · Lean PEACHES 42

Units are ticks of 1/80 interval. Spatial coordinates count the distance
swept in one tick from the first shadow's trailing edge at 150 degrees.
The period is 480 ticks at 60 degrees per interval, 192 at 150.
Read the accompanying note for the continuous-to-finite reduction.
-/
namespace OtherBit

/-- The two lists contain the ages of illuminated ticks, split by slice. -/
structure Trace where
  ends : List Nat
  middle : List Nat
  deriving DecidableEq, Repr

noncomputable section
def ageList (p x u : Nat) (outer : Bool) : List Nat :=
  Nat.rec (motive := fun _ => List Nat) []
    (fun j prev =>
      Nat.rec (motive := fun _ => List Nat) prev
        (fun w rest =>
          let t := 80*j + w+1
          if ((Nat.ble w 6 || Nat.ble 21 w) == outer) &&
              Nat.ble (p/6) ((x + 5*p - t) % p) then
            (880 + u - t) :: rest
          else rest)
        (if j == 11 then u else 28))
    12

def traceAt (p x u : Nat) : Trace :=
  ⟨ageList p x u true, ageList p x u false⟩

/-- At 60 degrees the shadow edges start on a grid with spacing 80.
At 150 the spacing is 16. The five slice boundaries shift the grid. -/
def sites (p j : Nat) : List Nat :=
  (List.range 5).map fun k => (80*j + 7*k) % p

def times (p x : Nat) : List Nat :=
  let u := (x + 5*p - (880 + p/6)) % p
  if 0 < u && u < 28 && u % 7 != 0 then [7,14,21,28,u] else [7,14,21,28]

def row (p j : Nat) : List Trace :=
  (sites p j).flatMap fun x => (times p x).map (traceAt p x)

def candidates (p : Nat) : List Trace :=
  (List.range (if p == 480 then 6 else 12)).flatMap (row p)

def slow := candidates 480
def fast := candidates 192
/-- s and f are the two final readings at 210 degrees.
The extra witnesses e and m are at 219.375 degrees. -/
def s := traceAt 480 80 28
def f := traceAt 192 32 28
def e := traceAt 192 37 21
def m := traceAt 192 37 28

def total (w : Nat → Nat) : List Nat → Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun t _ acc => w t + acc)

def bound (w : Nat → Nat) (c : Trace) (a b : Nat) :=
  a * total w c.ends + b * total w c.middle

/-- End shares a, each middle share b, in the same units. -/
def below (c d : Trace) (a b : Nat) : Bool :=
  bound hi c a b < bound lo d a b

def covered (c d : Trace) : Bool :=
  (c == d || below c d 25 25) &&
  (c.ends == d.ends || below c d 50 0)

def checkSlow (c : Trace) : Bool :=
  below c e 0 50 && below c e 8 42 &&
  below c m 8 42 && below c m 9 41 &&
  below c f 9 41 && below c f 25 25 && covered c s

def checkFast (c : Trace) : Bool := covered c f

end
end OtherBit

/-! # From integer certificates to exact ordered-field inequalities -/
namespace OtherBit
noncomputable section

variable {R : Type} [Field R]

def weight (r : R) : List Nat → R :=
  List.rec (motive := fun _ => R) 0 (fun n _ acc => (scale : R) * r^n + acc)

theorem weight_cons (r : R) (n : Nat) (ns : List Nat) :
    weight r (n :: ns) = (scale : R) * r^n + weight r ns := rfl

def value (r : R) (c : Trace) (a b : R) : R :=
  a * weight r c.ends + b * weight r c.middle

/-- The dose percentages are a, 50−a, 50−a, a. We omit a common positive factor. -/
def heat (r : R) (c : Trace) (a : R) := value r c a (50-a)

variable [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
  {r : R} (hr : 0 < r) (he : 2*r^240 = 1)

include hr he
theorem weight_bounds (xs : List Nat) :
    (total lo xs : R) ≤ weight r xs ∧ weight r xs ≤ (total hi xs : R) := by
  induction xs with
  | nil =>
    change ((0 : Nat) : R) ≤ (0 : R) ∧ (0 : R) ≤ ((0 : Nat) : R)
    rw [Semiring.natCast_zero]
    exact ⟨Std.le_refl _, Std.le_refl _⟩
  | cons n ns ih =>
    change ((lo n + total lo ns : Nat) : R) ≤ _ ∧ _ ≤ ((hi n + total hi ns : Nat) : R)
    rw [Semiring.natCast_add, Semiring.natCast_add, weight_cons]
    obtain ⟨l,h⟩ := decay_bounds hr he n
    exact ⟨OrderedAdd.add_le_add l ih.1, OrderedAdd.add_le_add h ih.2⟩

theorem read_below {c d : Trace} {a b : Nat} (h : below c d a b = true) :
    value r c (a:R) (b:R) < value r d (a:R) (b:R) := by
  have cmp := nat_lt_cast (R:=R) (of_decide_eq_true h : bound hi c a b < bound lo d a b)
  unfold bound at cmp
  simp only [Semiring.natCast_add, Semiring.natCast_mul] at cmp
  exact Preorder.lt_of_le_of_lt
    (OrderedAdd.add_le_add
      (OrderedRing.mul_le_mul_of_nonneg_left (weight_bounds hr he c.ends).2 (nat_nonneg_cast a))
      (OrderedRing.mul_le_mul_of_nonneg_left (weight_bounds hr he c.middle).2 (nat_nonneg_cast b)))
    (Preorder.lt_of_lt_of_le cmp (OrderedAdd.add_le_add
      (OrderedRing.mul_le_mul_of_nonneg_left (weight_bounds hr he d.ends).1 (nat_nonneg_cast a))
      (OrderedRing.mul_le_mul_of_nonneg_left (weight_bounds hr he d.middle).1 (nat_nonneg_cast b))))

omit hr he in
theorem affine_le {c d : Trace} {u x v : R}
    (uv : u < v) (l : u ≤ x) (h : x ≤ v)
    (left : heat r c u ≤ heat r d u) (right : heat r c v ≤ heat r d v) :
    heat r c x ≤ heat r d x := by
  have p := OrderedRing.mul_le_mul_of_nonneg_right left (show 0 ≤ v-x by grind)
  have q := OrderedRing.mul_le_mul_of_nonneg_right right (show 0 ≤ x-u by grind)
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right (show 0 < v-u by grind)).mp
  unfold heat value at *
  grind

omit hr he in
theorem affine_lt {c d : Trace} {u x v : R}
    (uv : u < v) (l : u ≤ x) (h : x ≤ v)
    (left : heat r c u < heat r d u) (right : heat r c v < heat r d v) :
    heat r c x < heat r d x := by
  rcases LinearOrder.trichotomy x v with t | eq | t
  · have p := OrderedRing.mul_lt_mul_of_pos_right left (show 0 < v-x by grind)
    have q := OrderedRing.mul_le_mul_of_nonneg_right (Preorder.le_of_lt right) (show 0 ≤ x-u by grind)
    apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_right (show 0 < v-u by grind)).mp
    unfold heat value at *
    grind
  · exact eq.symm ▸ right
  · exact (Preorder.not_ge_of_lt t h).elim

theorem read_covered {c d : Trace} (z : covered c d = true)
    {a : R} (l : 25 ≤ a) (h : a ≤ 50) : heat r c a ≤ heat r d a := by
  simp only [covered, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at z
  apply affine_le (by grind : (25 : R) < 50) l h
  · rcases z.1 with eq | small
    · rw [eq]; exact Std.le_refl _
    · have t := read_below hr he small
      rw [← Semiring.ofNat_eq_natCast] at t
      simpa only [heat, show (50:R)-25 = 25 by grind] using Preorder.le_of_lt t
  · rcases z.2 with eq | small
    · simp only [heat, value, eq, show (50:R)-50 = 0 by grind, Semiring.zero_mul]
      exact Std.le_refl _
    · have t := read_below hr he small
      rw [← Semiring.ofNat_eq_natCast, Semiring.natCast_zero] at t
      simpa only [heat, show (50:R)-50 = 0 by grind] using Preorder.le_of_lt t

end
end OtherBit

/-! # Locating the change of winner exactly

The final readings at 210 degrees are affine in the percentage per end.
Two certified inequalities locate their intersection. The other modules
check which observations control the peaks on each side.
-/
namespace OtherBit
noncomputable section
variable {R : Type} [Field R]

def offset (r : R) := 50 * (weight r f.middle - weight r s.middle)
def swing (r : R) := weight r s.ends - weight r f.ends + weight r f.middle - weight r s.middle
def cut (r : R) := offset r / swing r

theorem gap (r a : R) :
    heat r f a - heat r s a = offset r - a * swing r := by
  unfold heat value offset swing
  grind

variable [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
  {r : R}

/-- These are comparisons of the unrounded scores, using a common multiplier. -/
structure Bracket (r : R) : Prop where
  left : 2630476743 * swing r < 100000000 * offset r
  right : 100000000 * offset r < 2630476744 * swing r

theorem from_data (hr : 0 < r) (he : 2*r^240 = 1)
    (low : below s f 2630476743 2369523257 = true)
    (high : below f s 2630476744 2369523256 = true) : Bracket r := by
  have h₁ := read_below hr he low
  have h₂ := read_below hr he high
  simp only [← Semiring.ofNat_eq_natCast, value] at h₁ h₂
  constructor <;> unfold offset swing <;> grind

theorem Bracket.positive (w : Bracket r) : 0 < swing r := by
  have := w.left
  have := w.right
  grind

theorem Bracket.on_line (w : Bracket r) : cut r * swing r = offset r := by
  unfold cut
  rw [Field.div_eq_mul_inv, Semiring.mul_assoc,
      Field.inv_mul_cancel (Preorder.ne_of_gt w.positive), Semiring.mul_one]

theorem Bracket.pin (w : Bracket r) :
    2630476743 < 100000000 * cut r ∧ 100000000 * cut r < 2630476744 := by
  have l := w.left
  have h := w.right
  rw [← w.on_line] at l h
  constructor <;> apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_right w.positive).mp <;> grind

theorem Bracket.order (w : Bracket r) (a : R) :
    (heat r s a < heat r f a ↔ a < cut r) ∧
    (heat r s a = heat r f a ↔ a = cut r) ∧
    (heat r f a < heat r s a ↔ cut r < a) := by
  have eq := gap r a
  rw [← w.on_line] at eq
  have h₁ := Field.IsOrdered.mul_lt_mul_iff_of_pos_right (a:=a) (b:=cut r) w.positive
  have h₂ := Field.IsOrdered.mul_lt_mul_iff_of_pos_right (b:=a) (a:=cut r) w.positive
  grind

end
end OtherBit

/-! # Who holds the lower peak? A losing drum needs only one hot witness. -/
namespace OtherBit
noncomputable section

private theorem occurrence {p j k u : Nat}
    (hj : j < (if p == 480 then 6 else 12)) (hk : k < 5)
    (hu : u ∈ times p ((80*j+7*k)%p)) :
    traceAt p ((80*j+7*k)%p) u ∈ candidates p :=
  List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj,
    List.mem_flatMap.mpr ⟨_, List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩,
      List.mem_map.mpr ⟨u, hu, rfl⟩⟩⟩

theorem s_mem : s ∈ slow :=
  occurrence (p:=480) (j:=1) (k:=0) (u:=28) (by decide) (by decide) (by decide)
theorem f_mem : f ∈ fast :=
  occurrence (p:=192) (j:=10) (k:=0) (u:=28) (by decide) (by decide) (by decide)
theorem m_mem : m ∈ fast :=
  occurrence (p:=192) (j:=5) (k:=3) (u:=28) (by decide) (by decide) (by decide)
theorem e_mem : e ∈ fast :=
  occurrence (p:=192) (j:=5) (k:=3) (u:=21) (by decide) (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R]
  [Std.IsLinearOrder R] [OrderedRing R] {r a : R}

def Lower (r a : R) (cool hot : List Trace) : Prop :=
  ∃ y ∈ hot, ∀ x ∈ cool, heat r x a < heat r y a

def Top (r a : R) (z : Trace) (xs : List Trace) : Prop :=
  z ∈ xs ∧ ∀ x ∈ xs, heat r x a ≤ heat r z a

def Tied (r a : R) : Prop :=
  ∃ x y, Top r a x slow ∧ Top r a y fast ∧ heat r x a = heat r y a

omit [OrderedRing R] in
theorem lower_iff {x y : Trace} {cs hs : List Trace}
    (cx : Top r a x cs) (hy : Top r a y hs) :
    Lower r a cs hs ↔ heat r x a < heat r y a := by
  constructor
  · rintro ⟨z,hz,h⟩
    exact Preorder.lt_of_lt_of_le (h x cx.1) (hy.2 z hz)
  · exact fun h => ⟨y,hy.1,fun z hz => Preorder.lt_of_le_of_lt (cx.2 z hz) h⟩

omit [OrderedRing R] in
theorem lower_excludes_reverse (h : Lower r a slow fast) : ¬ Lower r a fast slow := by
  obtain ⟨y,hy,h⟩ := h
  rintro ⟨x,hx,k⟩
  exact Preorder.not_ge_of_lt (h x hx) (Preorder.le_of_lt (k y hy))

omit [OrderedRing R] in
theorem lower_excludes_tie (h : Lower r a slow fast) : ¬ Tied r a := by
  rintro ⟨x,y,hx,hy,eq⟩
  have lt := (lower_iff hx hy).mp h
  exact Preorder.ne_of_lt lt eq

omit [OrderedRing R] [LT R] [Std.LawfulOrderLT R] in
theorem tied_iff (sx : Top r a s slow) (fy : Top r a f fast) :
    Tied r a ↔ heat r s a = heat r f a := by
  constructor
  · rintro ⟨x,y,hx,hy,eq⟩
    have ls := sx.2 _ hx.1
    have rs := hx.2 _ sx.1
    have lf := fy.2 _ hy.1
    have rf := hy.2 _ fy.1
    exact (Std.le_antisymm rs ls).trans (eq.trans (Std.le_antisymm lf rf))
  · exact fun eq => ⟨s,f,sx,fy,eq⟩

variable (hr : 0 < r) (he : 2*r^240 = 1)
include hr he

theorem left_control {c : Trace} (hc : checkSlow c = true) :
    (0 ≤ a → a ≤ 8 → heat r c a < heat r e a) ∧
    (8 ≤ a → a ≤ 9 → heat r c a < heat r m a) ∧
    (9 ≤ a → a ≤ 25 → heat r c a < heat r f a) ∧
    (25 ≤ a → a ≤ 50 → heat r c a ≤ heat r s a) := by
  simp only [checkSlow, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩,h₆⟩,last⟩ := hc
  refine ⟨?_, ?_, ?_, read_covered hr he last⟩
  · intro l u
    apply affine_lt (by grind : (0:R) < 8) l u
    · simpa only [← Semiring.ofNat_eq_natCast, heat, show (50:R)-0 = 50 by grind]
        using read_below hr he h₁
    · simpa only [← Semiring.ofNat_eq_natCast, heat, show (50:R)-8 = 42 by grind]
        using read_below hr he h₂
  · intro l u
    apply affine_lt (by grind : (8:R) < 9) l u
    · simpa only [← Semiring.ofNat_eq_natCast, heat, show (50:R)-8 = 42 by grind]
        using read_below hr he h₃
    · simpa only [← Semiring.ofNat_eq_natCast, heat, show (50:R)-9 = 41 by grind]
        using read_below hr he h₄
  · intro l u
    apply affine_lt (by grind : (9:R) < 25) l u
    · simpa only [← Semiring.ofNat_eq_natCast, heat, show (50:R)-9 = 41 by grind]
        using read_below hr he h₅
    · simpa only [← Semiring.ofNat_eq_natCast, heat, show (50:R)-25 = 25 by grind]
        using read_below hr he h₆

end
end OtherBit

/-! # Integer comparisons checked by kernel reduction

Each row checks five positions. Splitting by row bounds peak memory during
both compilation and replay. The last two comparisons bracket the switch.
-/
namespace OtherBit
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

private theorem slow_0 : (row 480 0).all checkSlow = true := by decide +kernel
private theorem slow_1 : (row 480 1).all checkSlow = true := by decide +kernel
private theorem slow_2 : (row 480 2).all checkSlow = true := by decide +kernel
private theorem slow_3 : (row 480 3).all checkSlow = true := by decide +kernel
private theorem slow_4 : (row 480 4).all checkSlow = true := by decide +kernel
private theorem slow_5 : (row 480 5).all checkSlow = true := by decide +kernel

theorem slow_checks {c : Trace} (hc : c ∈ slow) : checkSlow c = true := by
  obtain ⟨j, hj, h⟩ := List.mem_flatMap.mp hc
  have hl : j < 6 := List.mem_range.mp hj
  have certified : (row 480 j).all checkSlow = true := by
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl
    · exact slow_0
    · exact slow_1
    · exact slow_2
    · exact slow_3
    · exact slow_4
    · exact slow_5
  exact List.all_eq_true.mp certified c h

private theorem fast_0 : (row 192 0).all checkFast = true := by decide +kernel
private theorem fast_1 : (row 192 1).all checkFast = true := by decide +kernel
private theorem fast_2 : (row 192 2).all checkFast = true := by decide +kernel
private theorem fast_3 : (row 192 3).all checkFast = true := by decide +kernel
private theorem fast_4 : (row 192 4).all checkFast = true := by decide +kernel
private theorem fast_5 : (row 192 5).all checkFast = true := by decide +kernel
private theorem fast_6 : (row 192 6).all checkFast = true := by decide +kernel
private theorem fast_7 : (row 192 7).all checkFast = true := by decide +kernel
private theorem fast_8 : (row 192 8).all checkFast = true := by decide +kernel
private theorem fast_9 : (row 192 9).all checkFast = true := by decide +kernel
private theorem fast_10 : (row 192 10).all checkFast = true := by decide +kernel
private theorem fast_11 : (row 192 11).all checkFast = true := by decide +kernel

theorem fast_checks {c : Trace} (hc : c ∈ fast) : checkFast c = true := by
  obtain ⟨j, hj, h⟩ := List.mem_flatMap.mp hc
  have hl : j < 12 := List.mem_range.mp hj
  have certified : (row 192 j).all checkFast = true := by
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact fast_0
    · exact fast_1
    · exact fast_2
    · exact fast_3
    · exact fast_4
    · exact fast_5
    · exact fast_6
    · exact fast_7
    · exact fast_8
    · exact fast_9
    · exact fast_10
    · exact fast_11
  exact List.all_eq_true.mp certified c h


theorem bracket_low : below s f 2630476743 2369523257 = true := by decide +kernel
theorem bracket_high : below f s 2630476744 2369523256 = true := by decide +kernel

end OtherBit

/-! # The whole symmetric family, including the exact tie -/
namespace OtherBit
noncomputable section
variable {R : Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R]
  [Std.IsLinearOrder R] [OrderedRing R] {r a : R}
  (hr : 0 < r) (he : 2*r^240 = 1)
include hr he

theorem exact_bracket :
    2630476743 < 100000000 * cut r ∧ 100000000 * cut r < 2630476744 :=
  (from_data hr he bracket_low bracket_high).pin

theorem interior : 26 < cut r ∧ cut r < 27 := by
  have := exact_bracket hr he
  grind

theorem lighter_ends (ha : 0 ≤ a) (hb : a ≤ 25) : Lower r a slow fast := by
  have ck := fun c (hc : c ∈ slow) => left_control (a:=a) hr he (slow_checks hc)
  rcases Std.le_total (a:=a) (b:=8) with le | ge
  · exact ⟨e,e_mem,fun c hc => (ck c hc).1 ha le⟩
  rcases Std.le_total (a:=a) (b:=9) with le | ge'
  · exact ⟨m,m_mem,fun c hc => (ck c hc).2.1 ge le⟩
  exact ⟨f,f_mem,fun c hc => (ck c hc).2.2.1 ge' hb⟩

theorem heavier_ends (ha : 25 ≤ a) (hb : a ≤ 50) :
    Top r a s slow ∧ Top r a f fast := by
  exact ⟨⟨s_mem,fun _ hc => (left_control hr he (slow_checks hc)).2.2.2 ha hb⟩,
         ⟨f_mem,fun _ hc => read_covered hr he (fast_checks hc) ha hb⟩⟩

/-- Exact classification. A smaller maximum is better. -/
theorem winner_iff (ha : 0 ≤ a) (hb : a ≤ 50) :
    (Lower r a slow fast ↔ a < cut r) ∧
    (Tied r a ↔ a = cut r) ∧
    (Lower r a fast slow ↔ cut r < a) := by
  rcases Std.le_total (a:=a) (b:=25) with l | h
  · have w := lighter_ends hr he ha l
    have rev := lower_excludes_reverse w
    have ne := lower_excludes_tie w
    have := interior hr he
    grind
  · obtain ⟨L,H⟩ := heavier_ends hr he h hb
    rw [lower_iff L H, tied_iff L H, lower_iff H L]
    exact (from_data hr he bracket_low bracket_high).order a

theorem exact_tie : Tied r (cut r) := by
  have := interior hr he
  exact (winner_iff hr he (a:=cut r) (by grind) (by grind)).2.1.mpr rfl

theorem examples :
    Lower r 20 slow fast ∧ Lower r 25 slow fast ∧
    Lower r 26 slow fast ∧ Lower r 27 fast slow ∧ Lower r 30 fast slow := by
  have := interior hr he
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (winner_iff hr he (a:=20) (by grind) (by grind)).1.mpr (by grind)
  · exact (winner_iff hr he (a:=25) (by grind) (by grind)).1.mpr (by grind)
  · exact (winner_iff hr he (a:=26) (by grind) (by grind)).1.mpr (by grind)
  · exact (winner_iff hr he (a:=27) (by grind) (by grind)).2.2.mpr (by grind)
  · exact (winner_iff hr he (a:=30) (by grind) (by grind)).2.2.mpr (by grind)

end
end OtherBit

/-! # What must one bit mean?

The speed choice may use only the transmitted message and the fixed model.
It gets no other observation of the pulse unless the domain says so.
-/
namespace OtherBit
noncomputable section

inductive Answer where
  | sixty | tie | oneFifty
  deriving DecidableEq, Repr

variable {R : Type} [Field R] [LE R] [LT R]

def Correct (r a : R) : Answer → Prop
  | .sixty => Lower r a slow fast
  | .tie => Tied r a
  | .oneFifty => Lower r a fast slow

def Valid (a : R) := 0 ≤ a ∧ a ≤ 50
def Strict (r a : R) := Valid a ∧ a ≠ cut r

def Works (r : R) (domain : R → Prop) {M : Type} (send : R → M) : Prop :=
  ∃ read : M → Answer, ∀ a, domain a → Correct r a (read (send a))

open scoped Classical in
def endsHeavy (a : R) : Bool := decide (25 < a)

open scoped Classical in
def above (r a : R) : Bool := decide (cut r < a)

open scoped Classical in
def report (r a : R) : Answer :=
  if a < cut r then .sixty else if a = cut r then .tie else .oneFifty

variable [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
   {r a : R} (hr : 0 < r) (he : 2*r^240 = 1)

include hr he

theorem correct_iff (ha : Valid a) (v : Answer) :
    Correct r a v ↔ v = report r a := by
  have hw := winner_iff hr he ha.1 ha.2
  cases v <;> simp only [Correct, hw.1, hw.2.1, hw.2.2, report] <;> split <;> grind

theorem reports :
    report r 20 = .sixty ∧ report r 26 = .sixty ∧
    report r (cut r) = .tie ∧ report r 27 = .oneFifty ∧ report r 30 = .oneFifty := by
  have := interior hr he
  unfold report
  grind

theorem distinguishes {D : R → Prop} {M : Type} {send : R → M}
    (ok : Works r D send) {x y : R} (vx : Valid x) (vy : Valid y)
    (hx : D x) (hy : D y) (diff : report r x ≠ report r y) : send x ≠ send y := by
  obtain ⟨read, good⟩ := ok
  have ex := (correct_iff hr he vx _).mp (good x hx)
  have ey := (correct_iff hr he vy _).mp (good y hy)
  intro eq
  exact diff (ex.symm.trans ((congrArg read eq).trans ey))

theorem original_pair :
    Works r (fun a => a = 20 ∨ a = 30) endsHeavy ∧
    ∀ send : R → Bool, Works r (fun a => a = 20 ∨ a = 30) send →
      send 20 ≠ send 30 := by
  obtain ⟨h,_,_,_,k⟩ := reports hr he
  constructor
  · refine ⟨fun b => if b then .oneFifty else .sixty, ?_⟩
    intro a ha
    apply (correct_iff hr he (a:=a) (by unfold Valid; grind) _).mpr
    rcases ha with rfl | rfl <;> simp only [endsHeavy, decide_eq_true_eq] <;> grind
  · intro send ok
    exact distinguishes hr he ok (by unfold Valid; grind) (by unfold Valid; grind)
        (.inl rfl) (.inr rfl) (by grind)

theorem ends_bit_fails : ¬ Works r (Strict r) endsHeavy := by
  intro ok
  have hd := interior hr he
  have reps := reports hr he
  have ne := distinguishes hr he ok (x:=26) (y:=27)
    (by unfold Valid; grind) (by unfold Valid; grind)
    (by unfold Strict Valid; grind) (by unfold Strict Valid; grind) (by grind)
  exact ne (by simp [endsHeavy, show (25:R)<26 by grind, show (25:R)<27 by grind])

/-- Any working bit has the threshold partition, up to swapping its labels. -/
theorem one_bit_iff (send : R → Bool) :
    Works r (Strict r) send ↔
    ∀ a, Strict r a → (send a = send 26 ↔ a < cut r) := by
  have hd := interior hr he
  have reps := reports hr he
  have vl : Strict r 26 := by unfold Strict Valid; grind
  have vh : Strict r 27 := by unfold Strict Valid; grind
  constructor
  · intro ok a ha
    have diff := distinguishes hr he ok vl.1 vh.1 vl vh (by grind)
    have hn := ha.2
    constructor
    · intro same
      apply Classical.byContradiction
      intro no
      exact distinguishes hr he ok ha.1 vl.1 ha vl (by unfold report; grind) same
    · intro left
      have other := distinguishes hr he ok ha.1 vh.1 ha vh (by unfold report; grind)
      cases e₁ : send a <;> cases e₂ : send 26 <;> cases e₃ : send 27 <;> grind
  · intro good
    refine ⟨fun b => if b = send 26 then .sixty else .oneFifty, ?_⟩
    intro a ha
    apply (correct_iff hr he ha.1 _).mpr
    have := good a ha
    have hn := ha.2
    unfold report
    grind

theorem one_bit_suffices : Works r (Strict r) (above r) := by
  apply (one_bit_iff hr he _).mpr
  intro a ha
  have hn := ha.2
  have hd := interior hr he
  simp only [above, show ¬ cut r < 26 by grind, decide_false, decide_eq_false_iff_not]
  grind

theorem zero_bits_fail : ¬ ∃ send : R → Unit, Works r (Strict r) send := by
  rintro ⟨send,ok⟩
  have := interior hr he
  have reps := reports hr he
  exact distinguishes hr he ok (x:=26) (y:=27)
    (by unfold Valid; grind) (by unfold Valid; grind)
    (by unfold Strict Valid; grind) (by unfold Strict Valid; grind)
    (by grind) (Subsingleton.elim _ _)

/-- Including equality, three distinct messages are necessary and sufficient. -/
theorem three_messages :
    Works r Valid (report r) ∧ ¬ ∃ send : R → Bool, Works r Valid send := by
  constructor
  · exact ⟨id,fun _ h => (correct_iff hr he h _).mpr rfl⟩
  · rintro ⟨send,ok⟩
    have hd := interior hr he
    have reps := reports hr he
    have va : Valid (26:R) := by unfold Valid; grind
    have vb : Valid (cut r) := by unfold Valid; grind
    have vc : Valid (27:R) := by unfold Valid; grind
    have ab := distinguishes hr he ok va vb va vb (by grind)
    have ac := distinguishes hr he ok va vc va vc (by grind)
    have bc := distinguishes hr he ok vb vc vb vc (by grind)
    cases e₁ : send 26 <;> cases e₂ : send (cut r) <;> cases e₃ : send 27 <;> grind

end
end OtherBit

/-! # What changes when the histogram is already known? -/
namespace OtherBit
noncomputable section
variable {R : Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R]
  [Std.IsLinearOrder R] [OrderedRing R] {r a : R}
  (hr : 0 < r) (he : 2*r^240 = 1)
include hr he

/-- If the larger share is a, the histogram admits two symmetric layouts.
Knowing which one was used is worth a bit exactly when a reaches the cutoff,
if a tie must be reported separately. -/
theorem histogram (l : 25 ≤ a) (u : a ≤ 50) :
    Works r (fun x => x = a ∨ x = 50-a) endsHeavy ∧
    ((∃ send : R → Unit, Works r (fun x => x = a ∨ x = 50-a) send) ↔ a < cut r) := by
  have h := interior hr he
  have v : Valid a := by unfold Valid; grind
  have w : Valid (50-a) := by unfold Valid; grind
  have other : report r (50-a) = .sixty := by unfold report; grind
  constructor
  · refine ⟨fun b => if b then report r a else .sixty, ?_⟩
    intro x hx
    apply (correct_iff hr he (a:=x) (by unfold Valid; grind) _).mpr
    rcases hx with rfl | rfl <;> simp only [endsHeavy, decide_eq_true_eq] <;>
      unfold report <;> grind
  · constructor
    · rintro ⟨send,ok⟩
      apply Classical.byContradiction
      intro no
      exact distinguishes hr he ok v w (.inl rfl) (.inr rfl)
        (by unfold report; grind) (Subsingleton.elim _ _)
    · intro low
      refine ⟨fun _ => (), fun _ => .sixty, ?_⟩
      intro x hx
      have vx : Valid x := by unfold Valid; grind
      exact (winner_iff hr he vx.1 vx.2).1.mpr (by grind)

/-- No rounding a near-tie is required when percentages are whole numbers. -/
theorem whole_percent (n : Nat) (hn : n ≤ 50) :
    (Lower r (n:R) slow fast ↔ n ≤ 26) ∧
    (Lower r (n:R) fast slow ↔ 27 ≤ n) ∧ ¬Tied r (n:R) := by
  have hi := nat_le_cast (R:=R) hn
  rw [← Semiring.ofNat_eq_natCast 50] at hi
  have w := winner_iff hr he (nat_nonneg_cast n) hi
  have pin := interior hr he
  rcases Nat.lt_or_ge n 27 with l | g
  · have k : n ≤ 26 := by omega
    have h := nat_le_cast (R:=R) k
    rw [← Semiring.ofNat_eq_natCast 26] at h
    grind
  · have h := nat_le_cast (R:=R) g
    rw [← Semiring.ofNat_eq_natCast 27] at h
    grind

end
end OtherBit
