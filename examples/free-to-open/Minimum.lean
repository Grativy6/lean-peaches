import Std

/-!
# How many uncertain links are necessary?

Each world records the links that are on. A monotone predicate returns true
when the route is blocked. Every complementary pair shows both values at
every link. We ask when the same predicate can block both worlds of one
pair, clear both of another, and split a third.

The answer is four. If we retain only the requirement that each link shows
both values, allowing larger families of worlds, the answer drops to three.
-/

namespace Peach151.Minimum

abbrev Bits (n : Nat) := Fin n → Bool

variable {n : Nat}

def flip (x : Bits n) : Bits n := fun i => !(x i)

def IsMonotone (F : Bits n → Bool) : Prop :=
  ∀ ⦃x y : Bits n⦄, (∀ i, x i = true → y i = true) → F x = true → F y = true

def Uniform (F : Bits n → Bool) (x : Bits n) (b : Bool) : Prop :=
  F x = b ∧ F (flip x) = b

/-- A blocked world must have some link that the clear world lacks. -/
theorem separator {F : Bits n → Bool} (mono : IsMonotone F) {x y : Bits n}
    (hx : F x = true) (hy : F y = false) :
    ∃ i, x i = true ∧ y i = false := by
  apply Decidable.byContradiction
  intro none
  have sub : ∀ i, x i = true → y i = true := by
    intro i hi
    cases e : y i with
    | false => exact False.elim (none ⟨i, hi, e⟩)
    | true => rfl
  exact Bool.noConfusion (hy.symm.trans (mono sub hx))

private theorem distinct {x : Bits n} {i j : Fin n}
    (hi : x i = true) (hj : x j = false) : i ≠ j := by
  intro eq
  exact Bool.noConfusion (hi.symm.trans ((congrArg x eq).trans hj))

/-- Comparing the two blocked worlds with the two clear ones forces
    coordinates of all four types 10, 11, 00 and 01 in the rows x and y. -/
theorem pair_lower_bound {F : Bits n → Bool} (mono : IsMonotone F)
    {x y : Bits n} (blocked : Uniform F x true) (clear : Uniform F y false) :
    4 ≤ n := by
  obtain ⟨i, xi, yi⟩ := separator mono blocked.1 clear.1
  obtain ⟨j, xj, yj⟩ := separator mono blocked.1 clear.2
  obtain ⟨k, xk, yk⟩ := separator mono blocked.2 clear.1
  obtain ⟨l, xl, yl⟩ := separator mono blocked.2 clear.2
  simp only [flip, Bool.not_eq_true', Bool.not_eq_false'] at xk xl yj yl
  have ji := distinct yj yi
  have ik := distinct xi xk
  have il := distinct xi xl
  have jk := distinct xj xk
  have jl := distinct xj xl
  have lk := distinct yl yk
  omega

/-- Three complementary pairs with different outcomes under one rule. -/
def PairCollision (n : Nat) : Prop :=
  ∃ (F : Bits n → Bool) (x y z : Bits n), IsMonotone F ∧
    Uniform F x true ∧ Uniform F y false ∧ F z ≠ F (flip z)

/-- Two paths with two links each. Later coordinates have no effect. -/
def twoPaths (h : 4 ≤ n) (x : Bits n) : Bool :=
  (x ⟨0, by omega⟩ && x ⟨1, by omega⟩) || (x ⟨2, by omega⟩ && x ⟨3, h⟩)

theorem twoPaths_monotone (h : 4 ≤ n) : IsMonotone (twoPaths h) := by
  intro x y sub hx
  simp only [twoPaths, Bool.or_eq_true, Bool.and_eq_true] at hx ⊢
  exact hx.imp (And.imp (sub _) (sub _)) (And.imp (sub _) (sub _))

/-- At four links use 1100 / 0011, 1010 / 0101 and 1111 / 0000. -/
theorem pair_collision_iff : PairCollision n ↔ 4 ≤ n := by
  constructor
  · rintro ⟨_, _, _, _, mono, blocked, clear, _⟩
    exact pair_lower_bound mono blocked clear
  · intro h
    refine ⟨twoPaths h, fun i => decide (i.val < 2), fun i => i.val == 0 || i.val == 2,
      fun _ => true, twoPaths_monotone h, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ?_⟩
    exact Bool.noConfusion

/-! ## Larger families with the same one-coordinate supports

We may take each homogeneous family to be the entire corresponding fiber
of F. The union of the two fibers supplies the mixed family. Nonemptiness
is explicit so the zero-coordinate case is covered too.
-/

/-- Every bit takes both values among the worlds with answer b. -/
def FullSupport (F : Bits n → Bool) (b : Bool) : Prop :=
  (∃ x, F x = b) ∧ ∀ (i : Fin n) (v : Bool), ∃ x, F x = b ∧ x i = v

/-- Take a link i absent from some blocked world. That world needs
    two other links. A single link j would suffice only if every clear
    world had j off. -/
theorem support_lower_bound {F : Bits n → Bool} (mono : IsMonotone F)
    (blocked : FullSupport F true) (clear : FullSupport F false) :
    3 ≤ n := by
  obtain ⟨x, hx⟩ := blocked.1
  obtain ⟨y, hy⟩ := clear.1
  obtain ⟨i, _, _⟩ := separator mono hx hy
  obtain ⟨x', hx', xi⟩ := blocked.2 i false
  obtain ⟨j, xj, _⟩ := separator mono hx' hy
  obtain ⟨y', hy', yj⟩ := clear.2 j true
  obtain ⟨k, xk, yk⟩ := separator mono hx' hy'
  have ji := distinct xj xi
  have ki := distinct xk xi
  have jk := distinct yj yk
  omega

def majority (x : Bits 3) : Bool :=
  (x 0 && x 1) || (x 1 && x 2) || (x 2 && x 0)

/-- Weight-two worlds all block, weight-one worlds all clear.
    Each family displays both values at every link. -/
theorem majority_example :
    IsMonotone majority ∧ FullSupport majority true ∧ FullSupport majority false := by
  have weights : ∀ i : Fin 3,
      majority (fun j => decide (j ≠ i)) = true ∧
      majority (fun j => decide (j = i)) = false := by decide
  have other : ∀ i : Fin 3, ∃ j, i ≠ j := by decide
  refine ⟨?_, ⟨⟨_, (weights 0).1⟩, ?_⟩, ⟨⟨_, (weights 0).2⟩, ?_⟩⟩
  · intro x y sub hx
    simp only [majority, Bool.or_eq_true, Bool.and_eq_true] at hx ⊢
    exact hx.imp (Or.imp (And.imp (sub _) (sub _)) (And.imp (sub _) (sub _)))
      (And.imp (sub _) (sub _))
  · intro i v
    cases v with
    | false => exact ⟨_, (weights i).1, by simp⟩
    | true =>
      obtain ⟨j, hij⟩ := other i
      exact ⟨_, (weights j).1, by simp [hij]⟩
  · intro i v
    cases v with
    | false =>
      obtain ⟨j, hij⟩ := other i
      exact ⟨_, (weights j).2, by simp [hij]⟩
    | true => exact ⟨_, (weights i).2, by simp⟩

end Peach151.Minimum
