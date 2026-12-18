import HistorySimplex
import Mathlib.Data.Sym.Card
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Tactic.FinCases

/-!
# What did the diagonal remember?

For d opposite pairs, keep the signed balance on each axis and the batch size.
Every possible multiset with that report is obtained by distributing the hidden
cancelling pairs. The second part connects this count to the six outer products
from the twelve-chair coordinates. Order is never part of a multiset.
-/

noncomputable section
open Finset HistorySimplex
namespace Diagonal

/-- Plus and minus multiplicities on d axes. -/
abbrev Counts (d : ℕ) := Fin d → ℕ × ℕ

variable {d : ℕ}

noncomputable def size (c : Counts d) : ℕ := ∑ i, ((c i).1 + (c i).2)
noncomputable def balance (c : Counts d) (i : Fin d) : ℤ := ((c i).1 : ℤ) - (c i).2
noncomputable def pairs (c : Counts d) (i : Fin d) : ℕ := min (c i).1 (c i).2
noncomputable def visible (z : Fin d → ℤ) : ℕ := ∑ i, (z i).natAbs

noncomputable def restore (z : Fin d → ℤ) (t : Fin d → ℕ) : Counts d :=
  fun i => ((z i).toNat + t i, (-z i).toNat + t i)

theorem roundtrip (c : Counts d) : restore (balance c) (pairs c) = c := by
  funext i
  apply Prod.ext <;> simp only [restore, balance, pairs] <;> omega

theorem balance_restore (z : Fin d → ℤ) (t : Fin d → ℕ) :
    balance (restore z t) = z := by
  funext i
  simp only [balance, restore]
  omega

theorem pairs_restore (z : Fin d → ℤ) (t : Fin d → ℕ) :
    pairs (restore z t) = t := by
  funext i
  simp only [pairs, restore]
  omega

theorem size_restore (z : Fin d → ℤ) (t : Fin d → ℕ) :
    size (restore z t) = visible z + 2 * ∑ i, t i := by
  rw [size, visible, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp only [restore]
  omega

theorem budget (c : Counts d) :
    size c = visible (balance c) + 2 * ∑ i, pairs c i := by
  simpa only [roundtrip] using size_restore (balance c) (pairs c)

def Fiber (z : Fin d → ℤ) (N : ℕ) :=
  {c : Counts d // balance c = z ∧ size c = N}

/-- Exact parametrization with T hidden pairs. Every possible observed
report has this form by the budget identity. -/
noncomputable def splitting (z : Fin d → ℤ) (T : ℕ) :
    Fiber z (visible z + 2 * T) ≃ {t : Fin d → ℕ // ∑ i, t i = T} where
  toFun c := ⟨pairs c.val, by
    have h := budget c.val
    rw [c.property.2, c.property.1] at h
    omega⟩
  invFun t := ⟨restore z t.val, balance_restore z t.val, by rw [size_restore, t.property]⟩
  left_inv c := by
    apply Subtype.ext
    change restore z (pairs c.val) = c.val
    simpa only [c.property.1] using roundtrip c.val
  right_inv t := Subtype.ext (pairs_restore z t.val)

/-- Exact number of hidden multisets. -/
theorem fiber_card (z : Fin d → ℤ) (T : ℕ) :
    Nat.card (Fiber z (visible z + 2*T)) = (d + T - 1).choose T := by
  let e := (splitting z T).trans (Sym.equivNatSumOfFintype (Fin d) T).symm
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Sym.card_sym_eq_choose, Fintype.card_fin]

/-- With the report fixed, a b-bit side label suffices exactly at this bound. -/
theorem bits_iff (z : Fin d → ℤ) (T b : ℕ) :
    Nonempty (Fiber z (visible z + 2*T) ↪ Fin (2^b)) ↔ (d + T - 1).choose T ≤ 2^b := by
  let e := (splitting z T).trans (Sym.equivNatSumOfFintype (Fin d) T).symm
  letI := Fintype.ofEquiv _ e.symm
  rw [← fiber_card z T, Nat.card_eq_fintype_card]
  constructor
  · rintro ⟨f⟩
    simpa using Fintype.card_le_of_injective f f.injective
  · intro h
    apply Function.Embedding.nonempty_of_card_le
    simpa using h

/-- At size 17 with just one net mark, there are 45 histories of counts.
Six additional bits suffice, and five fail. -/
theorem seventeen (z : Fin 3 → ℤ) (h : visible z = 1) :
    Nat.card (Fiber z 17) = 45 ∧ Nonempty (Fiber z 17 ↪ Fin (2^6)) ∧
      ¬ Nonempty (Fiber z 17 ↪ Fin (2^5)) := by
  have e : 17 = visible z + 2 * 8 := by omega
  rw [e, fiber_card, bits_iff, bits_iff]
  decide

/-! ## The six unoriented lines of the twelve-chair icosahedron -/

inductive Mark | xp | xm | yp | ym | zp | zm
  deriving DecidableEq, Fintype

abbrev V := ℝ × ℝ × ℝ

/-- In the order A, B, E, F, I, J from the twelve-chair experiment. -/
def u (t : ℝ) : Mark → V
  | .xp => (0, 1, t)
  | .xm => (0, 1, -t)
  | .yp => (t, 0, 1)
  | .ym => (-t, 0, 1)
  | .zp => (1, t, 0)
  | .zm => (1, -t, 0)

def signed : Mark → V
  | .xp => (1, 0, 0)
  | .xm => (-1, 0, 0)
  | .yp => (0, 1, 0)
  | .ym => (0, -1, 0)
  | .zp => (0, 0, 1)
  | .zm => (0, 0, -1)

/-- Flatten uuᵀ in row order, so Euclidean distance is Frobenius distance. -/
def outer (v : V) : Space 9 :=
  let (x, y, z) := v
  !₂[x^2, x*y, x*z, y*x, y^2, y*z, z*x, z*y, z^2]

def embed (t : ℝ) (i : Mark) : Space 9 := outer (u t i)

def read (t : ℝ) (m : Space 9) : V := (m 5 / t, m 6 / t, m 1 / t)

def fill (t : ℝ) (v : V) : Space 9 :=
  let (p, q, r) := v
  !₂[t^2*q^2+r^2, t*r, t*q, t*r, t^2*r^2+p^2, t*p, t*q, t*p, t^2*p^2+q^2]

variable {t : ℝ}

theorem forget_sign (x y z : ℝ) : outer (-x,-y,-z) = outer (x,y,z) := by
  simp [outer]

theorem read_mark (ht : t ≠ 0) (i : Mark) : read t (embed t i) = signed i := by
  cases i <;> simp [read, embed, outer, u, signed, ht]

theorem restored (ht : t ≠ 0) (i : Mark) : fill t (read t (embed t i)) = embed t i := by
  rw [read_mark ht]
  cases i <;> simp [fill, embed, outer, u, signed]

def dot (a b : V) : ℝ := a.1*b.1 + a.2.1*b.2.1 + a.2.2*b.2.2

theorem frobenius (a b : V) :
    dist (outer a) (outer b) ^ 2 = dot a a ^ 2 + dot b b ^ 2 - 2 * dot a b ^ 2 := by
  rcases a with ⟨x,y,z⟩
  rcases b with ⟨p,q,r⟩
  rw [dist_eq_norm, PiLp.norm_sq_eq_of_L2]
  simp [outer, Fin.sum_univ_succ, Real.norm_eq_abs, sq_abs, dot]
  ring

theorem length_sq (i : Mark) : dot (u t i) (u t i) = 1+t^2 := by
  cases i <;> simp [dot,u] <;> ring

theorem line_angle (h : t^2 = t+1) (i j : Mark) (ne : i ≠ j) :
    dot (u t i) (u t j) ^ 2 = t^2 := by
  cases i <;> cases j <;> try contradiction
  all_goals simp [u, dot, ← pow_two]
  all_goals
    rw [h]
    ring_nf
    nlinarith [h]

theorem golden : ∃ t : ℝ, 0 < t ∧ t^2 = t+1 := by
  refine ⟨(1+Real.sqrt 5)/2, by linarith [Real.sqrt_nonneg 5], ?_⟩
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]

theorem simplex (h : t^2 = t+1) : EqualGaps (embed t) (Real.sqrt (8*t^2)) := by
  intro i j ne
  apply (sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _)).mp
  rw [embed, embed, frobenius, length_sq, length_sq, line_angle h i j ne,
    Real.sq_sqrt (mul_nonneg (by norm_num) (sq_nonneg t))]
  rw [h]
  nlinarith [h]

theorem gap_pos (ht : 0 < t) : 0 < Real.sqrt (8*t^2) :=
  Real.sqrt_pos_of_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero ht.ne'))

theorem six_iff (ht : 0 < t) (h : t^2 = t+1) (b n : ℕ) :
    Handoff (embed t) b n ↔ 6 ≤ min (2^b) (n+1) := by
  rw [handoff_iff (gap_pos ht) (simplex h), show Fintype.card Mark = 6 by decide]

/-! ## The aggregate before and after projection -/

def weight (c : Counts 3) : Mark → ℝ
  | .xp => (c 0).1
  | .xm => (c 0).2
  | .yp => (c 1).1
  | .ym => (c 1).2
  | .zp => (c 2).1
  | .zm => (c 2).2

def full (t : ℝ) (c : Counts 3) : Space 9 := ∑ i, weight c i • embed t i

theorem sum_marks {E : Type} [AddCommMonoid E] (f : Mark → E) :
    ∑ i, f i = f .xp + (f .xm + (f .yp + (f .ym + (f .zp + f .zm)))) := by
  rw [show (univ : Finset Mark) = {.xp,.xm,.yp,.ym,.zp,.zm} by decide]
  simp

theorem weight_size (c : Counts 3) : ∑ i, weight c i = (size c : ℝ) := by
  rw [sum_marks]
  simp [weight, size, Fin.sum_univ_succ, add_assoc]

theorem weight_injective : Function.Injective weight := by
  intro c c' e
  funext i
  have h (j : Mark) := congrFun e j
  fin_cases i
  · exact Prod.ext (Nat.cast_injective (h .xp)) (Nat.cast_injective (h .xm))
  · exact Prod.ext (Nat.cast_injective (h .yp)) (Nat.cast_injective (h .ym))
  · exact Prod.ext (Nat.cast_injective (h .zp)) (Nat.cast_injective (h .zm))

/-- Keeping the whole sum at a fixed size distinguishes every multiset. -/
theorem full_unique (ht : 0 < t) (h : t^2 = t+1) {a b : Counts 3}
    (sz : size a = size b) (e : full t a = full t b) : a = b := by
  have hi := independent (gap_pos ht) (simplex h)
  rw [affineIndependent_iff_of_fintype] at hi
  let w := fun i => weight a i - weight b i
  have hw : ∑ i, w i = 0 := by
    simp only [w, sum_sub_distrib, weight_size, sz, sub_self]
  have hv : ∑ i, w i • embed t i = 0 := by
    simp only [w, sub_smul, sum_sub_distrib]
    exact sub_eq_zero.mpr e
  apply weight_injective
  funext i
  apply sub_eq_zero.mp
  apply hi w hw _ i
  rw [← univ.sum_smul_vsub_const_eq_weightedVSub w (embed t) (0 : Space 9) hw]
  simpa using hv

def triple (z : Fin 3 → ℤ) : V := (z 0, z 1, z 2)

theorem read_full (ht : t ≠ 0) (c : Counts 3) :
    read t (full t c) = triple (balance c) := by
  rw [full, sum_marks]
  simp [read, embed, u, weight, outer, triple, balance]
  refine ⟨?_,?_,?_⟩ <;> apply (div_eq_iff ht).mpr <;> ring

theorem read_full_iff (ht : t ≠ 0) (c : Counts 3) (z : Fin 3 → ℤ) :
    read t (full t c) = triple z ↔ balance c = z := by
  rw [read_full ht]
  constructor
  · intro h
    simp only [triple, Prod.mk.injEq, Int.cast_inj] at h
    funext i
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  · intro h
    rw [h]

/-- Distinct sums of N matrices compatible with the surviving entries. -/
def MatrixFiber (t : ℝ) (z : Fin 3 → ℤ) (N : ℕ) :=
  {m : Space 9 // read t m = triple z ∧
    ∃ c : Counts 3, size c = N ∧ m = full t c}

theorem matrix_card (ht : 0 < t) (h : t^2 = t+1) (z : Fin 3 → ℤ) (N : ℕ) :
    Nat.card (MatrixFiber t z N) = Nat.card (Fiber z N) := by
  let f : Fiber z N → MatrixFiber t z N := fun a =>
    ⟨full t a.val, (read_full_iff ht.ne' _ z).mpr a.property.1, a.val, a.property.2, rfl⟩
  have bij : Function.Bijective f := by
    constructor
    · intro a b e
      exact Subtype.ext (full_unique ht h (a.property.2.trans b.property.2.symm)
        (congrArg Subtype.val e))
    · rintro ⟨m, hz', c, sz, rfl⟩
      exact ⟨⟨c, (read_full_iff ht.ne' c z).mp hz', sz⟩, rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective f bij)).symm

/-- The 45 possibilities are distinct full matrix sums that project to
the same single signed mark. -/
theorem forty_five (ht : 0 < t) (h : t^2 = t+1) (z : Fin 3 → ℤ) (hz : visible z = 1) :
    Nat.card (MatrixFiber t z 17) = 45 :=
  (matrix_card ht h z 17).trans (seventeen z hz).1

/-! ## The triangle inside a fixed report -/

def diag (x y z : ℝ) : Space 9 := !₂[x,0,0,0,y,0,0,0,z]

def diff (a b : Fin 3 → ℕ) (i : Fin 3) : ℝ := (a i : ℝ) - b i

/-- The entire displacement between two allocations is on the diagonal. -/
theorem displacement (z : Fin 3 → ℤ) (a b : Fin 3 → ℕ) :
    full t (restore z a) - full t (restore z b) =
      diag (2*(t^2*diff a b 1 + diff a b 2))
           (2*(t^2*diff a b 2 + diff a b 0))
           (2*(t^2*diff a b 0 + diff a b 1)) := by
  rw [full, full, sum_marks, sum_marks]
  ext i
  fin_cases i <;> simp [diag, weight, restore, embed, outer, u, diff] <;> ring

theorem diag_norm (x y z : ℝ) : ‖diag x y z‖^2 = x^2 + y^2 + z^2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [diag, Fin.sum_univ_succ, Real.norm_eq_abs, sq_abs, add_assoc]

theorem diagonal_identity (h : t^2 = t+1) (x y z : ℝ) (s : x + y + z = 0) :
    (2*(t^2*y+z))^2 + (2*(t^2*z+x))^2 + (2*(t^2*x+y))^2 =
      8*t^2 * (x^2+y^2+z^2) := by
  have hz : z = -(x+y) := by linarith
  rw [hz, h]
  calc
    _ = 8*(t+1) * (x^2+y^2+(-(x+y))^2) +
          4*(t^2-(t+1)) * (x^2+y^2+(-(x+y))^2) := by ring
    _ = _ := by rw [h]; ring

/-- Every fixed-report lattice is an exact scaled copy of the integer
triangle a₀+a₁+a₂=T, with distances measured before erasure. -/
theorem triangle (h : t^2 = t+1) (z : Fin 3 → ℤ) (a b : Fin 3 → ℕ)
    (s : ∑ i, a i = ∑ i, b i) :
    dist (full t (restore z a)) (full t (restore z b)) ^ 2 =
      8*t^2 * ∑ i, (diff a b i)^2 := by
  have hs : ∑ i, diff a b i = 0 := by
    simp only [diff, sum_sub_distrib, ← Nat.cast_sum, s, sub_self]
  rw [dist_eq_norm, displacement, diag_norm]
  simp [Fin.sum_univ_succ, ← add_assoc] at hs ⊢
  exact diagonal_identity h _ _ _ hs

end Diagonal

#print axioms Diagonal.fiber_card
#print axioms Diagonal.bits_iff
#print axioms Diagonal.seventeen
#print axioms Diagonal.golden
#print axioms Diagonal.forget_sign
#print axioms Diagonal.simplex
#print axioms Diagonal.six_iff
#print axioms Diagonal.read_mark
#print axioms Diagonal.restored
#print axioms Diagonal.full_unique
#print axioms Diagonal.read_full_iff
#print axioms Diagonal.matrix_card
#print axioms Diagonal.forty_five
#print axioms Diagonal.displacement
#print axioms Diagonal.triangle
