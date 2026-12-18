import PairSums

/-!
# Exactly one bad reading

A packet is sent with labels fixed. A substitution can replace any one
entry by any real number. Neither a location nor an erasure flag is supplied.
All comparisons in this module are exact.
-/

noncomputable section
namespace EightReadings
open scoped Classical

abbrev Data := Fin 6 → ℝ
abbrev Packet := Fin 8 → ℝ

/-- Edge order AB, AC, AD, BC, BD, CD. -/
noncomputable def first (x : Data) : ℝ :=
  -x 0 + x 1 + x 2 + x 3 + x 4 - x 5

noncomputable def second (x : Data) : ℝ :=
  -7*x 0 + 3*x 1 + 5*x 2 + 21*x 3 + 35*x 4 - 15*x 5

noncomputable def encode (x : Data) : Packet :=
  ![x 0, x 1, x 2, x 3, x 4, x 5, first x, second x]

noncomputable def edges (y : Packet) : Data :=
  ![y 0, y 1, y 2, y 3, y 4, y 5]

noncomputable def r (y : Packet) := y 6 - first (edges y)
noncomputable def s (y : Packet) := y 7 - second (edges y)

inductive Diagnosis
  | clean
  | bad (slot : Fin 8)
  | inconsistent

/-- The last two channels are horizontal and vertical. The other six are
distinct lines of finite, nonzero slope. -/
noncomputable def identify (u v : ℝ) : Diagnosis :=
  if u = 0 then (if v = 0 then .clean else .bad 7)
  else if v = 0 then .bad 6
  else if v = 7*u then .bad 0
  else if v = 3*u then .bad 1
  else if v = 5*u then .bad 2
  else if v = 21*u then .bad 3
  else if v = 35*u then .bad 4
  else if v = 15*u then .bad 5
  else .inconsistent

noncomputable def locate (y : Packet) : Diagnosis := identify (r y) (s y)

/-- Recover the signed size of the error from one residual. -/
noncomputable def amount (i : Fin 8) (u v : ℝ) : ℝ :=
  ![u, -u, -u, -u, -u, u, u, v] i

/-- Leave inconsistent input untouched. Inspect locate before accepting. -/
noncomputable def repair (y : Packet) : Packet :=
  fun j => if locate y = .bad j then y j - amount j (r y) (s y) else y j

noncomputable def decode (y : Packet) : Data := edges (repair y)

/-- The additive model includes replacement by any value and no change. -/
noncomputable def bump (y : Packet) (i : Fin 8) (e : ℝ) : Packet :=
  fun j => if j = i then y j + e else y j

noncomputable def col (i : Fin 8) (e : ℝ) : ℝ × ℝ :=
  ![(e,7*e), (-e,-3*e), (-e,-5*e), (-e,-21*e), (-e,-35*e), (e,15*e), (e,0), (0,e)] i

theorem read_edges (x : Data) : edges (encode x) = x := by
  funext i
  fin_cases i <;> rfl

set_option maxHeartbeats 2500000 in
theorem residuals (x : Data) (i : Fin 8) (e : ℝ) :
    (r (bump (encode x) i e), s (bump (encode x) i e)) = col i e := by
  fin_cases i <;> apply Prod.ext <;>
    simp +decide [r, s, edges, first, second, bump, encode, col] <;> ring

theorem slopes (i : Fin 8) {e : ℝ} (h : e ≠ 0) :
    identify (col i e).1 (col i e).2 = .bad i := by
  fin_cases i <;> norm_num [identify, col, h, mul_neg] <;> rfl

theorem amount_col (i : Fin 8) (e : ℝ) :
    amount i (col i e).1 (col i e).2 = e := by
  fin_cases i <;> simp [amount, col]

theorem clean (x : Data) : locate (encode x) = .clean := by
  rw [locate, r, s, read_edges]
  simp [identify, encode]

theorem find_error (x : Data) (i : Fin 8) {e : ℝ} (h : e ≠ 0) :
    locate (bump (encode x) i e) = .bad i := by
  have a := residuals x i e
  exact (congrArg (fun t : ℝ × ℝ => identify t.1 t.2) a).trans (slopes i h)

theorem repair_error (x : Data) (i : Fin 8) (e : ℝ) :
    repair (bump (encode x) i e) = encode x := by
  by_cases h : e = 0
  · subst e
    have hz : bump (encode x) i 0 = encode x := by funext j; simp [bump]
    rw [hz]
    funext j
    simp [repair, clean]
  · have a := residuals x i e
    funext j
    rw [repair, find_error x i h]
    by_cases he : j = i
    · subst j
      simp only [if_true]
      have err : amount i (r (bump (encode x) i e)) (s (bump (encode x) i e)) = e :=
        (congrArg (fun t : ℝ × ℝ => amount i t.1 t.2) a).trans (amount_col i e)
      rw [err]
      simp [bump]
    · simp [he, Ne.symm he, bump]

/-- All the decoder sees is y. The premise lets the proof reason about the
transmission, including the case where nothing was changed. -/
theorem correct (x : Data) (y : Packet) (i : Fin 8)
    (h : ∀ j, j ≠ i → y j = encode x j) :
    repair y = encode x ∧ decode y = x ∧
    locate y = (if y i = encode x i then .clean else .bad i) := by
  have eq : y = bump (encode x) i (y i - encode x i) := by
    funext j
    by_cases hji : j = i
    · subst j; simp [bump]
    · simp [bump, hji, h j hji]
  have fix : repair y = encode x := by rw [eq, repair_error]
  refine ⟨fix, by rw [decode, fix, read_edges], ?_⟩
  split_ifs with hi
  · have same : y = encode x := by
      funext j
      by_cases hj : j = i
      · subst j; exact hi
      · exact h j hj
    rw [same, clean]
  · exact (congrArg locate eq).trans (find_error x i (sub_ne_zero.mpr hi))

end EightReadings
