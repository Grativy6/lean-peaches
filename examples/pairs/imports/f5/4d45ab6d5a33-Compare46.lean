import Sweep46
namespace Window.Drift
open Window.K Window.Warning Window.Samples Window.Settling Window.Derivative Window.Missing Finset

-- Equality of readings when the two widths can be chosen independently.
theorem rising : StrictMono (sweep 9) := by
  intro a b h
  have x : mass 9 = 11 := rfl
  have p := Nat.pow_lt_pow_right (by decide : 1<2) h
  have shift (r : ℕ) := Nat.pow_le_pow_right (by decide : 0<2)
    (Nat.sub_le_sub_right h.le r)
  have v := shift 2
  have w := shift 3
  have y := shift 4
  have z := shift 5
  have u := shift 6
  unfold sweep later
  rw [x]
  omega

theorem normal9 {u : ℕ} (hu : 8≤u) : rows 9 u = sweep 9 (u-8) := by
  have h := all_widths (show 8≤9 by decide) (u-8)
  rw [show 9-1+(u-8)=u by omega] at h
  exact h

theorem normal11 {v : ℕ} (hv : 10≤v) : rows 11 v = sweep 9 (v-10) := by
  have h := all_widths (show 8≤11 by decide) (v-10)
  rw [show 11-1+(v-10)=v by omega] at h
  exact h

theorem floor46 (t : ℕ) : 48 ≤ sweep 9 t :=
  (show 48 = sweep 9 0 by rfl).le.trans (rising.monotone (Nat.zero_le _))

theorem low9 {u : ℕ} (h : u<8) : rows 9 u = early9 u :=
  audited early.1 (by decide) h

theorem low11 {v : ℕ} (h : v<10) : rows 11 v = early11 v :=
  audited early.2 (by decide) h

theorem match_all (u v : ℕ) :
    rows 9 u = rows 11 v ↔ (u≤5 ∧ v=u) ∨ (7≤u ∧ v=u+2) := by
  by_cases a : u<8
  · rw [low9 a]
    by_cases b : v<10
    · rw [low11 b]
      interval_cases u <;> interval_cases v <;> decide
    · rw [normal11 (by omega : 10≤v)]
      have bound : early9 u ≤ 44 := by interval_cases u <;> decide
      have := floor46 (v-10)
      omega
  · rw [normal9 (by omega : 8≤u)]
    by_cases b : v<10
    · rw [low11 b]
      have bound : early11 v ≤ 44 := by interval_cases v <;> decide
      have := floor46 (u-8)
      omega
    · rw [normal11 (by omega : 10≤v),rising.injective.eq_iff]
      omega

theorem edge (w : ℕ) : rows 9 w = rows 11 (w+2) ↔ 7≤w := by
  rw [match_all]
  omega

theorem unmatched (u : ℕ) : (∀ v, rows 9 u ≠ rows 11 v) ↔ u=6 := by
  simp only [ne_eq,match_all]
  constructor
  · intro h
    have x := h u
    have y := h (u+2)
    omega
  · rintro rfl v
    omega

-- A concrete discriminator in ordinary rows beyond every lower cutoff.
theorem ten (d N : ℕ) : 10 ∈ support 46 6 d N ↔ d≤10 := by
  constructor
  · intro h
    by_contra! bad
    rw [projected46 (by decide) bad] at h
    exact (by decide +kernel : 10 ∉ proj seeds46 6) h
  · intro h
    exact arbitrarily_late (p:=5) (by decide) (lowers 10 h extra46) 6 N

theorem only_ten (N r : ℕ) :
    r ∈ support 46 6 9 N ∧ r ∉ support 46 6 11 N ↔ r=10 := by
  have a := (ten 9 N).mpr (by decide)
  have b : 10 ∉ support 46 6 11 N := mt (ten 11 N).mp (by decide)
  have eq : insert 10 (support 46 6 11 N)=support 46 6 9 N := by
    refine eq_of_subset_of_card_le (insert_subset a (stronger (by decide) _ _ _)) ?_
    rw [card_insert_of_notMem b,arbitrary_start 46 6 9,arbitrary_start 46 6 11]
    change rows 9 6 ≤ rows 11 6+1
    rw [low9 (by decide),low11 (by decide)]
    decide
  rw [←eq,mem_insert]
  constructor
  · rintro ⟨h,u⟩
    exact h.resolve_right u
  · rintro rfl
    exact ⟨Or.inl rfl,b⟩

end Window.Drift
