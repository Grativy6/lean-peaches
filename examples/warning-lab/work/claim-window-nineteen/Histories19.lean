import OneMore19
namespace Window.Nineteen
open Window.K

set_option exponentiation.threshold 2000

/-- A single consistent notebook starting with two digits.
    Each entry is the ending itself, with no hidden higher digits. -/
structure Notebook (rows : ℕ → ℕ) : Prop where
  small : ∀ d, rows d<19^(d+2)
  agrees : ∀ d, ways (rows d) 16 ≡ 2^1031 [MOD 19^(d+2)]
  keeps : ∀ d, rows (d+1) ≡ rows d [MOD 19^(d+2)]

theorem Route.notebook (r : Route) : Notebook r.row :=
  ⟨r.row_small,fun d => (r.live d).of_dvd (pow_dvd_pow 19 (by omega : d+2≤d+3)),
    fun _ => r.down (Nat.le_succ _)⟩

variable {rows : ℕ → ℕ}

theorem Notebook.row_options (h : Notebook rows) (d : ℕ) :
    rows d=west.row d ∨ rows d=east.row d := by
  have a : matchesAt d (rows (d+1)) := h.agrees (d+1)
  have k := (h.keeps d).symm
  rcases (one_more d _).mp a with l|r
  · exact .inl ((k.trans l).eq_of_lt_of_lt (h.small _) (west.row_small _))
  · exact .inr ((k.trans r).eq_of_lt_of_lt (h.small _) (east.row_small _))

theorem Notebook.first_entry (h : Notebook rows) (d : ℕ) : rows d%361=rows 0 := by
  induction d with
  | zero => exact Nat.mod_eq_of_lt (h.small 0)
  | succ d ih =>
    have t : rows (d+1) ≡ rows d [MOD 19^2] :=
      (h.keeps d).of_dvd (pow_dvd_pow _ (by omega : 2≤d+2))
    exact Eq.trans t ih

theorem Notebook.determined (h : Notebook rows) {f : ℕ → ℕ} (v : Notebook f)
    (same : rows 0=f 0) : rows=f := by
  funext d
  have m : rows d%361=f d%361 := by rw [h.first_entry,v.first_entry,same]
  rcases h.row_options d with l|l <;> rcases v.row_options d with r|r
  · exact l.trans r.symm
  · rw [l,r,west.initial,east.initial] at m
    exact absurd m (by decide)
  · rw [l,r,east.initial,west.initial] at m
    exact absurd m (by decide)
  · exact l.trans r.symm

theorem exactly_two (rows : ℕ → ℕ) :
    Notebook rows ↔ rows=west.row ∨ rows=east.row := by
  constructor
  · intro h
    exact (h.row_options 0).imp (h.determined west.notebook) (h.determined east.notebook)
  · rintro (rfl|rfl)
    · exact west.notebook
    · exact east.notebook

theorem starts_apart : west.row 0=214 ∧ east.row 0=290 := by decide +kernel

theorem no_fixed_row (n : ℕ) :
    ¬∀ d : ℕ, ways n 16 ≡ 2^1031 [MOD 19^d] := by
  intro h
  let m := max (ways n 16) (2^1031)
  have high := Nat.lt_pow_succ_log_self (by decide : 1<19) m
  exact two_tests.2.2 ⟨n,(h _).eq_of_lt_of_lt ((le_max_left _ _).trans_lt high)
    ((le_max_right _ _).trans_lt high)⟩

theorem cannot_represent (h : Notebook rows) :
    ¬∃ n, ∀ d, rows d=n%19^(d+2) := by
  rintro ⟨n,e⟩
  apply no_fixed_row n
  intro d
  have g := h.agrees d
  rw [e] at g
  have u := Window.Growing.mod_coprime (Odd.pow (by decide : Odd (19:ℕ)))
    ((by decide +kernel : Nat.Coprime 19 (16:ℕ).factorial).pow_left (d+2))
    (Nat.mod_modEq n (19^(d+2))).symm
  exact (u.trans g).of_dvd (pow_dvd_pow _ (by omega))

end Window.Nineteen
