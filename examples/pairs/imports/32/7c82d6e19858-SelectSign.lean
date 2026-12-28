import EndAt

noncomputable section
namespace Ends
open Stripes Stripes.Binary Stripes.Center Stripes.Expansion
variable {m y z : ℕ}

/-- The square criterion in ordinary integers. -/
theorem criterion (late : 28 ≤ m) :
    Reads m y ↔ 2^(m-5) ∣ squareForm y := by
  refine ⟨original_square,?_⟩
  intro root
  have raw : High (squareForm y:ℚ) (↑(m-5:ℕ)) := by
    rw [← Int.cast_natCast,Moments.high_int]
    exact_mod_cast root
  have price : Exact (45045:ℚ) 0 := by
    simpa using Seven.exact_odd (by decide : Odd 45045)
  have first : Exact (2:ℚ) 1 := by simpa using SquareTest.exact_two 1
  have val := ((first.high.mul raw).neg.div price)
  rw [Reads,first_value]
  convert val.of_le (by omega : (↑(m-4:ℕ):ℤ) ≤ 1+↑(m-5:ℕ)-0) using 1
  rw [squareForm];push_cast;ring

/-- A high remainder cannot be the short positive remainder forced by a loss. -/
def select (m y z : ℕ) : ℕ :=
  if 2*(right 1 3 m y % 2^(m-m.log2)) < 2^(m-m.log2) then z else y

theorem named (late : 28 ≤ m) (left : Mirror m y) (other : Mirror m z)
    (align : y+z=3*2^(m-6)) : Full m (right 1 3 m (select m y z)) := by
  unfold select
  split
  · rename_i low
    by_contra missed
    obtain ⟨big,pos,small⟩ :=
      gap_small late other.test (mirror_fit late other.top) missed other.floor other.top
    have div : 2^(m-m.log2) ∣ right 1 3 m y + right 1 3 m z := by
      have factor : 2^(m-m.log2) ∣ 2^(m-3)*1 :=
        dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
      rw [right,right,add_add_add_comm,align]
      exact dvd_add (dvd_add factor factor)
        (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _)
    have price := Nat.mod_eq_zero_of_dvd div
    rw [Nat.add_mod,Nat.mod_eq_of_lt (by omega)] at price
    omega
  · rename_i upper
    by_contra missed
    exact upper (gap_small late left.test (mirror_fit late left.top)
      missed left.floor left.top).2.2

/-- The top precision and the mixed certificate together. -/
def canPay (last budget : ℕ) : Prop :=
  ∃ D : Finset ℕ, D.card ≤ budget ∧ (∀ j ∈ D, j+2 ≤ precision) ∧
    ∀ m, 64 ≤ m → m ≤ last → mixed control m D

theorem exact_price {last budget : ℕ} (past : lastWidth ≤ last) :
    canPay last budget ↔ 64 ≤ budget ∧ last ≤ endAt := by
  constructor
  · rintro ⟨D,cost,inside,all⟩
    have enough := minimum_bits (x:=control) (D:=D) fun m lo hi => all m lo (hi.trans past)
    have late : 64 ≤ last := (by decide : 64 ≤ lastWidth).trans past
    exact ⟨enough.trans cost,(last_possible late).mp
      ⟨precision,exact_depth.1,D,inside,all _ late le_rfl⟩⟩
  · rintro ⟨cost,hi⟩
    exact ⟨slots revised,price.le.trans cost,fun _ hj => plan_depth new_marks hj,
      fun m low fit => plan_sound new_marks low (fit.trans hi)⟩

theorem small_width (late : 28 ≤ m) (early : m < 64) (y0 : Mirror m y) :
    Full m (right 1 3 m y) := by
  by_contra missed
  exact early.not_ge
    ((Nat.le_log2 (by omega : m≠0)).mp
      (gap_small late y0.test (mirror_fit late y0.top) missed y0.floor y0.top).1)

end Ends
