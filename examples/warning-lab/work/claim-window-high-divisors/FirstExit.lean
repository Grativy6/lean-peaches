import ChooseBit
noncomputable section
namespace Window.High
open Finset Window.Block Window.K Window.Warning

variable {u r x y j i : ℕ}

theorem Lane.congruence (h : Lane u r) (a : ClassOne u r x) (j : ℕ) :
    ready u r x j ↔ climb u r j ≡ x [MOD 2^(start u r+j)] :=
  h.track (h.valid j).1 a (h.valid j).2.1

theorem Lane.low (h : Lane u r) (a : ClassOne u r x) (v : ready u r x j) :
    climb u r j = x % 2^(start u r+j) := by
  have b := (h.congruence a j).mp v
  exact (Nat.mod_eq_of_lt (h.valid j).2.2).symm.trans b

theorem Lane.minimum (h : Lane u r) (a : ClassOne u r x) (v : ready u r x j) :
    climb u r j ≤ x := (h.low a v).trans_le (Nat.mod_le _ _)

theorem weaker (v : ready u r x j) (le : i≤j) : ready u r x i :=
  dvd_trans (Nat.pow_dvd_pow _ (Nat.add_le_add_left le _)) v

theorem Lane.keeps (h : Lane u r) (le : i≤j) :
    climb u r i=climb u r j % 2^(start u r+i) :=
  h.low (h.valid j).1 (weaker (h.valid j).2.1 le)

theorem Lane.rising (h : Lane u r) : Monotone (climb u r) :=
  fun _ j le => h.minimum (h.valid j).1 (weaker (h.valid j).2.1 le)

def fits (u r j : ℕ) := 2^u*climb u r j≤Nat.lcmUpto (allowance u r)

theorem Lane.fits_iff (h : Lane u r) (j : ℕ) :
    fits u r j ↔ ∃ x, ClassOne u r x ∧ ready u r x j ∧ 2^u*x≤Nat.lcmUpto (allowance u r) := by
  constructor
  · exact fun a => ⟨_,(h.valid j).1,(h.valid j).2.1,a⟩
  · rintro ⟨x,a,v,small⟩
    exact (Nat.mul_le_mul_left _ (h.minimum a v)).trans small

def Exit (u r j : ℕ) := ¬fits u r j ∧ ∀ i<j, fits u r i

theorem Lane.first_iff (h : Lane u r) (j : ℕ) :
    Exit u r (j+1) ↔ fits u r j ∧ ¬fits u r (j+1) := by
  constructor
  · exact fun q => ⟨q.2 _ (Nat.lt_succ_self _),q.1⟩
  · rintro ⟨good,bad⟩
    exact ⟨bad,fun i le => (Nat.mul_le_mul_left _ (h.rising (Nat.le_of_lt_succ le))).trans good⟩

theorem Lane.fast (h : Lane u r) (a : ClassOne u r x)
    (v : ready u r x j) (size : x<2^(start u r+j)) : climb u r j=x :=
  (h.low a v).trans (Nat.mod_eq_of_lt size)

theorem Later.survives (h : Lane u r) (a : Later u r x) :
    ready u r x (threshold u r) := by
  rw [ready,h.cost_total]
  exact a.1.2.2

theorem Later.stays (h : Lane u r) (a : Later u r x) (le : j≤threshold u r) :
    fits u r j :=
  (h.fits_iff j).mpr ⟨_,a.cell h.big,weaker (a.survives h) le,a.2.1⟩

def choice (u r : ℕ) := climb u r (threshold u r)

theorem Later.forced (h : Lane u r) (a : Later u r x) : x=choice u r := by
  apply Eq.symm
  apply h.fast (a.cell h.big) (a.survives h)
  have v := within h.big h.pos a.1 (h.change (origin _ _) (origin _ _)).1
  rw [←h.precision,pow_add (2:ℕ) (cost u r)] at v
  exact Nat.lt_of_mul_lt_mul_left v

theorem Lane.later_iff (h : Lane u r) (x : ℕ) :
    Later u r x ↔ x=choice u r ∧ fits u r (threshold u r) ∧
      row u x≠2*allowance u r+1 := by
  constructor
  · exact fun a => ⟨a.forced h,a.stays h le_rfl,a.2.2⟩
  rintro ⟨rfl,small,other⟩
  obtain ⟨ok,low,_⟩ := h.valid (threshold u r)
  rw [ready,h.cost_total] at low
  unfold fits at small
  exact ⟨⟨ok.1,small.trans (Nat.le_mul_of_pos_right _ (by decide)),low⟩,small,other⟩

end Window.High
