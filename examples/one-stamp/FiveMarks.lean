import EveryBook
import EveryLower

/-! # The exact cost of choosing one rule in advance at budget two -/
namespace ClosingTime.EveryBook
variable {d k m : Nat}

/-- One saved reading cannot work for every survivor, even with infinitely
many available marks. A possible original can itself become the survivor. -/
theorem no_constant_reading {T : Type} {tag : Book → T} (pos : 0 < d)
    (ok : Detects d tag) :
    ¬∃ v, ∀ z : Book, z.Nodup →
      ∀ k, 0 < k → k ≤ d → ∃ x, Possible d x z ∧ lost x z = k ∧ tag x = v := by
  rintro ⟨v, all⟩
  obtain ⟨x, h, _, ex⟩ := all [] .nil 1 (by decide) pos
  obtain ⟨y, hy, ly, ey⟩ := all x h.1 1 (by decide) pos
  exact detects_iff.mp ok y x hy (fun e => by
    have := (zero_iff hy).mpr e
    omega) (ey.trans ex.symm)

/-- Budgets zero and one have a vacuous or singleton set of positive losses. -/
theorem small_iff (small : d ≤ 1) :
    (∃ tag : Book → Fin m, Universal d tag) ↔ d+1 ≤ m := by
  constructor
  · rintro ⟨tag, ok, _⟩
    exact (minimum d m).mp ⟨tag, ok⟩
  · intro room
    refine ⟨dial m (by omega), (dial_iff _).mpr room, fun z hz =>
      ⟨dial m (by omega) (z ++ extra 1 1 z), ?_⟩⟩
    intro k pk bd
    have := extend_ok (d := 1) (k := 1) (by decide) hz (by decide)
    have ed : d = 1 := by omega
    have ek : k = 1 := by omega
    subst d k
    exact ⟨_, this.1, this.2, rfl⟩

def weight (a : Nat) : Nat := if a % 2 = 0 then 2 else 1
def total (x : Book) : Nat := x.foldr (fun a n => weight a + n) 0
@[simp] theorem total_nil : total [] = 0 := rfl
@[simp] theorem total_cons (a : Nat) (xs : Book) : total (a::xs) = weight a + total xs := rfl

theorem total_append (x y : Book) : total (x++y) = total x + total y := by
  induction x with
  | nil => simp
  | cons a x ih => simp [ih, Nat.add_assoc]

theorem total_bounds {x y : Book} (sub : y.Sublist x) :
    total y + x.length ≤ total x + y.length ∧
    total x + 2*y.length ≤ total y + 2*x.length := by
  induction sub with
  | slnil => simp
  | cons a h ih =>
    simp only [total_cons, List.length_cons]
    have : 1 ≤ weight a ∧ weight a ≤ 2 := by unfold weight; split <;> omega
    omega
  | cons₂ a h ih =>
    simp only [total_cons, List.length_cons]
    omega

def five (x : Book) : Fin 5 := ⟨total x % 5, Nat.mod_lt _ (by decide)⟩

theorem five_detects : Detects 2 five := by
  apply detects_iff.mpr
  intro x y h ne eq
  have delta := total_bounds h.2.1
  have le := h.2.1.length_le
  have hi := h.2.2
  have e : total x % 5 = total y % 5 := congrArg Fin.val eq
  exact ne (h.2.1.eq_of_length (by omega)).symm

theorem two_total (z : Book) (pk : 0 < k) (bd : k ≤ 2) :
    total (extra 2 k z) = 2 := by
  rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl <;>
    simp [extra, List.range'_succ, weight] <;> repeat' first | omega | split

/-- One new even ID or two new odd IDs always add the same two units. -/
theorem five_universal : Universal 2 five := by
  refine ⟨five_detects, fun z hz => ⟨⟨(total z + 2) % 5, Nat.mod_lt _ (by decide)⟩, ?_⟩⟩
  intro k pk bd
  have h := extend_ok (d := 2) (by decide) hz bd
  exact ⟨_, h.1, h.2, by simp [five, total_append, two_total z pk bd]⟩

/-- The public question, with the capacity m left free. -/
theorem five_iff :
    (∃ tag : Book → Fin m, Universal 2 tag) ↔ 5 ≤ m := by
  constructor
  · rintro ⟨tag, ok, all⟩
    exact universal_diamond_lower (by decide) ok all
  · intro room
    refine ⟨fun z => Fin.castLE room (five z), detects_iff.mpr ?_, ?_⟩
    · intro x y h ne eq
      exact detects_iff.mp five_detects x y h ne (Fin.ext (congrArg (fun a : Fin m => a.val) eq))
    · intro z nz
      obtain ⟨v, all⟩ := five_universal.2 z nz
      refine ⟨Fin.castLE room v, fun k pk bd => ?_⟩
      obtain ⟨x, h, l, eq⟩ := all k pk bd
      exact ⟨x, h, l, congrArg (Fin.castLE room) eq⟩

end ClosingTime.EveryBook
