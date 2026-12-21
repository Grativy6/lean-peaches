import Travel
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.ModEq

/- This is the analysis of the job. Neither the job nor its reader
   tests the arithmetic of h. All lengths are quantified here. -/
namespace Arithmetic
open RingJob Selection Travel
open scoped Fin.NatCast

variable {h : ℕ} [NeZero h]

theorem all_positions {s : Fin h} (p : h.Coprime s.val) :
    Function.Surjective (visit s) := by
  apply Finite.surjective_of_injective
  intro i j e
  have u := congrArg Fin.val e
  simp only [visit,Fin.val_natCast] at u
  have v := Nat.ModEq.cancel_left_of_coprime p
    (show s.val*i.val ≡ s.val*j.val [MOD h] from u)
  change i.val%h=j.val%h at v
  rw [Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] at v
  exact Fin.ext v

theorem uniform_contradiction {w : Word h} (m : marked w) {s}
    (g : h.Coprime (s:Fin h).val) (e : move w s=w) : False := by
  obtain ⟨j,no⟩ := m.2
  obtain ⟨i,rfl⟩ := all_positions g j
  exact Bool.noConfusion (no.symm.trans ((visited e i.val).trans m.1))

theorem works (p : Nat.Prime h) (w : Word h) (m : marked w) : free w := by
  intro s e
  by_contra ne
  have l : 0<s.val := Nat.pos_of_ne_zero (fun q => ne (Fin.ext q))
  have g : h.Coprime s.val :=
    (p.coprime_iff_not_dvd).mpr (fun d => (Nat.not_le_of_gt s.isLt) (Nat.le_of_dvd l d))
  exact uniform_contradiction m g e

/-- A family made by repeating a change followed by d-1 holds. -/
def repeatBlock (h d : ℕ) : Word h := fun i => decide (i.val % d=0)

theorem valid {d} (l : 2≤d) (u : d<h) : marked (repeatBlock h d) := by
  refine ⟨by simp [repeatBlock],⟨1,by omega⟩,?_⟩
  simp [repeatBlock,Nat.mod_eq_of_lt (by omega : 1<d)]

omit [NeZero h] in
theorem repeat_symmetry {d} (u : d<h) (div : d ∣ h) :
    move (repeatBlock h d) ⟨d,u⟩=repeatBlock h d := by
  funext x
  simp only [move,repeatBlock,Fin.val_add,Nat.mod_mod_of_dvd _ div,Nat.add_mod_left]

theorem necessary (l : 2≤h) (g : ∀ w : Word h, marked w → free w) : Nat.Prime h := by
  apply Nat.prime_def_lt'.mpr
  refine ⟨l,?_⟩
  intro d low high div
  have e := g _ (valid low high) _ (repeat_symmetry high div)
  have q := congrArg Fin.val e
  simp only [Fin.val_zero] at q
  omega

theorem criterion (n h : ℕ) [NeZero h] :
    serves n h ↔ n+1 < h ∧ Nat.Prime h := by
  rw [serves,covers_iff,selector_iff]
  exact ⟨fun ⟨l,g⟩ => ⟨l,necessary (by omega) g⟩,fun ⟨l,p⟩ => ⟨l,works p⟩⟩

theorem canonical {n} (s : serves n h) : correct (pick (h:=h)) :=
  ⟨fun _ p => (picked p).1,
    fun _ p _ l => consistent p (works ((criterion _ _).mp s).2 _ p) l⟩

end Arithmetic
