import PrimeBlind
import CleanPeaches.Translation.Receipts

/-! Use the library's reachable decoder on the three possible sets of
readings. Here n+2 is the number of visits and the grid spacing is 1. -/
namespace BinarySlices.Ticket
open Finset CleanPeaches.CorpusReceipt

abbrev Model := Fin 3

noncomputable def sheet (n : ℕ) (i : Model) :=
  if i = 0 then spectrum edge (range (n+2))
  else if i = 1 then spectrum (twice n) (range (n+2))
  else spectrum (bumped (n+1) 2) (range (n+2))

noncomputable def view (n : ℕ) (i : Model) := primeView (sheet n i)
def closed (n : ℕ) := ¬Nat.Prime (3*2^n+1) ∧ ¬Nat.Prime (2^(n+1)+1)

def possible (n b : ℕ) :=
  ∃ receipt : Model → Fin (2^b), Decodes (view n) id receipt

theorem complete {V : Type} {S : Finset V} {w : V → ℝ} {n : ℕ}
    (size : S.card = n+2) (int : integerWeights w) (sep : apart w S 1)
    (total : mass w S = (2:ℝ)^(n+2)+1) :
    ∃ i, spectrum w S = sheet n i := by
  rcases one_of_three size int sep total with a|b|c
  · exact ⟨0,a.trans (outside n).symm⟩
  · exact ⟨1,b.trans (quarter n).symm⟩
  exact ⟨2,c.trans (center n).symm⟩

theorem distinguish (n : ℕ) (pos : 1 ≤ n) : Function.Injective (sheet n) := by
  obtain ⟨a,b,c⟩ := three_distinct n pos
  have ab : sheet n 0 ≠ sheet n 1 := by
    change spectrum edge (range (n+2)) ≠ spectrum (twice n) (range (n+2))
    rwa [outside,quarter]
  have ac : sheet n 0 ≠ sheet n 2 := by
    change spectrum edge (range (n+2)) ≠ spectrum (bumped (n+1) 2) (range (n+2))
    rwa [outside,center]
  have bc : sheet n 1 ≠ sheet n 2 := by
    change spectrum (twice n) (range (n+2)) ≠ spectrum (bumped (n+1) 2) (range (n+2))
    rwa [quarter,center]
  intro i j e
  fin_cases i <;> fin_cases j
  · rfl
  · exact (ab e).elim
  · exact (ac e).elim
  · exact (ab e.symm).elim
  · rfl
  · exact (bc e).elim
  · exact (ac e.symm).elim
  · exact (bc e.symm).elim
  · rfl

theorem zero_one {n : ℕ} (lo : 2 ≤ n) :
    view n 0 = view n 1 ↔ ¬Nat.Prime (3*2^n+1) := by
  change primeView (spectrum edge (range (n+2))) =
    primeView (spectrum (twice n) (range (n+2))) ↔ _
  rw [outer_primes (by omega),eq_comm]
  exact left_full n lo

theorem zero_two {n : ℕ} (lo : 2 ≤ n) :
    view n 0 = view n 2 ↔ ¬Nat.Prime (2^(n+1)+1) :=
  prime_switch (n+1) (by omega)

theorem ambiguous {n : ℕ} (lo : 2 ≤ n) : view n 0 = view n 1 ∨ view n 0 = view n 2 :=
  (same_as_one n lo).symm

theorem collapsed {n : ℕ} (lo : 2 ≤ n) (h : closed n) (i : Model) :
    view n i = view n 0 := by
  have a := (zero_one lo).mpr h.1
  have b := (zero_two lo).mpr h.2
  fin_cases i <;> first | rfl | exact a.symm | exact b.symm

theorem zero_fails {n : ℕ} (lo : 2 ≤ n) : ¬possible n 0 := by
  rintro ⟨r,ok⟩
  have yes := (decodes_iff ..).mp ok
  have equal (i j : Model) : r i = r j := by
    apply Fin.ext
    have x := (r i).isLt
    have y := (r j).isLt
    simp at x y
    omega
  rcases ambiguous lo with a|a
  · exact (by decide : (0:Model) ≠ 1) (yes 0 1 a (equal _ _))
  exact (by decide : (0:Model) ≠ 2) (yes 0 2 a (equal _ _))

def exceptional (i : Model) : Fin 2 := if i = 0 then 1 else 0

theorem one_bit {n : ℕ} (lo : 2 ≤ n) (h : ¬closed n) :
    Decodes (view n) id exceptional := by
  have different : view n 1 ≠ view n 2 := by
    intro eq
    apply h
    rcases ambiguous lo with a|b
    · exact ⟨(zero_one lo).mp a,(zero_two lo).mp (a.trans eq)⟩
    exact ⟨(zero_one lo).mp (b.trans eq.symm),(zero_two lo).mp b⟩
  rw [decodes_iff]
  intro i j eq same
  have partition : ∀ i j : Model, exceptional i = exceptional j →
      i = j ∨ (i=1 ∧ j=2) ∨ (i=2 ∧ j=1) := by decide +kernel
  rcases partition i j same with a|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact a
  · exact (different eq).elim
  exact (different eq.symm).elim

theorem bits {n b : ℕ} (lo : 2 ≤ n) :
    possible n b ↔ 1 ≤ b ∧ (closed n → 2 ≤ b) := by
  constructor
  · intro avail
    have some : 1 ≤ b := by
      by_contra! small
      exact zero_fails lo ((by omega : b = 0) ▸ avail)
    refine ⟨some,fun shut => ?_⟩
    obtain ⟨r,ok⟩ := avail
    have inj : Function.Injective r := fun i j e =>
      (decodes_iff ..).mp ok i j ((collapsed lo shut i).trans (collapsed lo shut j).symm) e
    have cnt : 3 ≤ 2^b := by simpa [Model] using Fintype.card_le_of_injective r inj
    by_contra! small
    rw [show b = 1 by omega] at cnt
    omega
  rintro ⟨one,two⟩
  by_cases le : 2 ≤ b
  · have room : 3 ≤ 2^b := le_trans (by decide : 3 ≤ (2:ℕ)^2)
      (Nat.pow_le_pow_right (by decide) le)
    refine ⟨fun i => Fin.castLE room i,(decodes_iff ..).mpr ?_⟩
    exact fun _ _ _ eq => Fin.ext (congrArg (fun x : Fin (2^b) => x.val) eq)
  have no : ¬closed n := mt two le
  rw [show b = 1 by omega]
  exact ⟨exceptional,one_bit lo no⟩

#print axioms bits
end BinarySlices.Ticket
