import BlockCosts
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.NormNum

/-! One forced odd source and one forced even rival per Green stop.
The answer is parity of the actual position at the second visit. -/
namespace PrimeWorkshop.Blocks

open CleanPeaches.FirstDifferent
variable {n : ℕ}

theorem even_green (i : Index n) : green i % 2 = 0 ∧ green i % 1463 = 10 := by
  unfold green spacing
  rw [Nat.mul_assoc]
  omega

theorem signal (q : Candidate n) :
    (quiet q % 2 = 0 ↔ q.2 = true) ∧
    quiet q % 1463 = (if q.2 then 40 else 13) := by
  obtain ⟨x,y⟩ := even_green q.1
  unfold quiet localFee light heavy
  split <;> simp_all <;> omega

def switches (j : Index n) := 4*j.val + 1
def extra (j k : Index n) := 2*heavy k + (4*j.val)*light k
def cap (j : Index n) := (switches j + 1)*3 + extra j j

theorem within (j : Index n) : extra j j < bound n := by
  have h : heavy j ≤ peak n := max_fee (j,true)
  have u := Nat.mul_le_mul (Nat.mul_le_mul_left 4 j.is_le)
    (show light j ≤ 2926*n by unfold light; omega)
  unfold extra bound
  omega

/-- The surplus of using rival k instead of j at the test for j is
5852 times the square of their index difference. -/
theorem unique (j k : Index n) : extra j k ≤ extra j j ↔ k = j := by
  refine ⟨fun le => ?_,fun e => by rw [e]⟩
  have flat (i : Index n) : j.val * (light i + 2926*i.val) = j.val * (2926*n) := by
    have h : light i + 2926*i.val = 2926*n := by unfold light; omega
    rw [h]
  by_contra ne
  have diff : k.val ≠ j.val := fun e => ne (Fin.ext e)
  have sq : 2*j.val*k.val < j.val*j.val+k.val*k.val := by
    rcases lt_or_gt_of_ne diff with h | h <;> nlinarith
  unfold extra heavy at le
  nlinarith only [le,flat k,flat j,sq]

theorem sole_even (j k : Index n) :
    (board n).fare (switches j) (k,true) ≤ cap j ↔ k = j := by
  have eq := (clipped n (4*j.val)).2 (k,true)
  change min (bound n) ((board n).tail (switches j) (.inr (k,true))) =
    min (bound n) (heavy k + 4*j.val*light k) at eq
  rw [← unique j k]
  have lt := within j
  rw [Many.Board.fare, approach,show localFee (k,true) = heavy k by rfl]
  unfold cap extra at *
  change (switches j + 1) * 3 + heavy k + (board n).tail (switches j) (.inr (k,true)) ≤
    (switches j + 1) * 3 + _ ↔ _
  omega

theorem cheapest (q : Candidate n) :
    (board n).fare 0 q ≤ 3 ↔ q = (Fin.last n,false) := by
  obtain ⟨j,b⟩ := q
  rw [Many.Board.fare,approach,Many.Board.tail]
  change 3 + localFee (j,b) + 0 ≤ 3 ↔ _
  cases b
  · change 3 + light j + 0 ≤ 3 ↔ _
    simp only [Prod.mk.injEq, and_true, Fin.ext_iff, Fin.val_last, light]
    omega
  · change 3 + heavy j + 0 ≤ 3 ↔ _
    constructor
    · intro low
      unfold heavy at low
      omega
    · intro eq
      exact Bool.noConfusion (show true = false from congrArg Prod.snd eq)

def needed : Option (Index n) → Candidate n
  | none => (Fin.last n,false)
  | some i => (i,true)

theorem every_row (xs : List (Candidate n))
    (ok : ∀ k, Equivalent ((board n).fare k) Prod.snd (board n).quiet xs)
    (j : Option (Index n)) : needed j ∈ xs := by
  cases j with
  | none =>
    obtain ⟨q,hq,le,_⟩ := (ok 0 3 none).mp
      ⟨(Fin.last n,false),has_quiet _,(cheapest _).mpr rfl,by simp⟩
    rw [(cheapest q).mp le] at hq
    exact hq
  | some i =>
    obtain ⟨⟨k,b⟩,hq,le,ans⟩ := (ok (switches i) (cap i) (some false)).mp
      ⟨(i,true),has_quiet _,(sole_even i i).mpr rfl,by simp⟩
    cases b with
    | false => exact False.elim (ans rfl)
    | true =>
      rw [(sole_even i k).mp le] at hq
      exact hq

theorem sharp (xs : List (Candidate n))
    (ok : ∀ k, Equivalent ((board n).fare k) Prod.snd (board n).quiet xs) :
    n+2 ≤ xs.toFinset.card := by
  let f := fun j : Option (Index n) =>
    (⟨needed j,List.mem_toFinset.mpr (every_row xs ok j)⟩ : ↥xs.toFinset)
  have inj : Function.Injective f := by
    intro a b eq
    have h : needed a = needed b := congrArg Subtype.val eq
    cases a <;> cases b <;> simp_all only [needed,Prod.mk.injEq,reduceCtorEq,
      and_false, and_true]
  have h := Fintype.card_le_of_injective f inj
  rw [Fintype.card_coe] at h
  simpa [Index] using h

theorem reached (n : ℕ) :
    ∃ xs ⊆ (board n).quiet, xs.length ≤ n+2 ∧
      ∀ k, Equivalent ((board n).fare k) Prod.snd (board n).quiet xs := by
  exact ⟨(board n).keep Prod.snd,(board n).subset Prod.snd,
    by simpa only [count] using (board n).size Prod.snd,
    (board n).preserves Prod.snd⟩

#print axioms signal
#print axioms sole_even
#print axioms sharp
#print axioms reached
end PrimeWorkshop.Blocks
