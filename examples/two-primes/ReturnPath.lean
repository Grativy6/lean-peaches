import Triangle

/-! The cost of the question. The receiver knows the original reading.
The sender knows the aligned answer and hears each request. Only readers
with an unresolved reading call, once per trial. -/
namespace PrimeWorkshop.ReturnPath
open Triangle

abbrev Reading := ℕ × ℕ × ℕ

def calls : List ℕ :=
  [9,10,29,39,48,50,58,61,67,72,83,86,94,96,101,108]

def needs (a : ℕ) := allowed a && (List.range 115).any (fun b =>
  allowed b && raw a == raw b && answer a != answer b)

set_option maxHeartbeats 4000000 in
theorem roster : (List.range 115).filter needs = calls := by decide +kernel

theorem called {a : ℕ} : a ∈ calls ↔ a ≤ 114 ∧ allowed a ∧
    ∃ b, b ≤ 114 ∧ allowed b ∧ raw a = raw b ∧ answer a ≠ answer b := by
  rw [←roster]
  simp [needs,List.mem_filter,List.any_eq_true,and_assoc, Nat.lt_succ_iff]

/-- Possible requests are a function of the original reading. The sender
uses only the request and the aligned answer. The bit must separate every
possible answer at that reading for each request with positive support. -/
def Correct {Q : Type} (ask : Reading → Q → Prop) (reply : Q → Answer → Bool) : Prop :=
  ∀ a ∈ calls, ∀ b ∈ calls, raw a = raw b → answer a ≠ answer b →
    ∀ q, ask (raw a) q → reply q (answer a) ≠ reply q (answer b)

/-- Another caller can produce the same observation on the sender's side. -/
def Other {Q : Type} (ask : Reading → Q → Prop) (a : ℕ) (q : Q) : Prop :=
  ∃ b ∈ calls, b ≠ a ∧ answer b = answer a ∧ ask (raw b) q

theorem arrival : calls.filter (fun b => answer b == answer 39) = [39] := by decide

private theorem possible29 : calls.filter (fun b => answer b == answer 29) = [29,50,72] := by decide
private theorem possible48 : calls.filter (fun b => answer b == answer 48) = [48,108] := by decide

private theorem color {x y z : Bool} (xy : x ≠ y) (yz : y ≠ z) (zx : z ≠ x) : False := by
  revert xy yz zx
  cases x <;> cases y <;> cases z <;> decide

/-- One request at the shared reading of 29 and 48 must identify at least
one of those callers to a sender who knows the aligned answer. -/
theorem unavoidable {Q : Type} {ask : Reading → Q → Prop} {reply : Q → Answer → Bool}
    (ok : Correct ask reply) (q : Q) (offered : ask (raw 29) q) :
    ¬ Other ask 29 q ∨ ¬ Other ask 48 q := by
  by_contra! both
  obtain ⟨⟨a,ca,na,ha,qa⟩,⟨b,cb,nb,hb,qb⟩⟩ := both
  have ra : a ∈ calls.filter (fun t => answer t == answer 29) :=
    List.mem_filter.mpr ⟨ca,by simpa using ha⟩
  have rb : b ∈ calls.filter (fun t => answer t == answer 48) :=
    List.mem_filter.mpr ⟨cb,by simpa using hb⟩
  simp [possible29,na] at ra
  simp [possible48,nb] at rb
  subst b
  have ab := ok 29 (by decide) 48 (by decide) (by decide) (by decide) q offered
  have bc := ok 108 (by decide) 101 (by decide) (by decide) (by decide) q qb
  rcases ra with rfl|rfl
  · exact color ab bc (ok 50 (by decide) 83 (by decide) (by decide) (by decide) q qa).symm
  · exact color ab bc (ok 72 (by decide) 61 (by decide) (by decide) (by decide) q qa).symm

open scoped Classical

variable {Q : Type} {ask : Reading → Q → Prop} {reply : Q → Answer → Bool}

/-- Weight of the requests that leave a second candidate. -/
noncomputable def spare [Fintype Q] (ask : Reading → Q → Prop) (w : Q → ℝ) (a : ℕ) :=
  ∑ q, if Other ask a q then w q else 0

/-- Even with arbitrary finitely many request symbols and unequal weights,
at most half the mass for one of the two callers keeps a second candidate. -/
theorem half [Fintype Q] (ok : Correct ask reply) (w : Q → ℝ) (pos : ∀ q, 0 ≤ w q)
    (unit : ∑ q, w q = 1) (support : ∀ q, w q ≠ 0 → ask (raw 29) q) :
    spare ask w 29 + spare ask w 48 ≤ 1 ∧
      (spare ask w 29 ≤ 1/2 ∨ spare ask w 48 ≤ 1/2) := by
  have h : spare ask w 29 + spare ask w 48 ≤ 1 := by
    unfold spare
    rw [←Finset.sum_add_distrib,←unit]
    apply Finset.sum_le_sum
    intro q _
    have := pos q
    by_cases e : w q = 0
    · simp [e]
    rcases unavoidable ok q (support q e) with t|t <;>
      simp only [ite_eq_right t] <;> split <;> linarith
  exact ⟨h,by by_contra! t; linarith⟩

/-- One *fixed* alternative must explain every request in the history. -/
def Still {n : ℕ} (ask : Reading → Q → Prop) (a : ℕ) (trace : Fin n → Q) : Prop :=
  ∃ b ∈ calls, b ≠ a ∧ answer b = answer a ∧ ∀ i, ask (raw b) (trace i)

noncomputable def after [Fintype Q] (ask : Reading → Q → Prop) (w : Q → ℝ)
    (a n : ℕ) : ℝ :=
  ∑ t : Fin n → Q, if Still ask a t then ∏ i, w (t i) else 0

theorem repeats_le [Fintype Q] (ask : Reading → Q → Prop) (w : Q → ℝ) (pos : ∀ q, 0 ≤ w q)
    (a n : ℕ) : after ask w a n ≤ (spare ask w a)^n := by
  unfold after spare
  rw [Fintype.sum_pow]
  apply Finset.sum_le_sum
  intro t _
  split
  next e =>
    obtain ⟨b,cb,ne,same,possible⟩ := e
    apply le_of_eq
    apply Finset.prod_congr rfl
    intro i _
    exact (ite_eq_left (show Other ask a (t i) from ⟨b,cb,ne,same,possible i⟩)).symm
  next =>
    apply Finset.prod_nonneg
    intro i _
    split <;> simp [pos]

/-- Fix the law at the common reading and draw independently on each call.
One fixed source has this bound simultaneously for every number of calls. -/
theorem repeated [Fintype Q] (ok : Correct ask reply) (w : Q → ℝ) (pos : ∀ q, 0 ≤ w q)
    (unit : ∑ q, w q = 1) (support : ∀ q, w q ≠ 0 → ask (raw 29) q) :
    (∀ n, after ask w 29 n ≤ (1/2)^n) ∨ (∀ n, after ask w 48 n ≤ (1/2)^n) := by
  have bound (a : ℕ) (h : spare ask w a ≤ 1/2) (n : ℕ) : after ask w a n ≤ (1/2)^n := by
    apply (repeats_le _ w pos a n).trans
    apply pow_le_pow_left₀ _ h
    exact Finset.sum_nonneg fun i _ => by split <;> simp [pos]
  exact (half ok w pos unit support).2.imp (bound _) (bound _)
end PrimeWorkshop.ReturnPath
