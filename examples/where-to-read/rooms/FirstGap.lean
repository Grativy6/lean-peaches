import TwentyTwo

/-! A witness tie and a matching label schedule at every earlier gap.
Only the prime pairs capable of sharing a reading are bounded here.
The decoder claims apply to every natural test number and target. -/
namespace PrimeWorkshop.Loop
open PrimeWorkshop.Handle
open Finset
set_option maxRecDepth 22000
set_option maxHeartbeats 22000000

/-- A maximum tie and the lists for colors 1,2,3. Unlisted names
have color zero. The default row beyond the claim is never used. -/
abbrev Row := List ℕ × List ℕ × List ℕ × List ℕ
def sample : ℕ → Row
  | 0 => ([2], [], [], [])
  | 1 => ([3], [], [], [])
  | 2 => ([5], [], [], [])
  | 3 => ([5,7], [7], [], [])
  | 4 => ([7,11], [7], [], [])
  | 5 => ([7,11], [7], [], [])
  | 6 => ([11,17], [11], [], [])
  | 7 => ([11,17], [11,13], [], [])
  | 8 => ([11,17], [11,13], [], [])
  | 9 => ([11,13,17], [13], [17,19], [])
  | 10 => ([13,17], [17,19,23], [], [])
  | 11 => ([13,17,23], [17,19], [23], [])
  | 12 => ([17,23], [23,29,31], [], [])
  | 13 => ([17,23], [23,29,31], [], [])
  | 14 => ([17,23], [23,29,31], [], [])
  | 15 => ([17,19,23,31], [19], [23,29], [31])
  | 16 => ([19,23,31], [23,29], [31], [])
  | 17 => ([19,23,29], [29,31,37], [19], [])
  | 18 => ([23,29,41], [29,31,37], [41], [])
  | 19 => ([23,29,41], [29,31,37], [41], [])
  | 20 => ([23,29,41], [29,31,37], [41,43], [])
  | 21 => ([23,29,37], [29,31], [37,41,43], [])
  | _ => ([],[],[],[])

def number (r : Row) (p : ℕ) :=
  if p ∈ r.2.1 then 1 else if p ∈ r.2.2.1 then 2 else if p ∈ r.2.2.2 then 3 else 0

abbrev pass (d : ℕ) (r : Row) :=
  let S := r.1.toFinset
  0 < S.card ∧ (∀ p ∈ S, Nat.Prime p ∧ d+1 < p) ∧
    (∀ p ∈ S, ∀ q ∈ S, p < q → q ≤ p+d ∧ 2*p ≤ q+d) ∧
    (∀ p ∈ pool d, ∀ q ∈ pool d, meets d p q → number r p % S.card ≠ number r q % S.card)

theorem checked : ∀ d : Fin 22, pass d.val (sample d.val) := by decide +kernel

/-- The largest single tie is an attainable global label count. -/
def Tight (d : ℕ) :=
  ∃ S : Finset ℕ, 0 < S.card ∧ allowed d S ∧ shares d S ∧
    ∃ f : ℕ → ZMod S.card, Before d f

theorem earlier (d : ℕ) (smallGap : d < 22) : Tight d := by
  let r := sample d
  let S := r.1.toFinset
  obtain ⟨pos,ok,comp,safe⟩ := checked ⟨d,smallGap⟩
  have inst : NeZero S.card := ⟨pos.ne'⟩
  have good : allowed d S := ok
  let f := fun p => (number r p : ZMod S.card)
  have works : Label d f := by
    intro p q a b h u v w eq
    have e := small a b h ⟨u,v,w⟩
    exact safe p e.1 q e.2 ⟨u,v,w⟩ ((ZMod.natCast_eq_natCast_iff' ..).mp eq)
  exact ⟨S,pos,good,(all_together good).mpr comp,_,earlier_enough works⟩

theorem mismatch : ¬Tight 22 := by
  rintro ⟨S,pos,ok,shared,f,dec⟩
  have le := two S ok shared
  have inst : NeZero S.card := ⟨pos.ne'⟩
  have works := before_needed (before_extra dec)
  apply no_bit (fun p => decide ((f p).val = 0))
  intro p q a b h u v w eq
  apply works p q a b h u v w
  apply ZMod.val_injective
  have x := ZMod.val_lt (f p)
  have y := ZMod.val_lt (f q)
  by_cases zero : (f p).val = 0
  · have that : (f q).val = 0 := of_decide_eq_true (eq.symm.trans (decide_eq_true zero))
    omega
  · have that : (f q).val ≠ 0 := fun z =>
      zero (of_decide_eq_true (eq.trans (decide_eq_true z)))
    omega

theorem first : IsLeast {d | ¬Tight d} 22 :=
  ⟨mismatch,fun d h => le_of_not_gt fun lt => h (earlier d lt)⟩

#print axioms checked
#print axioms earlier
#print axioms first
end PrimeWorkshop.Loop
