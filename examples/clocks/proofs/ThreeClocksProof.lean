import ThreeClocks
import CollatzMarks.Full158.Exact
import CleanPeaches.Translation.Permits

/-! Interpret the standalone reader on the reachable starts.
An impossible remainder is different from a universal negative. -/
namespace ThreeClocksProof
open CollatzMarks CleanPeaches.Layer ThreeClocks
variable {t j m z d h : ℕ}

theorem six (row : t%2^238=index) (h : ℕ) :
    Side.By t 6 h ↔ 415 ≤ h := First158.first_at row h

theorem exact_time (ok : first11 t=some j) (h : ℕ) : Side.By t 11 h ↔ j ≤ h := by
  unfold first11 at ok
  split at ok
  · next tag => cases ok; exact Allowance.fast_time tag h
  split at ok
  · next tag => cases ok; exact Allowance.late_time tag h
  split at ok
  · next row =>
    cases ok
    rw [Full158.at_eleven row]
    split_ifs; rfl
  cases ok

theorem options (pos : 0 < m) (rem : z < m) (budget : d ≤ 12) (time : h ≤ 415)
    (yes : Bool) (floor : ℕ) :
    possible m z d h yes=true ↔
      ∃ t, floor ≤ start t ∧ Full158.scope t ∧ start t%m=z ∧ (Side.By t d h ↔ yes=true) :=
  Full158.possible_iff pos rem budget time yes floor

theorem outside (pos : 0 < m) (rem : z < m) (budget : d ≤ 12) (time : h ≤ 415) :
    status m z d h=(false,false) ↔ ¬∃ t, Full158.scope t ∧ start t%m=z := by
  rw [status,Prod.mk.injEq,←Bool.not_eq_true,←Bool.not_eq_true,
    options pos rem budget time true 0,options pos rem budget time false 0]
  simp only [Nat.zero_le,true_and,iff_true, Bool.false_eq_true,iff_false]
  grind

abbrev State := {t : ℕ // Full158.scope t}
def record (m : ℕ) (x : State) := start x.val % m
def question (d h : ℕ) (x : State) := Side.By x.val d h

theorem positive (pos : 0 < m) (budget : d ≤ 12) (time : h ≤ 415) (x : State) :
    possible m (record m x) d h false=false ↔
      Permits (record m) (fun _ => ()) (question d h) x := by
  rw [←Bool.not_eq_true,options pos (show record m x < m from Nat.mod_lt _ pos) budget time false 0]
  simp only [Nat.zero_le,true_and,Bool.false_eq_true,iff_false]
  constructor
  · intro absent y same _
    by_contra no
    exact absent ⟨y.val,y.property,same,no⟩
  rintro all ⟨t,ok,eq,no⟩
  exact no (all ⟨t,ok⟩ eq rfl)

theorem negative (pos : 0 < m) (budget : d ≤ 12) (time : h ≤ 415) (x : State) :
    possible m (record m x) d h true=false ↔
      Permits (record m) (fun _ => ()) (fun y => ¬question d h y) x := by
  rw [←Bool.not_eq_true,options pos (show record m x < m from Nat.mod_lt _ pos) budget time true 0]
  simp only [Nat.zero_le,true_and,iff_true]
  constructor
  · exact fun absent y same _ yes => absent ⟨y.val,y.property,same,yes⟩
  rintro all ⟨t,ok,eq,yes⟩
  exact all ⟨t,ok⟩ eq rfl yes

theorem open_exact (pos : 0 < m) (budget : d ≤ 12) (time : h ≤ 415) (x : State) :
    status m (record m x) d h=(true,true) ↔
      OpenAt (record m) (fun _ => ()) (question d h) x := by
  rw [status,Prod.mk.injEq,OpenAt,←positive pos budget time,←negative pos budget time]
  simp [and_comm]

#print axioms ThreeClocksProof.exact_time
#print axioms ThreeClocksProof.options
#print axioms ThreeClocksProof.outside
#print axioms ThreeClocksProof.positive
#print axioms ThreeClocksProof.negative
#print axioms ThreeClocksProof.open_exact
end ThreeClocksProof
