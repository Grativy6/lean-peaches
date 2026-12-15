import TravelTable

/-! A fixed question on the Quiet position. Even with many Quiet
possibilities, one cheapest row plus two different-answer witnesses suffice. -/

namespace PrimeWorkshop.Green.Desk
open CleanPeaches.FirstDifferent
variable {Q A : Type*} (D : Desk Q) (answer : Q → A)

noncomputable def rivals : List Q := by
  classical
  exact D.rows.filter (fun q => decide (answer q ≠ answer D.leader))

def leftCost (q : Q) := D.start q + D.l q

/-- v is a cheapest rival at the second visit. w is a cheapest rival
when charged also for returning immediately to the cheap Green stop. -/
structure Choice where
  v : Q
  w : Q
  vin : v ∈ D.rows
  win : w ∈ D.rows
  vdiff : answer v ≠ answer D.leader
  wdiff : answer w ≠ answer D.leader
  atStart : ∀ q ∈ D.rows, answer q ≠ answer D.leader → D.start v ≤ D.start q
  onReturn : ∀ q ∈ D.rows, answer q ≠ answer D.leader → D.leftCost w ≤ D.leftCost q

theorem exists_choice (h : ∃ q ∈ D.rows, answer q ≠ answer D.leader) :
    Nonempty (Choice D answer) := by
  classical
  have pick (price : Q → ℕ) :
      ∃ v ∈ D.rows, answer v ≠ answer D.leader ∧
        ∀ q ∈ D.rows, answer q ≠ answer D.leader → price v ≤ price q := by
    have valid (x : Q) :
        x ∈ D.rivals answer ↔ x ∈ D.rows ∧ answer x ≠ answer D.leader := by
      simp [rivals]
    cases hv : (D.rivals answer).argmin price with
    | none =>
      obtain ⟨q,hq,ne⟩ := h
      have m := (valid q).mpr ⟨hq,ne⟩
      rw [List.argmin_eq_none.mp hv] at m
      contradiction
    | some v =>
      obtain ⟨mv,nv⟩ := (valid v).mp (List.argmin_mem hv)
      exact ⟨v,mv,nv,fun q hq ne =>
        List.le_of_mem_argmin ((valid q).mpr ⟨hq,ne⟩) hv⟩
  obtain ⟨v,hv,nv,a⟩ := pick D.start
  obtain ⟨w,hw,nw,b⟩ := pick D.leftCost
  exact ⟨⟨v,w,hv,hw,nv,nw,a,b⟩⟩

theorem leader_low (n : ℕ) (q : Q) : D.fare n D.leader ≤ D.fare n q := by
  rw [D.leader_price, fare]
  omega

theorem one (constant : ∀ q ∈ D.rows, answer q = answer D.leader) (n : ℕ) :
    Equivalent (D.fare n) answer D.rows [D.leader] := by
  intro b e
  constructor
  · rintro ⟨q,m,h,ne⟩
    rw [constant q m] at ne
    exact ⟨D.leader,by simp,(D.leader_low n q).trans h,ne⟩
  · rintro ⟨q,m,h⟩
    exact ⟨q,by simp [rows,List.mem_singleton.mp m],h⟩

namespace Choice
variable {D answer} (C : Choice D answer)

/-- The two ways out. v is competitive on the right whenever it is
needed there. If v is cheapest on the left, no rival can undercut it. -/
theorem competitor (n : ℕ) (q : Q) (m : q ∈ D.rows)
    (different : answer q ≠ answer D.leader) :
    min (D.fare n C.v) (D.fare n C.w) ≤ D.fare n q := by
  have a := C.atStart q m different
  cases n with
  | zero =>
    apply le_trans (min_le_left _ _)
    simp only [fare,extra]
    omega
  | succ k =>
    rw [D.quiet_price,D.quiet_price,D.quiet_price]
    have r := C.onReturn q m different
    unfold leftCost at r
    unfold start at *
    omega

theorem save (n : ℕ) : Equivalent (D.fare n) answer D.rows [D.leader,C.v,C.w] := by
  intro b e
  constructor
  · rintro ⟨q,m,p,ne⟩
    by_cases h : some (answer D.leader) = e
    · subst e
      have diff : answer q ≠ answer D.leader := fun same => ne (congrArg some same)
      rcases min_le_iff.mp ((C.competitor n q m diff).trans p) with v|w
      · exact ⟨C.v,by simp,v,fun same => C.vdiff (Option.some.inj same)⟩
      · exact ⟨C.w,by simp,w,fun same => C.wdiff (Option.some.inj same)⟩
    · exact ⟨D.leader,by simp,(D.leader_low n q).trans p,h⟩
  · rintro ⟨q,m,h⟩
    refine ⟨q,?_,h⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl
    · simp [rows]
    · exact C.vin
    · exact C.win

theorem pair_iff (n : ℕ) :
    Equivalent (D.fare n) answer D.rows [D.leader,C.v] ↔ D.fare n C.v ≤ D.fare n C.w := by
  constructor
  · intro eq
    obtain ⟨y,m,p,ne⟩ := (eq (D.fare n C.w) (some (answer D.leader))).mp
      ⟨C.w,C.win,le_rfl,fun same => C.wdiff (Option.some.inj same)⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl
    · exact False.elim (ne rfl)
    · exact p
  · intro settled b e
    constructor
    · rintro ⟨q,m,p,ne⟩
      by_cases h : some (answer D.leader) = e
      · subst e
        have diff : answer q ≠ answer D.leader := fun same => ne (congrArg some same)
        have le := C.competitor n q m diff
        rw [min_eq_left settled] at le
        exact ⟨C.v,by simp,le.trans p,fun same => C.vdiff (Option.some.inj same)⟩
      · exact ⟨D.leader,by simp,(D.leader_low n q).trans p,h⟩
    · rintro ⟨q,m,h⟩
      refine ⟨q,?_,h⟩
      simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl
      · simp [rows]
      · exact C.vin

def margin := D.leftCost C.w - 2 * D.start C.v
def direct := D.leftCost C.v - 2 * D.start C.v

theorem price_test (k : ℕ) :
    Equivalent (D.fare (k+1)) answer D.rows [D.leader,C.v] ↔
      C.direct ≤ C.margin ∨ D.bridge ≤ C.margin ∨ k * D.rate ≤ C.margin := by
  rw [C.pair_iff,D.quiet_price,D.quiet_price]
  have a := C.atStart C.w C.win C.wdiff
  have c := C.onReturn C.v C.vin C.vdiff
  unfold direct margin leftCost start at *
  omega

/-- The exact cutoff. A tie is still safe. All prices are additional
to the shared per-switch minimum, so the charge for the first two legs
through v is twice v's starting excess. -/
theorem cutoff (n : ℕ) :
    Equivalent (D.fare n) answer D.rows [D.leader,C.v] ↔
      C.direct ≤ C.margin ∨ D.bridge ≤ C.margin ∨ D.rate = 0 ∨
        n < C.margin / D.rate + 2 := by
  cases n with
  | zero =>
    have h := C.atStart C.w C.win C.wdiff
    rw [C.pair_iff]
    exact iff_of_true (by simp only [fare, extra]; omega)
      (Or.inr (Or.inr (Or.inr (Nat.zero_lt_succ _))))
  | succ k =>
    rw [C.price_test]
    by_cases r : D.rate = 0
    · simp [r]
    have pos := Nat.pos_of_ne_zero r
    have test : k * D.rate ≤ C.margin ↔ k ≤ C.margin / D.rate :=
      (Nat.le_div_iff_mul_le pos).symm
    rw [test]
    omega

#print axioms exists_choice
#print axioms save
#print axioms price_test
#print axioms cutoff
end Choice
end PrimeWorkshop.Green.Desk
