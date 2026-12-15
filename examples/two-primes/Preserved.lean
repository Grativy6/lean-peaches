import Gap

/-! When signs agree at these primes the unchanged sheets have a direct
arithmetic meaning. One can test the number of changed sheets without a
second scan of their columns. -/
namespace PrimeWorkshop.Change
open CleanPeaches.FirstDifferent Triangle TwoVisits TwoPrimes Eleven

theorem absolute {p i j : ℕ} : i ≡ j [MOD p] ↔ p ∣ change (i,j) := by
  rcases le_total i j with h|h
  · simp [change,Nat.sub_eq_zero_of_le h,Nat.modEq_iff_dvd' h]
  · rw [Nat.ModEq.comm]
    simp [change,Nat.sub_eq_zero_of_le h,Nat.modEq_iff_dvd' h]

/-- Given the same sign, a sheet survives iff its prime divides the move. -/
theorem divides_move {p i j : ℕ} [Fact p.Prime] (lo : 7 ≤ p) (cls : p%4=3)
    (hi : ¬p ∣ i) (hj : ¬p ∣ j) (same : square p i = square p j) :
    SameRaw p i j ↔ p ∣ change (i,j) := by
  rw [raw_iff hi, ←absolute]
  rw [euler lo hi, euler lo hj] at same
  exact ⟨fun m => (turn lo cls hi m).1.mp same,Or.inl⟩

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩
local instance : Fact (Nat.Prime 19) := ⟨by decide⟩

def mark (i j : ℕ) := if i = j then 0 else 1
def changed (i j : ℕ) :=
  mark (i^2%7) (j^2%7) + mark (i^2%11) (j^2%11) + mark (i^2%19) (j^2%19)

def moves (n : ℕ) := mark (n%7) 0 + mark (n%11) 0 + mark (n%19) 0

theorem by_distance {i j : ℕ} (hi : allowed i) (hj : allowed j)
    (same : answer i = answer j) : changed i j = moves (change (i,j)) := by
  obtain ⟨a,b,c⟩ := allowed_iff.mp hi
  obtain ⟨d,e,f⟩ := allowed_iff.mp hj
  have step {p : ℕ} [Fact p.Prime] (lo : 7 ≤ p) (cls : p%4=3)
      (u : ¬p ∣ i) (v : ¬p ∣ j) (s : square p i = square p j) :
      mark (i^2%p) (j^2%p) = mark (change (i,j)%p) 0 := by
    simp only [mark,code_iff u,divides_move lo cls u v s,Nat.dvd_iff_mod_eq_zero]
  obtain ⟨h,k,l⟩ := (show square 7 i = square 7 j ∧ square 11 i = square 11 j ∧
    square 19 i = square 19 j by simpa [Triangle.answer] using same)
  unfold changed moves
  rw [step (by decide) (by decide) a d h,step (by decide) (by decide) b e k,
    step (by decide) (by decide) c f l]

def legal (o : Reading) (h : ℕ) :=
  (paths o).filter (fun p => decide (moves (change p) ≤ h))

theorem legal_iff {i j h : ℕ} {o : Reading} :
    (i,j) ∈ legal o h ↔ (i,j) ∈ paths o ∧ changed i j ≤ h := by
  simp only [legal,List.mem_filter,decide_eq_true_eq]
  refine and_congr_right fun member => ?_
  obtain ⟨a,b,u,v,_⟩ := (fits o i j).mp member
  have ai : allowed i := (List.mem_filter.mp a).2
  have bj : allowed j := (List.mem_filter.mp b).2
  rw [by_distance ai bj (u.trans v.symm)]

theorem one_sheet {i j : ℕ} (a : i ∈ pool) (b : j ∈ pool)
    (s : answer i = answer j) :
    changed i j ≤ 1 ↔ i = j ∨ change (i,j) = 77 := by
  have cap : change (i,j) < 108 := by
    have u := (List.mem_range.mp (List.mem_filter.mp a).1)
    have v := (List.mem_range.mp (List.mem_filter.mp b).1)
    have x := allowed_iff.mp (List.mem_filter.mp a).2
    have y := allowed_iff.mp (List.mem_filter.mp b).2
    have xi : i ≠ 0 := fun z => x.1 (z ▸ dvd_zero _)
    have yj : j ≠ 0 := fun z => y.1 (z ▸ dvd_zero _)
    unfold change
    omega
  have test : ∀ n ∈ List.range 108, moves n ≤ 1 ↔ n = 0 ∨ n = 77 := by decide +kernel
  rw [by_distance (List.mem_filter.mp a).2 (List.mem_filter.mp b).2 s,
    test _ (List.mem_range.mpr cap)]
  unfold change
  omega

theorem thirtyNine {h : ℕ} (lim : h ≤ 2) : legal (both 39) h = [(39,39)] := by
  interval_cases h <;> decide +kernel

theorem free (o : Reading) {h : ℕ} (big : 3 ≤ h) : legal o h = paths o := by
  apply List.filter_eq_self.mpr
  intro p _
  apply decide_eq_true
  have th : ∀ a b, mark a b ≤ 1 := by intros;unfold mark;split <;> decide
  unfold moves
  exact le_trans (Nat.add_le_add (Nat.add_le_add (th _ _) (th _ _)) (th _ _)) big

theorem two_budgets (b h : ℕ) :
    (∃ o p, resolves change id (legal o h) b p) ↔ h ≤ 2 ∨ b < 18 ∨ (21 ≤ b ∧ b < 43) := by
  by_cases low : h ≤ 2
  · have ok : resolves change id (legal (both 39) h) b (39,39) := by
      simp [thirtyNine low,resolves_iff,change]
    exact iff_of_true ⟨_,_,ok⟩ (Or.inl low)
  · simp only [free _ (show 3 ≤ h by omega),low,false_or,from_first_to_last]

end PrimeWorkshop.Change
