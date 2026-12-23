import DiskTest
namespace Window.Delay
open Window.Narrow

-- Zero means the supplied prefix saw no change. Offset zero itself
-- always has the reference depth.
def firstAt (k d r b : ℕ) :=
  (List.range (b+1)).find? (fun i => zeros k (r+2^d*i) != zeros k r)

def delay (k d r : ℕ) := (firstAt k d r k).getD 0

theorem none_iff (k d r b : ℕ) : firstAt k d r b=none ↔ Still k d r b := by
  simp only [firstAt,List.find?_eq_none,List.mem_range,bne_iff_ne,not_not,Still,Nat.lt_succ_iff]

theorem some_iff (k d r b j : ℕ) :
    firstAt k d r b=some j ↔
    zeros k (r+2^d*j) ≠ zeros k r ∧ j≤b ∧
      ∀ i<j, zeros k (r+2^d*i)=zeros k r := by
  simp [firstAt,List.find?_range_eq_some]

theorem first_le {k d r b j : ℕ} (f : firstAt k d r b=some j) :
    0<j ∧ j≤room k d r := by
  obtain ⟨change,_,earlier⟩ := (some_iff _ _ _ _ _).mp f
  refine ⟨Nat.pos_of_ne_zero (by rintro rfl;simp at change),?_⟩
  exact le_of_not_gt fun lt => change (enough k d r (fun i le => earlier i (le.trans_lt lt)) j)

theorem same_first (k d r b : ℕ) (le : room k d r≤b) :
    firstAt k d r b=firstAt k d r (room k d r) := by
  cases h : firstAt k d r b with
  | none =>
    have q := (none_iff _ _ _ _).mp h
    exact ((none_iff _ _ _ _).mpr (fun i l => q i (l.trans le))).symm
  | some j =>
    have e := (some_iff _ _ _ _ _).mp h
    exact ((some_iff _ _ _ _ _).mpr ⟨e.1,(first_le h).2,e.2.2⟩).symm

theorem price_one (k d r : ℕ) : delay k d r ≤ room k d r := by
  unfold delay
  cases h : firstAt k d r k with
  | none => exact Nat.zero_le _
  | some j => exact (first_le h).2

theorem positive_iff {k d r : ℕ} (sm : r<2^d) :
    0<delay k d r ↔ Mixed k d r := by
  rw [mixed_iff sm,←none_iff,←same_first k d r k (ceiling sm),delay]
  cases h : firstAt k d r k with
  | none => simp
  | some j => simp [(first_le h).1]

theorem delay_eq {k d r j : ℕ} (p : 0<j) :
    delay k d r=j ↔
    zeros k (r+2^d*j) ≠ zeros k r ∧
      ∀ i<j, zeros k (r+2^d*i)=zeros k r := by
  constructor
  · intro eq
    unfold delay at eq
    cases h : firstAt k d r k with
    | none => simp [h] at eq;omega
    | some t =>
      rw [h] at eq
      change t=j at eq
      rw [eq] at h
      have u := (some_iff _ _ _ _ _).mp h
      exact ⟨u.1,u.2.2⟩
  · rintro ⟨diff,early⟩
    have l : j≤k := le_of_not_gt fun lt => diff (stable k r (2^d)
      (fun i e => early i (e.trans_lt lt)) _)
    rw [delay,(some_iff _ _ _ _ _).mpr ⟨diff,l,early⟩]
    rfl

theorem immediate (k d r : ℕ) :
    delay k d r=1 ↔ zeros k (r+2^d) ≠ zeros k r := by
  rw [delay_eq (by decide : 0<1),Nat.mul_one]
  exact ⟨And.left,fun h => ⟨h,fun i l => by simp [show i=0 by omega]⟩⟩

end Window.Delay
