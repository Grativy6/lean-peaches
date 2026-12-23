import RowCounts
namespace Window.FixedPair
open Window.PrimeBand Window.Address

variable {p b d j : ℕ}

theorem top_check (hp : 1 < p) (b : ℕ) :
    0 < count p b (cut p b) ↔ Late (direct b) 16 b := by
  rw [positive (by omega : 0<p),at_depth hp,one_candidate]

theorem start_one (p b : ℕ) : count p b 0=1 := by
  simp [count,options,aloud]

theorem clears (hp : 1 < p) (miss : bill b≠0) :
    count p b (cut p b)=0 := by
  by_contra! ne
  exact miss ((test _).mpr ((top_check hp b).mp (Nat.pos_of_ne_zero ne)))

theorem exactly_until (miss : bill b≠0) :
    ∃ e, forExponent b < e ∧ e≤cut 17 b ∧
      ∀ d, 0<d → count 17 b d =
       if d≤forExponent b then 2 else if d < e then 1 else 0 := by
  have someZero : ∃ d, count 17 b d=0 := ⟨_,clears (by decide) miss⟩
  let e := Nat.find someZero
  have zero : count 17 b e=0 := Nat.find_spec someZero
  have pos : 0<e := by
    by_contra! low
    rw [show e=0 by omega,start_one] at zero
    contradiction
  have gone : forExponent b < e := by
    by_contra! low
    have := (exact_two pos).mpr low
    omega
  refine ⟨e,gone,Nat.find_min' someZero (clears (by decide) miss),?_⟩
  intro d atLeast
  split
  · exact (exact_two atLeast).mpr (by assumption)
  · split
    · next h =>
      have live := Nat.pos_of_ne_zero (Nat.find_min someZero h)
      exact half_open _ _ live (by omega)
    · exact goes_down (by decide) (by omega : e≤d) zero

theorem actual_sequence (hit : Late (direct b) 16 b) (d : ℕ) (hd : 0<d) :
    count 17 b d=if d≤forExponent b then 2 else 1 := by
  split
  · exact (exact_two hd).mpr (by assumption)
  · have ok := (positive (by decide : 0<17)).mpr (show ∃ n, Seen (17^d) b n from
      ⟨_,seen_hit hit _⟩)
    exact half_open b d ok (by omega)

theorem separated {b : ℕ} (hit : Late (direct b) 16 b) :
    ∃ d, 0<d ∧ ∀ j, d≤j → count 17 b j=1 := by
  refine ⟨forExponent b+1,Nat.succ_pos _,fun j large => ?_⟩
  rw [actual_sequence hit j (by omega),ite_eq_right (by omega)]

end Window.FixedPair
