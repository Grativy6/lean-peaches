import FirstTerms
namespace Window.Turn

theorem positive_second {k : ℕ} (lo : 2≤k) (small : k<23) : 0<coeff k 2 := by
  have a := turn k
  have p : 0<(k:ℤ)*(k-1:ℤ)*(23-k:ℤ) :=
    mul_pos (mul_pos (by omega) (by omega)) (by omega)
  omega

theorem negative_second {k : ℕ} (big : 23<k) : coeff k 2<0 := by
  have a := turn k
  have p : (k:ℤ)*(k-1:ℤ)*(23-k:ℤ)<0 :=
    mul_neg_of_pos_of_neg (mul_pos (by omega) (by omega)) (by omega)
  omega

theorem unique {k : ℕ} (lo : 2≤k) : coeff k 2=0 ↔ k=23 := by
  constructor
  · intro eq
    rcases lt_trichotomy k 23 with l|e|g
    · exact ((positive_second lo l).ne' eq).elim
    · exact e
    · exact ((negative_second g).ne eq).elim
  · rintro rfl
    have h := turn 23
    norm_num at h
    omega

theorem twenty_three : coeff 23 1=0 ∧ coeff 23 2=0 ∧ coeff 23 3=85008 := by
  exact ⟨absent 23,(unique (by decide : 2≤23)).mpr rfl,by rw [next];decide⟩

def start (k : ℕ) := if k=23 then 3 else 2

theorem first_nonzero {k : ℕ} (lo : 2≤k) :
    start k≤k ∧ coeff k (start k)≠0 ∧
      (∀ j, 0<j → j<start k → coeff k j=0) ∧
      (0<coeff k (start k) ↔ k≤23) := by
  by_cases e : k=23
  · subst k
    have t : start 23=3 := rfl
    rw [t,twenty_three.2.2]
    refine ⟨by decide,by decide,?_,by decide⟩
    intro j l u
    rcases (by omega : j=1 ∨ j=2) with rfl|rfl
    · exact absent _
    · exact twenty_three.2.1
  rw [start,ite_eq_right e]
  refine ⟨lo,mt (unique lo).mp e,fun j l u => by rw [show j=1 by omega,absent],?_⟩
  exact ⟨fun p => le_of_not_gt fun g => (negative_second g).not_ge p.le,
    fun l => positive_second lo (by omega)⟩

end Window.Turn
