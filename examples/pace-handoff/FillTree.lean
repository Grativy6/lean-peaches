import Advance

/- The change-side multiplier follows the fill schedule by induction.
   Any branch touched at a fork has a provable integer balance. -/
noncomputable section
namespace FillTree
open GapWord OneHold Buckets Advance
variable {l i k t : ℕ}

def tally (k t : ℕ) : Word → ℝ
  | [] => 1
  | e::p => tally k t p + Tilt.sign e * pay k t p

theorem start (t : ℕ) (p : Word) (v : p.length≤k) : tally k t p=1 := by
  induction p with
  | nil => rfl
  | cons b p ih =>
    rw [List.length_cons] at v
    simp [tally,ih (by omega),pay,show ¬k≤p.length by omega]

theorem unchanged (k t : ℕ) (p : Word) (g : ∀ j, j<p.length-1 → p≠path p.length j) :
    pay k t p=0 := by
  by_contra v
  obtain ⟨_,_,j,m,e⟩ := matched v
  exact g j m e

theorem pure (k t l : ℕ) : tally k t (List.replicate l true)=1 := by
  induction l with
  | zero => rfl
  | succ l ih =>
    have z : pay k t (List.replicate l true)=0 := by
      apply unchanged
      intro j _ e
      have g : false ∈ List.replicate l true := by rw [e];simp [path]
      simp at g
    rw [List.replicate_succ,tally,ih,z,mul_zero,add_zero]

theorem late (k t i) : tally k t (path (i+1) i)=1 := by
  have z := pure k t (i+1)
  rw [List.replicate_succ,tally,pure] at z
  simp [Tilt.sign] at z
  rw [last_hold,tally,pure,z,mul_zero,add_zero]

theorem follows (v : i<l) (x : l≤t) : tally k t (path l i)=(amount k l i:ℝ) := by
  induction l with
  | zero => omega
  | succ l ih =>
    by_cases pre : l<k
    · rw [start _ _ ((size v).le.trans pre),Buckets.before pre,Nat.cast_one]
    by_cases endNow : i=l
    · subst i
      rw [late,amount,ite_eq_right (by omega),Nat.cast_one]
    have y : i<l := by omega
    by_cases last : i+1=l
    · subst l
      have q : pay k t (path (i+1) i)=0 := by
        apply unchanged
        intro j u e
        rw [size y] at u e
        exact (show i≠j by omega) (inject y (by omega) e)
      rw [tail y,tally,late,q,mul_zero,add_zero,amount,ite_eq_right (by omega),Nat.cast_one]
    rw [tail y,tally,ih y (by omega),amount_at (by omega : i<l-1) (by omega) (by omega),
      Tilt.sign,ite_eq_left rfl,one_mul,delta]
    ring

theorem integer (k t : ℕ) (p : Word) : ∃ m : ℕ, tally k t p=(m:ℝ) := by
  induction p with
  | nil => exact ⟨1,Nat.cast_one.symm⟩
  | cons e p ih =>
    by_cases z : pay k t p=0
    · rw [tally,z,mul_zero,add_zero]
      exact ih
    obtain ⟨x,y,i,r,v⟩ := matched z
    generalize len : p.length=l at x y r v
    have lt : i<l := by omega
    rw [v,tally,follows lt y.le,amount_at r x y,delta]
    cases e
    · refine ⟨2*amount k l i-amount k (l+1) i,?_⟩
      rw [Nat.cast_sub (legal x i)]
      simp only [Tilt.sign,Bool.false_eq_true,ite_false,Nat.cast_mul,Nat.cast_ofNat]
      ring
    exact ⟨amount k (l+1) i,by simp [Tilt.sign]⟩

end FillTree
