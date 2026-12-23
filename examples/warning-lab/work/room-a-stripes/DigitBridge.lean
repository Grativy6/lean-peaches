import DigitTail

noncomputable section
namespace Stripes.Moments
open Polynomial Center Density

variable {a k d n h s : ℕ} {v γ : ℤ} {P Q : ℤ[X]}

theorem cube_shape (deg : (Q.map red).natDegree=3)
    (zero : (Q.map red).coeff 0=0) (one : (Q.map red).coeff 1=0)
    (two : (Q.map red).coeff 2≠0) :
    Q.map red=X^2+X^3 := by
  have bit : ∀ x : F, x≠0 → x=1 := by decide +kernel
  have three : (Q.map red).coeff 3≠0 := by
    rw [← deg,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (by
      intro eq
      rw [eq,natDegree_zero] at deg
      contradiction)
  ext j
  by_cases low : j ≤ 3
  · interval_cases j <;> simp [coeff_X_pow,zero,one,bit _ two,bit _ three]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega : (Q.map red).natDegree<j),
        coeff_add,coeff_X_pow,coeff_X_pow]
    split_ifs <;> first | omega | simp

theorem cube_factors (shape : Q.map red=X^2+X^3) : Carries Q 2 1 := by
  have nz : Q.map red ≠ 0 := by
    intro eq
    have h := congrArg (fun R : F[X] => R.coeff 2) (eq.symm.trans shape)
    simp [coeff_X_pow] at h
  refine ⟨nz,?_,?_⟩
  · rw [shape,map_zero,C_0,sub_zero]
    exact dvd_add (dvd_refl _) (pow_dvd_pow _ (by decide : 2 ≤ 3))
  rw [shape,map_one,C_1,pow_one,sub_eq_add_neg]
  have negative : -(1:F[X])=1 := by
    simpa only [map_neg,map_one] using congrArg (C (R:=F)) (by decide : -(1:F)=1)
  rw [negative]
  exact ⟨X^2,by ring⟩

theorem cube_at_cut {e : ℕ} (small : e < 2^d)
    (top : symbol k a d=3) (T : Tests a k v d γ)
    (view : Readout k a d e (3*d+γ)) (constant : v=3*d+γ+1)
    (second : Exact (moment a k 2) ((d:ℤ)+γ)) :
    Marks k a d (min k e) := by
  obtain ⟨h,s,eq,layer,_,_,same,low⟩ := view.exact
  rw [top] at layer
  have price := weight T.low
  rw [← T.constant] at price
  have no0 := same.next.mpr (price.high.of_le (by omega))
  have no1 := (low 1 (by decide) (by decide)).next.mpr
    (((pow_cost d 1).high.mul T.linear).of_le (by omega))
  have paid := (pow_cost d 2).mul second
  have yes2 : ¬ High (atQ (onDisk a d (segment k (min k e))) 2) ((h:ℤ)+1) := by
    intro bad
    have := paid.le ((low 2 (by decide) (by decide)).next.mp bad)
    omega
  obtain ⟨Q,main,_,deg⟩ := layer
  have shape := cube_shape deg ((reduced_coeff main _).mp no0)
    ((reduced_coeff main _).mp no1) (mt (reduced_coeff main _).mpr yes2)
  have old := view.low
  have pos := Nat.two_pow_pos d
  have left : samples (min k e) a (d+1)=1 := by
    rw [samples,ite_eq_left old,rank,Nat.div_eq_of_lt (by rw [pow_succ];omega)]
  have right : samples (min k e) (a+2^d) (d+1)=0 := by
    rw [samples,ite_eq_right (by omega)]
  refine ⟨h,Q,main,?_⟩
  rw [left,right]
  exact cube_factors shape

/-- The normalized parent has the extra left and right factors
    required by the old gap theorem. This is about the full polynomial. -/
theorem digits (old : 4 ≤ d) (lo : a < 2^d) (top : symbol k a d=3)
    (T : Tests a k v d γ) (view : Readout k a d (tri (d+1)) (3*d+γ)) :
    DigitBridge k a d v γ := by
  intro constant second
  exact marks_cleared (through_all lo
    (cube_at_cut (past_tri old) top T view constant second) (tri_mono (Nat.le_succ _)))

/-- Both previously independent inputs to the gap result are
    consequences of the same two disk labels. -/
theorem witnesses (old : 4 ≤ d) (lo : a < 2^d) (large : 16 ≤ k)
    (top : symbol k a d=3) (left : symbol k a (d+1)=0) :
    ∃ C γ, Tests a k C d γ ∧ Exact (moment a k 3) γ ∧ DigitBridge k a d C γ := by
  obtain ⟨v,γ,T,cubic,view⟩ := tests old lo large top left
  exact ⟨v,γ,T,cubic,digits old lo top T view⟩

end Stripes.Moments
