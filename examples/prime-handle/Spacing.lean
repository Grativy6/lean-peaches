import ThirtyFive

/-! Ordered prime targets sharing both the last reading and the gap
are spaced at least geometrically after subtracting the gap. -/
namespace PrimeWorkshop.Handle

variable {x y z : Case}

theorem far (e : current x = current y) (lt : x.p < y.p) :
    x.p+x.p ≤ y.n := by
  have le := y.ok.2
  by_contra! top
  have common := divides x
  rw [e] at common
  have hit : x.p ∣ y.n.choose (ask y) := common.trans (Nat.gcd_dvd_right ..)
  have := (Frontier.window x.ok.1 (by omega) top
    (show ask y ≤ y.n by unfold ask gap;omega)).mp hit
  unfold ask gap at this
  omega

theorem double (e : current x = current y) (lt : x.p < y.p) :
    2*(x.p-gap y) ≤ y.p-gap y := by
  have := far e lt
  have hy := y.ok.2
  unfold gap
  omega

/-- Here k+1 counts the distinct targets. The order outside 0 through k
is irrelevant. No bound on the size of the row enters this statement. -/
theorem capacity (w : ℕ → Case) (k : ℕ)
    (increasing : ∀ i < k, (w i).p < (w (i+1)).p)
    (visible : ∀ i ≤ k, current (w i) = current (w 0))
    (whereAt : ∀ i ≤ k, gap (w i) = gap (w 0)) :
    2^(k+1) ≤ gap (w 0)+2 := by
  let d := gap (w 0)
  let a := (w 0).p-d
  have tower (j : ℕ) (le : j ≤ k) : 2^j * a ≤ (w j).p-d := by
    induction j with
    | zero => simp [a]
    | succ j ih =>
      have h := double ((visible _ (by omega : j ≤ k)).trans (visible _ le).symm)
        (increasing j le)
      rw [whereAt _ le] at h
      rw [pow_succ',mul_assoc]
      exact (Nat.mul_le_mul_left 2 (ih (by omega))).trans h
  have upper : (w k).p ≤ (w 0).n := fits_row (visible k le_rfl).symm
  have t := (w 0).ok.2
  have h := tower k le_rfl
  have start : 2 ≤ a := by unfold a d gap;omega
  have gapEq : (w 0).p = d+a := by unfold a d gap;omega
  have endEq : (w 0).n = d+(w 0).p := by unfold d gap;omega
  have mult := Nat.mul_le_mul_right (2^k-1) start
  rw [Nat.mul_sub_left_distrib,Nat.mul_one] at mult
  have v : (2^k-1)*a = 2^k*a-a := by rw [Nat.sub_mul,one_mul]
  rw [mul_comm a,v] at mult
  change 2^(k+1) ≤ d+2
  rw [pow_succ]
  have pos := Nat.two_pow_pos k
  omega

theorem gap_bound (eq : current x = current y) (lt : x.p < y.p)
    (same : gap x = gap y) : 3 ≤ gap x := by
  have minP := (five_seven eq lt).1
  have upper := fits_row eq
  have lower := far eq lt
  have hx := x.ok.2
  have hy := y.ok.2
  unfold gap at *
  omega

theorem small_gap (e : current x = current y) (same : gap x = gap y)
    (small : gap x < 3) : x.p = y.p := by
  by_contra ne
  rcases lt_or_gt_of_ne ne with lt|gt
  · exact small.not_ge (gap_bound e lt same)
  exact small.not_ge ((gap_bound e.symm gt same.symm).trans_eq same.symm)

theorem first_gap :
    IsLeast {d : ℕ | ∃ x y : Case, gap x = d ∧ gap y = d ∧
      current x = current y ∧ x.p ≠ y.p} 3 := by
  refine ⟨⟨five,sevenCase,rfl,rfl,by decide +kernel,by decide⟩,?_⟩
  rintro d ⟨a,b,ha,hb,e,ne⟩
  by_contra! h
  exact ne (small_gap e (ha.trans hb.symm) (by omega))

#print axioms capacity
#print axioms first_gap

end PrimeWorkshop.Handle
