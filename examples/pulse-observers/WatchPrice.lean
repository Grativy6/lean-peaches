import Watch

/- Exact loss in the increasing 1,...,n example when an observer sees
   a running balance at time r<n. Only the final total number of events
   is authorized to distinguish histories. -/
noncomputable section
namespace WatchPrice
open Online Staircase Watch OnePlateau

theorem width {r n i : ℕ} (lt : i<n) :
    allowance n (masked ramp r) i = masked ramp r i := by
  refine le_antisymm ((suffix _ lt).mp le_rfl i le_rfl lt) ?_
  apply (suffix _ lt).mpr
  intro j l h
  unfold masked
  split
  · exact Watch.nonneg (w:=ramp) (fun x _ => positive x) r _ h
  split
  · omega
  unfold ramp
  gcongr

def leftCost (n k r : ℕ) := tri (max r (n-k+1))
def rightCost (n k r : ℕ) := tri r + tri (n-k)
def penalty (n k r : ℕ) :=
  if r<k then min (leftCost n k r) (rightCost n k r) else leftCost n k r
def total (n k r : ℕ) := tri n - penalty n k r

/-- If the plateau begins among the unpayable increments, it extends
    the zero region. Otherwise it contributes the ordinary memory cost. -/
theorem formula {n k p r : ℕ} (pk : p<k) (kn : k≤n) (i : ℕ) (l : i≤n) :
    profile n k p (masked ramp r) i =
      if p < r then tri i - tri (min i (max r (p+(n-k)+1)))
      else profile n k p ramp i - tri (min i r) := by
  induction i with
  | zero => simp [profile,tri]
  | succ i ih =>
    rw [profile,ih (by omega),OnePlateau.marginal,width (show p<n by omega),width (show i<n by omega)]
    by_cases early : p < r
    · simp only [ite_eq_left early,masked,triangle]
      by_cases stop : i < max r (p+(n-k)+1)
      · rw [min_eq_left (by omega : i+1 ≤ max r (p+(n-k)+1)),
            min_eq_left (by omega : i ≤ max r (p+(n-k)+1)),triangle]
        split_ifs <;> first | omega | ring
      · rw [min_eq_right (by omega : max r (p+(n-k)+1) ≤ i+1),
            min_eq_right (by omega : max r (p+(n-k)+1) ≤ i)]
        rw [ite_eq_right (by omega : ¬(p ≤ i ∧ i ≤ p+(n-k))),ite_eq_right (by omega : ¬i<r),ramp]
        ring
    · simp only [ite_eq_right early,masked,profile,OnePlateau.marginal,
          suffix_price (show p<n by omega),suffix_price (show i<n by omega)]
      by_cases old : i<r
      · rw [min_eq_left (by omega : i+1 ≤ r),min_eq_left old.le,triangle]
        rw [ite_eq_right (by omega : ¬(p ≤ i ∧ i ≤ p+(n-k))),
            ite_eq_right (by omega : ¬(p ≤ i ∧ i ≤ p+(n-k)))]
        simp only [ite_eq_left old,ramp]
        ring
      · rw [min_eq_right (by omega : r ≤ i+1),min_eq_right (le_of_not_gt old)]
        simp only [ite_eq_right old]
        ring

theorem final_value {n k p r : ℕ} (pk : p<k) (kn : k≤n) (rn : r<n) :
    profile n k p (masked ramp r) n =
      if p < r then tri n - tri (max r (p+(n-k)+1))
      else tri n - rightCost n k r := by
  rw [formula pk kn n le_rfl,min_eq_right (by omega : max r (p+(n-k)+1) ≤ n),
    min_eq_right rn.le,(every_slot pk kn).2,rightCost]
  split <;> ring

theorem positive_masked (n r : ℕ) : ∀ i, i<n → 0 ≤ masked ramp r i :=
  Watch.nonneg (fun i _ => positive i) r

theorem ceiling {n k r : ℕ} {F : Profile} (kn : k≤n) (rn : r<n) (ok : joint n k r ramp F) :
    F n ≤ total n k r := by
  have h := (joint_iff rn (fun i _ => positive i)).mp ok
  obtain ⟨p,pk,c⟩ := dominates kn h
  apply (c n le_rfl).trans
  rw [final_value pk kn rn,total,penalty]
  by_cases prior : p<r
  · have le : leftCost n k r ≤ tri (max r (p+(n-k)+1)) :=
      Staircase.mono (by omega)
    rw [ite_eq_left prior]
    split
    · exact sub_le_sub_left ((min_le_left _ _).trans le) _
    · exact sub_le_sub_left le _
  · rw [ite_eq_right prior,ite_eq_left (by omega : r<k)]
    exact sub_le_sub_left (min_le_right _ _) _

theorem witness {n k p r : ℕ} (pk : p<k) (kn : k≤n) (rn : r<n) :
    joint n k r ramp (profile n k p (masked ramp r)) :=
  (joint_iff rn (fun i _ => positive i)).mpr (Plateaus.funded pk kn (positive_masked n r))

theorem attainable {n k r : ℕ} (kp : 0<k) (kn : k≤n) (rn : r<n) :
    ∃ F, joint n k r ramp F ∧ F n = total n k r := by
  by_cases later : r<k ∧ rightCost n k r ≤ leftCost n k r
  · refine ⟨_,witness later.1 kn rn,?_⟩
    rw [final_value later.1 kn rn,total,penalty,ite_eq_left later.1,min_eq_right later.2]
    simp
  have rp : 0 < r := by
    by_contra! bad
    apply later
    refine ⟨by omega,?_⟩
    have a : tri r = 0 := by rw [show r=0 by omega];norm_num [tri]
    rw [leftCost,rightCost,a,zero_add]
    exact Staircase.mono (by omega)
  refine ⟨_,witness kp kn rn,?_⟩
  rw [final_value kp kn rn,ite_eq_left rp,zero_add,total,penalty]
  split
  · rename_i h
    rw [min_eq_left (le_of_not_ge (fun q => later ⟨h,q⟩)),leftCost]
  · rfl

theorem boundary {n k r : ℕ} (kp : 0<k) (kn : k≤n) (rn : r<n) (x : ℝ) :
    (∃ F, joint n k r ramp F ∧ x ≤ F n) ↔ x ≤ total n k r := by
  constructor
  · rintro ⟨F,h,u⟩
    exact u.trans (ceiling kn rn h)
  · intro g
    obtain ⟨F,v,p⟩ := attainable kp kn rn
    exact ⟨F,v,g.trans p.ge⟩

theorem seventeen :
    total 17 4 0 = 62 ∧ total 17 4 3 = 56 ∧ total 17 4 4 = 48 ∧
    total 17 4 14 = 48 ∧ total 17 4 15 = 33 ∧ total 17 4 16 = 17 := by
  norm_num [total,penalty,leftCost,rightCost,tri,max_def,min_def]

end WatchPrice
