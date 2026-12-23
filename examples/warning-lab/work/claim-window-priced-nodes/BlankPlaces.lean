import Responsive
noncomputable section
namespace Window.Addresses
open Window.OddSurvey Finset Polynomial Window.K Window.Warning Window.Block Window.High

variable {k r m n x y a w : ℕ} {s : Finset ℕ}

def blanks (m r : ℕ) := ((range m).filter (fun i => r.testBit i=false)).card
def oddHeight (m r : ℕ) := ∑ x∈range (2^m), ways x r%2
def freeSet (s : Finset ℕ) (w : ℕ) := s.filter (fun i => request s w i=0)
def liveSet (k : ℕ) := (range (2^k.log2)).filter (responsive k)

theorem blank_low (m r : ℕ) : blanks m (2^m+r)=blanks m r := by
  unfold blanks
  congr 1
  apply filter_congr
  intro i hi
  have l := mem_range.mp hi
  have v := congrArg (fun a : ℕ => a.testBit i)
    (show (2^m+r)%2^m=r%2^m from Nat.add_mod_left _ _)
  simp only [Nat.testBit_mod_two_pow,l,decide_true,Bool.true_and] at v
  rw [v]

theorem blank_top (m r : ℕ) :
    blanks (m+1) r = blanks m r + if r.testBit m=false then 1 else 0 := by
  rw [blanks,blanks,Finset.card_filter,Finset.card_filter,sum_range_succ]

theorem half_height (m r x : ℕ) (hi : r<2*2^m) (small : x<2^m) :
    ways x r%2 + ways (2^m+x) r%2 =
    if r<2^m then 2*(ways x r%2) else ways x (r-2^m)%2 := by
  have h := Lift.pulse x r m 0 hi
  rw [Nat.add_zero,Nat.pow_zero,one_mul,Nat.add_comm x] at h
  change ways (2^m+x) r%2 = (ways x r+Lift.response (2^m) x r)%2 at h
  rw [h,Lift.response]
  by_cases z : r<2^m
  · rw [ite_eq_right (Nat.not_le.mpr z),ite_eq_left z];omega
  have h := Nat.le_of_not_lt z
  rw [ite_eq_left h,ite_eq_right z]
  rcases Nat.eq_or_lt_of_le (Nat.zero_le x) with e|e
  · subst x;rw [saturated _ _ (Nat.zero_le _),saturated _ _ (Nat.zero_le _)]
  rw [saturated _ _ (by omega : x≤r)]
  have even : 2∣2^x := Nat.pow_dvd_pow _ e
  omega

theorem count_blank (m r : ℕ) (bound : r<2^m) : oddHeight m r=2^blanks m r := by
  induction m generalizing r with
  | zero =>
    simp [oddHeight,blanks,saturated 0 r (Nat.zero_le _)]
  | succ m ih =>
    rw [oddHeight,Nat.pow_succ',two_mul,sum_range_add,←sum_add_distrib,blank_top]
    have h : (∑ x∈range (2^m), (ways x r%2+ways (2^m+x) r%2))=
        ∑ x∈range (2^m), (if r<2^m then 2*(ways x r%2) else ways x (r-2^m)%2) :=
      sum_congr rfl fun x hx => half_height m r x (by rwa [Nat.pow_succ'] at bound) (mem_range.mp hx)
    rw [h]
    by_cases z : r<2^m
    · simp only [z,ite_true,Nat.testBit_lt_two_pow z,←mul_sum]
      rw [←oddHeight,ih r z,pow_succ']
    · have l := Nat.le_of_not_lt z
      have e : r-2^m < 2^m := by rw [Nat.pow_succ'] at bound;omega
      have one : r.testBit m=true := by
        have q := Nat.testBit_two_pow_add_eq (r-2^m) m
        simpa [Nat.add_sub_of_le l,Nat.testBit_lt_two_pow e] using q
      have same : blanks m r=blanks m (r-2^m) := by
        simpa only [Nat.add_sub_of_le l] using blank_low m (r-2^m)
      simp only [z,ite_false,one,Bool.true_eq_false,Nat.add_zero]
      rw [←oddHeight,ih _ e,same]

theorem live_count (k : ℕ) (big : 0<k) : (liveSet k).card=2^blanks k.log2 k := by
  let m := k.log2
  have lo : 2^m≤k := Nat.log2_self_le big.ne'
  have hi : k<2*2^m := by
    rw [←Nat.pow_succ'];exact (Nat.log2_lt big.ne').mp (Nat.lt_succ_self _)
  let r := k-2^m
  have small : r<2^m := by unfold r;omega
  have same : blanks m k=blanks m r := by
    simpa only [r,Nat.add_sub_of_le lo] using blank_low m r
  rw [liveSet,Finset.card_filter,same,←count_blank m r small,oddHeight]
  apply sum_congr rfl
  intro i _
  have e : responsive k i ↔ ways i r%2=1 := by
    unfold responsive Lift.response
    rw [ite_eq_left lo]
  split
  · next h => exact (e.mp h).symm
  · next h => have v := e.not.mp h; omega

theorem free_count (H : Meter k a w s) :
    (freeSet s w).card=2^blanks k.log2 k := by
  rw [←live_count k H.positive]
  apply card_bij (fun i _ => i%2^k.log2)
  · intro i h
    obtain ⟨hi,z⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _)),free_active H hi z⟩
  · intro i hi j hj eq
    obtain ⟨p,z⟩ := mem_filter.mp hi
    obtain ⟨q,v⟩ := mem_filter.mp hj
    exact no_shared p q (free_radius H p z).le (free_radius H q v).le (Nat.ModEq.refl _) eq
  · intro x hx
    obtain ⟨l,act⟩ := mem_filter.mp hx
    obtain ⟨i,hi,z,a⟩ := active_free H act
    exact ⟨i,mem_filter.mpr ⟨hi,z⟩,Eq.trans a (Nat.mod_eq_of_lt (mem_range.mp l))⟩

end Window.Addresses
