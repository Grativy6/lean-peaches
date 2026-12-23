import FirstLayer
noncomputable section
namespace Window.Derivative
open scoped Classical
open Window.K Window.Roots Window.Settling Window.Missing Finset

def labelsAt (k d L : ℕ) := (support k L d 0).card
def priceAtMost (k j : ℕ) := ((places k).filter fun z => height k z≤j).card
def priceIs (k j : ℕ) := ((places k).filter fun z => height k z=j).card

variable {k q L j d : ℕ}

-- On going from L to L+1, a root that has not yet forked
-- contributes one label instead of twice its previous contribution.
theorem double_rule (L e : ℕ) :
    2*2^(L-e) = 2^(L+1-e)+(if L<e then 1 else 0 : ℕ) := by
  split
  · next h =>
    rw [Nat.sub_eq_zero_of_le h,Nat.sub_eq_zero_of_le h.le]
    rfl
  · next h =>
    rw [show L+1-e=L-e+1 by omega,pow_succ',add_zero]

theorem readings (cert : Safe k q) (deep : Deep k q d) (l : q+1≤L) :
    2*labelsAt k d L =
    labelsAt k d (L+1)+((places k).filter (fun z => L < radiusBits k d z)).card := by
  rw [labelsAt,labelsAt,count cert deep l,count cert deep (by omega : q+1≤L+1),
    Finset.card_filter,mul_sum,←sum_add_distrib]
  exact sum_congr rfl (fun _ _ => double_rule _ _)

theorem measured (cert : Safe k q) (deep : Deep k q d) (l : q+1≤L)
    (sum : L+j+1=fee k+d) :
    2*labelsAt k d L=labelsAt k d (L+1)+priceAtMost k j := by
  rw [readings cert deep l,priceAtMost]
  have e : (places k).filter (fun z => L<radiusBits k d z) =
      (places k).filter (fun z => height k z≤j) := by
    ext z
    rw [mem_filter,mem_filter,and_congr_right_iff]
    intro _
    unfold radiusBits
    omega
  rw [e]

theorem end_count (cert : Safe k q) (deep : Deep k q d) :
    labelsAt k d (q+1)=(places k).card :=
  by rw [labelsAt,until_last cert deep (wide cert deep),separated cert]

theorem not_too_expensive (cert : Safe k q) (deep : Deep k q d)
    (small : q+1+j<fee k+d) :
    priceAtMost k j=2*labelsAt k d (fee k+d-(j+1))-
      labelsAt k d (fee k+d-j) := by
  have h := measured cert deep (by omega : q+1≤fee k+d-(j+1))
    (by omega : fee k+d-(j+1)+j+1=fee k+d)
  rw [show fee k+d-(j+1)+1=fee k+d-j by omega] at h
  omega

-- A single deep test suffices for the full histogram.
def measure (k q d j : ℕ) :=
  if q+1+j<fee k+d then
    2*labelsAt k d (fee k+d-(j+1))-labelsAt k d (fee k+d-j)
  else labelsAt k d (q+1)

theorem all_prices (cert : Safe k q) (deep : Deep k q d) (j : ℕ) :
    priceAtMost k j=measure k q d j := by
  unfold measure
  split
  · exact not_too_expensive cert deep (by assumption)
  · next large =>
    have bound : q≤j := by unfold Deep at deep;omega
    have e : (places k).filter (fun z => height k z≤j)=places k :=
      filter_true_of_mem (fun _ h => (at_root cert h).1.trans bound)
    rw [priceAtMost,e,end_count cert deep]

theorem difference (k j : ℕ) :
    priceAtMost k (j+1)=priceAtMost k j+priceIs k (j+1) := by
  unfold priceAtMost priceIs
  rw [card_filter,card_filter,card_filter,←sum_add_distrib]
  apply sum_congr rfl
  intro z _
  split <;> split <;> split <;> omega

theorem histogram (cert : Safe k q) (deep : Deep k q d) (j : ℕ) :
    priceIs k j=measure k q d j-(if j=0 then 0 else measure k q d (j-1)) := by
  cases j with
  | zero =>
    rw [←all_prices cert deep]
    simp [priceIs,priceAtMost]
  | succ j =>
    rw [ite_eq_right (by omega),Nat.add_sub_cancel,←all_prices cert deep,
      ←all_prices cert deep,difference]
    omega

end Window.Derivative
