import SeedList
import BeyondView

noncomputable section
namespace Stripes.Seeds
open Density Frequency Flow Phase Window.Settling Window.Roots Finset Moments
open scoped Classical

variable {k b s c e A D d a N : ℕ}

theorem cost_at (start : Start k A D) (later : D ≤ d) (lo : a < 2^d)
    (paid : ∀ x ∈ choices k A D, depth k x ≤ d → Pays k x (depth k x)) :
    loss (cleared k) a d=2*(if Event k A 2 a d then 1 else 0) := by
  have old := start.1.trans later
  obtain ⟨cap,low⟩ := from_start start later (fun x h lt => paid x h lt.le) a lo
  by_cases seed : Seed k a d
  · have big : A ≤ a := by
      by_contra! z
      have := low z
      rw [seed.2.1] at this
      omega
    obtain ⟨mem,eq⟩ := selected old later big seed
    have yes := paid _ mem eq.ge
    rw [← eq] at yes
    have event : Event k A 2 a d := ⟨lo,big,seed.2.1.ge,seed.2.2⟩
    rw [ite_eq_left event,(paid_seed seed ((fork old seed).1.mp yes)).1,mul_one]
  · have none : ¬Event k A 2 a d := fun h => seed ⟨lo,le_antisymm cap h.2.2.1,h.2.2.2⟩
    rw [ite_eq_right none,(last_two le_rfl lo old cap seed).2.2,mul_zero]

theorem sum_to (start : Start k A D) (le : D ≤ N)
    (paid : ∀ x ∈ choices k A D, depth k x < N → Pays k x (depth k x)) :
    lost (cleared k) 0 0 N=lost (cleared k) 0 0 D+2*(events k A 2 D N).card := by
  induction N,le using Nat.le_induction with
  | base => simp [events_start]
  | succ n le ih =>
    have step : lost (cleared k) 0 0 (n+1)=lost (cleared k) 0 0 n+2*(current k A 2 n).card := by
      rw [cut_level,current,card_filter,mul_sum]
      congr 1
      apply sum_congr rfl
      intro x hx
      simpa [lost] using cost_at start le (mem_range.mp hx) (fun y hy h => paid y hy (by omega))
    rw [step,ih (fun x h lt => paid x h (by omega)),events_step k A (by decide) start.1 le]
    omega

theorem at_end (start : Start k A D) (paid : AllPay k A D)
    (late : horizon k ≤ N) : events k A 2 D N=choices k A D := by
  ext a
  simp only [events,choices,mem_filter]
  constructor
  · rintro ⟨_,i,le,_,event⟩
    have cap := (no_transfer_iff start).mp paid i le a event.1
    have seed : Seed k a i := ⟨event.1,le_antisymm cap event.2.2.1,event.2.2.2⟩
    exact mem_filter.mp (selected (start.1.trans le) le event.2.1 seed).1
  · rintro ⟨ha,big,le,cand⟩
    have mem : a ∈ choices k A D := mem_filter.mpr ⟨ha,big,le,cand⟩
    have seed := reached start mem (fun x h _ => paid x h)
    have single := (fork (start.1.trans le) seed).1.mp (paid a mem)
    exact ⟨ha,depth k a,le,(paid_seed seed single).2.trans_le late,
      seed.1,big,seed.2.1.ge,seed.2.2⟩

/-- Once the initial cap and the finite payment tests pass, every
    remaining loss is accounted for by exactly one ordinary address. -/
theorem total (start : Start k A D) (paid : AllPay k A D) :
    (places k).card+lost (cleared k) 0 0 D+2*(choices k A D).card=k := by
  have result := old_deficit (le_max_left (horizon k) D)
  rw [sum_to start (le_max_right _ _) (fun x h _ => paid x h),
    at_end start paid (le_max_left _ _)] at result
  omega

/-- A settled reference input may be replaced by a smaller finite
    test: its loss so far and the index cap suffice. -/
theorem reference (start : Start b A D) (enough : tri D ≤ e)
    (same : k%2^e=b%2^e) :
    Start k A D ∧ lost (cleared k) 0 0 D=lost (cleared b) 0 0 D := by
  have agree := common_view enough same
  refine ⟨⟨start.1,start.2.1,fun x hx => ?_⟩,agree.2.2⟩
  rw [agree.1 D le_rfl x hx]
  exact start.2.2 x hx

theorem extension (start : Start b A D) (enough : tri D ≤ e)
    (same : k%2^e=b%2^e) (paid : AllPay k A D)
    (settled : (places b).card+lost (cleared b) 0 0 D=b) :
    k-(places k).card=b-(places b).card+2*(choices k A D).card := by
  obtain ⟨here,eq⟩ := reference start enough same
  have := total here paid
  omega

/-- Reuse the original scale without a separate agreement check. -/
theorem at_scale (rule : Scale b s c D e) (rem : k%2^e=b) (paid : AllPay k (2^s) D) :
    k-(places k).card=b-(places b).card+2*(choices k (2^s) D).card := by
  obtain ⟨base,init⟩ := agrees_through rule rem
  have ok : Start k (2^s) D :=
    ⟨rule.1,Nat.pow_le_pow_right (by decide) rule.2.1,init⟩
  have := total ok paid
  omega

end Stripes.Seeds
