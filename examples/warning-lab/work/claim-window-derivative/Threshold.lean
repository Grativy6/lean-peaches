import Survey
import Labels
noncomputable section
namespace Window.Derivative
open scoped Classical
open Window.Settling Window.Roots Window.Missing Finset

variable {k L U d q c : ℕ}

def need (k L : ℕ) : ℕ :=
  sInf {d : ℕ | support k L d 0 = locations k L}

theorem achievable (hk : 0<k) (L : ℕ) :
    support k L (need k L) 0=locations k L := by
  apply Nat.sInf_mem (s:={d : ℕ | support k L d 0=locations k L})
  exact ⟨cost k L,stabilize hk le_rfl 0⟩

theorem no_extras (hk : 0<k) (L d N : ℕ) :
    support k L d N=locations k L ↔ need k L≤d := by
  rw [arbitrary_start]
  constructor
  · exact fun h => Nat.sInf_le h
  · intro le
    have h := stronger le k L 0
    rw [achievable hk L] at h
    exact Subset.antisymm h (read_back _ _)

theorem need_mono (hk : 0<k) (low : L≤U) : need k L≤need k U := by
  rw [←no_extras hk L _ 0,projection low,achievable hk]
  let v := max (cost k L) (cost k U)
  rw [←stabilize hk (show cost k U ≤ v from le_max_right _ _) 0,
    ←projection low,stabilize hk (show cost k L ≤ v from le_max_left _ _)]

theorem complete_iff (hk : 0<k) (L d N : ℕ) :
    (support k L d N=locations k L ∧ (locations k L).card=(places k).card) ↔
    first k≤L ∧ need k L≤d := by
  rw [no_extras hk,distinct_iff,and_comm]

theorem all_depths {m : ℕ} (odd : m%2=1) (L d N : ℕ) :
    Faithful m L d N ↔ first (2*m)≤L ∧ need (2*m) L≤d := by
  rw [honest_iff odd,←complete_iff (by omega : 0<2*m)]
  constructor
  · rintro ⟨len,eq⟩
    exact ⟨(eq_of_subset_of_card_le (read_back d N) (eq.trans len.symm).le).symm,len⟩
  · rintro ⟨e,w⟩
    exact ⟨w,e ▸ w⟩

theorem eventually_exact (hk : 0<k) (cert : Safe k q)
    (large : q+(q+1)<L+peak k) :
    need k L=L+peak k-fee k := by
  let t := L+peak k-fee k
  have bound := peak_le cert
  have high : Deep k q t := by unfold Deep t;omega
  have low : L≤last k t := by unfold last t;omega
  apply le_antisymm ((no_extras hk L t 0).mp (until_last cert high low 0))
  by_contra! small
  have prev : Deep k q (t-1) := by unfold Deep t;omega
  have split := after_last hk cert prev (by unfold last t;omega : last k (t-1)<L) 0
  rw [(no_extras hk L _ 0).mpr (by unfold t;omega)] at split
  exact (not_lt_of_ge card_image_le) split

-- All three measurements are of ordinary integer rows. The reference
-- budget is sufficient even when the queried precision is shallow.
def budget (k q L : ℕ) := max (q+(q+1)) (q+L)-fee k

def checkWindow (k q L d : ℕ) :=
  let u := budget k q L
  let r := sample k u (q+1)
  decide (sample k u L=r ∧ sample k d L=r)

theorem reference (cert : Safe k q) (L N : ℕ) :
    support k L (budget k q L) N=locations k L := by
  have := peak_le cert
  apply until_last cert
  · unfold Deep budget;omega
  · unfold last budget;omega

theorem checkWindow_iff (hk : 0<k) (cert : Safe k q) (L d : ℕ) :
    checkWindow k q L d=true ↔ first k≤L ∧ need k L≤d := by
  let u := budget k q L
  have deep : Deep k q u := by unfold Deep u budget;omega
  have r : sample k u (q+1)=(places k).card :=
    (sample_eq _ _ _ 0).trans (end_count cert deep)
  change decide (sample k u L=sample k u (q+1) ∧ sample k d L=sample k u (q+1)) = true ↔ _
  rw [decide_eq_true_eq,r,sample_eq _ _ _ 0,sample_eq _ _ _ 0,reference cert,
    ←complete_iff hk L d 0]
  constructor
  · rintro ⟨h,e⟩
    exact ⟨(eq_of_subset_of_card_le (read_back d 0) (e.trans h.symm).le).symm,h⟩
  · rintro ⟨e,h⟩
    exact ⟨h,by rw [e,h]⟩

end Window.Derivative
