import SeedUnit
import FlowCharge

noncomputable section
namespace Stripes.Seeds
open Density Frequency Flow Phase Window.Settling Finset
open scoped Classical

variable {k A D d a : ℕ}

/-- This starting condition allows A=0. The extra condition below A
    is useful when comparing with an earlier allowance. -/
def Start (k A D : ℕ) : Prop :=
  4 ≤ D ∧ A ≤ 2^D ∧ ∀ a < 2^D, symbol k a D ≤ 2 ∧ (a < A → symbol k a D ≤ 1)

/-- One rational test per ordinary address, no search over depths. -/
def choices (k A D : ℕ) :=
  (range (k+1)).filter (fun a => A ≤ a ∧ D ≤ depth k a ∧ Candidate k a (depth k a))

def AllPay (k A D : ℕ) : Prop :=
  ∀ a ∈ choices k A D, Pays k a (depth k a)

theorem selected (old : 4 ≤ d) (after : D ≤ d) (big : A ≤ a) (hit : Seed k a d) :
    a ∈ choices k A D ∧ d=depth k a := by
  have c := locate old hit
  have eq := c.atDepth
  exact ⟨mem_filter.mpr ⟨mem_range_succ_iff.mpr c.within,big,eq ▸ after,eq ▸ c⟩,eq⟩

theorem from_start (start : Start k A D) (after : D ≤ d)
    (sofar : ∀ x ∈ choices k A D, depth k x < d → Pays k x (depth k x)) :
    ∀ a < 2^d, symbol k a d ≤ 2 ∧ (a < A → symbol k a d ≤ 1) := by
  induction d,after using Nat.le_induction with
  | base => exact start.2.2
  | succ d hd ih =>
    have old := start.1.trans hd
    have limit := start.2.1.trans (Nat.pow_le_pow_right (by decide) hd)
    have move (x) (lo : x < 2^d) :
        symbol k x (d+1) ≤ 2 ∧ (x < A → symbol k x (d+1) ≤ 1) ∧
        symbol k (x+2^d) (d+1) ≤ 2 := by
      obtain ⟨cap,low⟩ := ih (fun y hy before => sofar y hy (by omega)) x lo
      have left : symbol k x (d+1) ≤ symbol k x d := by
        have := balance k lo
        have := positive_right lo old k
        omega
      refine ⟨left.trans cap,fun h => left.trans (low h),?_⟩
      by_cases hit : Seed k x d
      · have big : A ≤ x := by
          by_contra! small
          have := low small
          rw [hit.2.1] at this
          omega
        obtain ⟨mem,eq⟩ := selected old hd big hit
        have paid := sofar x mem (by omega)
        rw [← eq] at paid
        exact ((fork old hit).1.mp paid).trans_le (by decide)
      exact (last_two le_rfl lo old cap hit).2.1
    intro a lo
    rw [pow_succ] at lo
    by_cases l : a < 2^d
    · have h := move a l
      exact ⟨h.1,h.2.1⟩
    · have h := (move (a-2^d) (by omega)).2.2
      rw [Nat.sub_add_cancel (by omega : 2^d ≤ a)] at h
      exact ⟨h,by omega⟩

theorem reached (start : Start k A D) (chosen : a ∈ choices k A D)
    (sofar : ∀ x ∈ choices k A D, depth k x < depth k a → Pays k x (depth k x)) :
    Seed k a (depth k a) := by
  obtain ⟨_,_,after,c⟩ := mem_filter.mp chosen
  have old := start.1.trans after
  exact build old c (from_start start after sofar a (c.short.trans_lt (past_tri old))).1

/-- The first candidate that fails the evaluation test produces an
    actual index three, even if the later candidates are spurious. -/
theorem first_transfer (start : Start k A D) (failed : ¬AllPay k A D) :
    ∃ a ∈ choices k A D, Seed k a (depth k a) ∧
      symbol k (a+2^depth k a) (depth k a+1)=3 ∧ loss (cleared k) a (depth k a)=0 ∧
      ∀ x ∈ choices k A D, depth k x < depth k a → Pays k x (depth k x) := by
  have existsBad : ∃ d, ∃ x ∈ choices k A D, depth k x=d ∧ ¬Pays k x d := by
    unfold AllPay at failed
    push Not at failed
    obtain ⟨a,ha,no⟩ := failed
    exact ⟨_,a,ha,rfl,no⟩
  obtain ⟨a,ha,eq,no⟩ := Nat.find_spec existsBad
  have before (x) (hx : x ∈ choices k A D) (lt : depth k x < depth k a) : Pays k x (depth k x) := by
    by_contra bad
    exact Nat.find_min existsBad (lt.trans_eq eq) ⟨x,hx,rfl,bad⟩
  have hit := reached start ha before
  have old := start.1.trans (mem_filter.mp ha).2.2.1
  rw [← eq] at no
  have result := (fork old hit).2.resolve_left (fun h => no h.1)
  exact ⟨a,ha,hit,result.2.1,result.2.2,before⟩

theorem no_transfer_iff (start : Start k A D) :
    AllPay k A D ↔ ∀ d, D ≤ d → ∀ a < 2^d, symbol k a d ≤ 2 := by
  constructor
  · exact fun pay d le a lo => (from_start start le (fun x h _ => pay x h) a lo).1
  intro bound
  by_contra fail
  obtain ⟨a,h,seed,three,_⟩ := first_transfer start fail
  have := (mem_filter.mp h).2.2.1
  have lo := seed.1
  have := bound (depth k a+1) (by omega) (a+2^depth k a) (by rw [pow_succ];omega)
  omega

end Stripes.Seeds
