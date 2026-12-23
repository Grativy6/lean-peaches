import SeedCount
import PairStep

noncomputable section
namespace Stripes.Seeds
open Density Frequency Flow Phase Window.Settling Window.Roots Finset
open scoped Classical

variable {b k d D s c e a x : ℕ}

theorem before_end (hit : Seed k a d) : d < horizon k := by
  by_contra! beyond
  have cap := thin_later k beyond a hit.1
  have le := (seed_small hit).1
  have eq := symbol_eq (k:=k) hit.1
  rw [hit.2.1,samples,ite_eq_left le] at eq
  change size k a d ≤ 1 at cap
  omega

theorem at_scale_start (rule : Scale b s c D e) (rem : k%2^e=b) : Start k (2^s) D :=
  ⟨rule.1,Nat.pow_le_pow_right (by decide) rule.2.1,(agrees_through rule rem).2⟩

/-- The criterion uses the depth of the second moment once at each
    ordinary address, including the target. It needs no bound on how
    far the new tree must settle. -/
theorem singleton_iff (start : Start k (2^s) D) :
    (choices k (2^s) D={a} ∧ Pays k a (depth k a)) ↔
    ∃ d, D ≤ d ∧ Seed k a d ∧ symbol k (a+2^d) (d+1)=1 ∧
      Alone k a s D (horizon k) := by
  constructor
  · rintro ⟨only,paid⟩
    have chosen : a ∈ choices k (2^s) D := by simp [only]
    have after := (mem_filter.mp chosen).2.2.1
    have yes : AllPay k (2^s) D := by
      intro x hx
      rw [only,mem_singleton] at hx
      exact hx.symm ▸ paid
    have hit := reached start chosen (fun y h _ => yes y h)
    refine ⟨_,after,hit,(fork (start.1.trans after) hit).1.mp paid,?_⟩
    intro i y le _ large other
    have mem := (selected (start.1.trans le) le large other).1
    rwa [only,mem_singleton] at mem
  · rintro ⟨d,after,hit,right,alone⟩
    have yes : AllPay k (2^s) D := by
      by_contra failed
      obtain ⟨y,mem,other,three,_⟩ := first_transfer start failed
      obtain ⟨_,big,le,_⟩ := mem_filter.mp mem
      have eq := alone _ _ le (before_end other) big other
      subst y
      have dawn := unique_seed (start.1.trans le) (start.1.trans after) other hit
      rw [dawn,right] at three
      contradiction
    have big : 2^s ≤ a := by
      by_contra! low
      have small := (from_start start after (fun y h _ => yes y h) a hit.1).2 low
      rw [hit.2.1] at small
      omega
    have chosen := (selected (start.1.trans after) after big hit).1
    refine ⟨?_,yes a chosen⟩
    ext y
    rw [mem_singleton]
    refine ⟨fun mem => ?_,fun eq => eq.symm ▸ chosen⟩
    obtain ⟨_,big,le,_⟩ := mem_filter.mp mem
    have other := reached start mem (fun z h _ => yes z h)
    exact alone _ _ le (before_end other) big other

def ArithmeticIsolation : Prop :=
  ∀ b M n : ℕ, 0 < b → 0 < M → ∃ k s c D e a : ℕ,
    n < k ∧ k ≡ b [MOD M] ∧ Scale b s c D e ∧ k%2^e=b ∧
    choices k (2^s) D={a} ∧ Pays k a (depth k a)

theorem isolation_iff : CanIsolate ↔ ArithmeticIsolation := by
  constructor
  · intro h b M n pos modulus
    obtain ⟨k,s,c,D,e,a,d,lt,cong,rule,rem,le,hit,pay,alone⟩ := h b M n pos modulus
    exact ⟨k,s,c,D,e,a,lt,cong,rule,rem,(singleton_iff (at_scale_start rule rem)).mpr
      ⟨d,le,hit,pay,alone⟩⟩
  · intro h b M n pos modulus
    obtain ⟨k,s,c,D,e,a,lt,cong,rule,rem,one,pay⟩ := h b M n pos modulus
    obtain ⟨d,after⟩ := (singleton_iff (at_scale_start rule rem)).mp ⟨one,pay⟩
    exact ⟨k,s,c,D,e,a,d,lt,cong,rule,rem,after⟩

/-- The equal-order lift in the written construction now suffices.
    No child evaluation or bound on higher Taylor coefficients is
    required after excluding the competing candidates. -/
theorem lifted_pair (rule : Scale b s c D e) (rem : k%2^e=b)
    (one : choices k (2^s) D={a})
    (exactShift : Center.Exact (Center.moment a k 1) (constantOrder k a-depth k a)) :
    k-(places k).card=b-(places b).card+2 := by
  have chosen : a ∈ choices k (2^s) D := by simp [one]
  have start := at_scale_start rule rem
  have hit := reached start chosen (by
    intro x h before
    rw [one,mem_singleton] at h
    subst x
    omega)
  have le := (mem_filter.mp chosen).2.2.1
  have paid := (forced_unit (rule.1.trans le) hit (Or.inl exactShift)).pays
  obtain ⟨i,after,seed,right,alone⟩ := (singleton_iff start).mp ⟨one,paid⟩
  exact exact_plus_two rule rem after seed right alone

end Stripes.Seeds
