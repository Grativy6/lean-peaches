import GapParity
import FutureLoss

noncomputable section
namespace Stripes.Center
open Density Frequency Polynomial Window.Settling

variable {a A b m D q k i : ℕ} {v γ : ℤ}

/-- The local coefficient bridge is stated explicitly. The two
    sample products have the additional reduced factor T(T-1). -/
def DigitBridge (k a i : ℕ) (v γ : ℤ) : Prop :=
  v=3*i+γ+1 → Exact (moment a k 2) ((i:ℤ)+γ) →
    ∃ (u : ℕ) (Q : ℤ[X]), disk k a i = Polynomial.C ((2:ℤ)^u)*Q ∧ Q.map red ≠ 0 ∧
      (Q.map red).natDegree=size k a i ∧
      (X-Polynomial.C (red (0:ℤ)))^(samples k a (i+1)+1) ∣ Q.map red ∧
      (X-Polynomial.C (red (1:ℤ)))^(samples k (a+2^i) (i+1)+1) ∣ Q.map red

theorem harmless (lo : a < 2^i) (past : 4 ≤ i) (parent : symbol k a i=3)
    (left : symbol k a (i+1)=0) (value : v=3*i+γ+1)
    (second : Exact (moment a k 2) ((i:ℤ)+γ)) (bridge : DigitBridge k a i v γ) :
    symbol k (a+2^i) (i+1)=2 ∧ loss (cleared k) a i=2 := by
  obtain ⟨u,Q,eq,nz,deg,l,r⟩ := bridge value second
  have ne : Q ≠ 0 := by intro z;exact nz (by rw [z,Polynomial.map_zero])
  have top := symbol_eq (k:=k) lo
  rw [parent,split_samples] at top
  have good := positive_right lo past k
  have right := symbol_eq (k:=k) (by rw [pow_succ];omega : a+2^i < 2^(i+1))
  have shape : size k (a+2^i) (i+1)=degree2 (onDisk 1 1 Q) := by
    have h := congrArg (fun P => degree2 (onDisk 1 1 P)) eq
    change degree2 (onDisk 1 1 (onDisk a i (cleared k))) =
      degree2 (onDisk 1 1 (Polynomial.C _*Q)) at h
    rw [nesting,mul_one,disk_mul,
        show onDisk 1 1 (Polynomial.C ((2:ℤ)^u))=Polynomial.C ((2:ℤ)^u) by simp [onDisk],
        degree2_scalar] at h
    exact h
  have cap := factors_bound nz l (child_factor Q 1)
  have enough : samples k (a+2^i) (i+1) ≠ degree2 (onDisk 1 1 Q) := by
    intro same
    rw [same] at r
    have := factors_bound nz l (skip_one ne 1 r)
    omega
  have balance := symbol_balance k lo
  have y : symbol k (a+2^i) (i+1)=2 := by omega
  refine ⟨y,?_⟩
  change size k a i - (size k a (i+1) + size k (a+2^i) (i+1))=2
  omega

/-- A terminal gap, with any number of set bits allowed below it.
    The hypotheses are precisely the moment profile and its finite
    reduction on this disk, apart from the numerical gap assumptions. -/
theorem terminal (g : Gap (A+2^(q+1)) A (q+1) m (q+1))
    (test : Tests (A+2^(q+1)) k v i γ)
    (third : Exact (moment (A+2^(q+1)) k 3) γ)
    (late : 6*(q+1) < i) (large : 24 ≤ m) (low : 2^m ≤ A)
    (deep : A-margin A m ≤ q+1) (lo : A+2^(q+1) < 2^i)
    (parent : symbol k (A+2^(q+1)) i=3)
    (left : symbol k (A+2^(q+1)) (i+1)=0)
    (bridge : DigitBridge k (A+2^(q+1)) i v γ) :
    i=2^q+q ∧ symbol k (A+2^(q+1)+2^i) (i+1)=2 ∧
      loss (cleared k) (A+2^(q+1)) i=2 := by
  obtain ⟨b,rfl,near⟩ := gap_center g test third (by omega) le_rfl large low deep
  obtain ⟨cost,depth⟩ := one_high_bit g test near late le_rfl third
  obtain ⟨turn,price⟩ := forced_turn g test near (by omega) le_rfl third (offset_cost test.low)
  have dist := offset_cost test.low
  rw [turn] at dist
  have mixed := mixed_order g test.low near
  rw [← price] at mixed
  have second := second_exact test dist (by omega) mixed
  exact ⟨depth,harmless lo (by omega) parent left cost second bridge⟩

end Stripes.Center
