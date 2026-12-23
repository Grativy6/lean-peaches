import ContinuationState

noncomputable section
namespace Stripes.Continue
open Center Density Frequency Moments Seeds Polynomial

variable {a n p d k N s : ℕ}

def nextPoly (k a d N : ℕ) :=
  onDisk 1 1 (onDisk a d (segment k (min k N)))

def checkAt (k a d N p i q : ℕ) :=
  High (read k a d N (1+2*i)) ((baseOrder d p+2+q:ℕ):ℤ)

theorem Transfer.child (t : Transfer k a n p d) (cover : tri (d+1) ≤ N)
    (small : N < 2^d) :
    a ≤ min k N ∧ ∃ s,
      Layer (rest a d (min k N)) s 0 ∧
      Layer (nextPoly k a d N) (s+baseOrder d p+2) 2 := by
  obtain ⟨low,s,unit,parent⟩ := t.parent cover small
  have lo : a+2^d < 2^(d+1) := by rw [pow_succ];have := t.seed.1;omega
  have h := empty_index lo (by omega : N<a+2^d) cover k
  rw [t.triple] at h
  refine ⟨low,s,unit,retained parent ?_⟩
  rw [nesting,mul_one]
  omega

theorem test_iff (low : a ≤ min k N) (small : N < 2^d)
    (unit : Layer (rest a d (min k N)) s 0) (p i q : ℕ) :
    (2:ℤ)^(s+baseOrder d p+2+q) ∣ (nextPoly k a d N).eval (i:ℤ) ↔
      checkAt k a d N p i q := by
  have odd : Odd (1+2*i) := ⟨i,by omega⟩
  rw [nextPoly,eval_disk,pow_one,show s+baseOrder d p+2+q=s+(baseOrder d p+2+q) by omega]
  exact evaluation low small unit odd _

theorem Transfer.minimum (t : Transfer k a n p d) (cover : tri (d+1) ≤ N)
    (small : N < 2^d) (i : ℕ) : checkAt k a d N p i 0 := by
  obtain ⟨low,s,unit,child⟩ := t.child cover small
  apply (test_iff low small unit p i 0).mp
  have dv := Polynomial.eval_dvd (x:=(i:ℤ)) child.divides
  rwa [eval_C] at dv

theorem Transfer.children (t : Transfer k a n p d) (cover : tri (d+2) ≤ N)
    (small : N < 2^d) (i : ℕ) (bit : i ≤ 1) :
    degree2 (onDisk i 1 (nextPoly k a d N))+1 =
      symbol k (a+2^d+2^(d+1)*i) (d+2) := by
  have lo : a+2^d < 2^(d+1) := by rw [pow_succ];have := t.seed.1;omega
  have add := Nat.mul_le_mul_left (2^(d+1)) bit
  rw [mul_one] at add
  rw [nextPoly,nesting _ a d 1,mul_one,nesting]
  exact empty_index (by rw [pow_succ 2 (d+1)];omega) (by omega) cover k

theorem Transfer.fork (t : Transfer k a n p d) (cover : tri (d+2) ≤ N)
    (small : N < 2^d) :
    Branch (checkAt k a d N p 0 1) (checkAt k a d N p 1 1)
      (checkAt k a d N p 0 2) (checkAt k a d N p 1 2)
      (symbol k (a+2^d) (d+2)-1) (symbol k (a+2^d+2^(d+1)) (d+2)-1) := by
  obtain ⟨low,s,unit,child⟩ := t.child ((tri_mono (Nat.le_succ _)).trans cover) small
  have rule := branch child
  have l := t.children cover small 0 (by decide)
  have r := t.children cover small 1 (by decide)
  rw [mul_zero,add_zero] at l
  rw [mul_one] at r
  rw [← l,← r,Nat.add_sub_cancel,Nat.add_sub_cancel]
  rwa [test_iff low small unit,test_iff low small unit,test_iff low small unit,test_iff low small unit] at rule

end Stripes.Continue
