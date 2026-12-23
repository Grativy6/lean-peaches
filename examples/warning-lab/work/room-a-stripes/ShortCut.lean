import ContentBudget
import MomentJet

noncomputable section
namespace Stripes.Moments
open Density Frequency Window.Settling Polynomial Finset

variable {k a d e n u h j : ℕ}

theorem pole_layer (a d j : ℕ) :
    Layer (onDisk a d (pole j)) (cost a d j) (degree2 (onDisk a d (pole j))) := by
  obtain ⟨v,part,le⟩ := linear_cost a d j
  have high := (C_dvd_iff_dvd_coeff _ _).mp part.divides 0
  rw [Stripes.Tree.constant,pole,eval_sub,eval_C,eval_X] at high
  have eq : v=cost a d j := le_antisymm (Nat.le_findGreatest le high) (part.order (pole_dvd a d j))
  rwa [← eq]

theorem full_base (lo : a < 2^d) (k : ℕ) :
    Layer (onDisk a d (base k)) (totalCost a d k) (samples k a d) := by
  induction k with
  | zero =>
    rw [first_sample lo,totalCost]
    simpa [pole,base] using pole_layer a d 0
  | succ i ih =>
    rw [base_next,disk_mul,totalCost,sample_add lo,mul_comm]
    exact ih.mul (pole_layer _ _ _)

theorem clears (k : ℕ) : segment k k=C ((-1:ℤ)^k)*cleared k := by
  apply interpolate k _ (cleared_degree k).2.le
  intro j le
  rw [cleared_at,Window.K.saturated _ _ le]
  push_cast
  rfl

theorem signed (k a d : ℕ) :
    Layer (onDisk a d (segment k k)) (order k a d) (size k a d) := by
  have sign : Layer (C ((-1:ℤ)^k)) 0 0 := by
    refine ⟨C ((-1:ℤ)^k),by simp,?_,?_⟩
    · rw [map_C]
      simp
    · rw [map_C,natDegree_C]
  rw [clears,disk_mul,show onDisk a d (C ((-1:ℤ)^k))=C ((-1:ℤ)^k) by simp [onDisk]]
  simpa only [zero_add,disk] using sign.mul (disk_layer k a d)

def Good (k a d e n : ℕ) : Prop :=
  ∃ v m, Layer (onDisk a d (segment k n)) v m ∧
    v+d ≤ totalCost a d n+e ∧ m+1=symbol k a d+samples n a d

theorem full (lo : a < 2^d) (k : ℕ) (enough : tri d ≤ e) :
    Good k a d e k :=
  ⟨_,_,signed k a d,(content_bound k lo).trans (Nat.add_le_add_left enough _),
    (symbol_eq lo).symm⟩

theorem disk_next (k a d n : ℕ) : onDisk a d (segment k (n+1)) =
    onDisk a d (pole (n+1))*onDisk a d (segment k n) +
      C (w k (n+1))*onDisk a d (base n) := by
  rw [segment_next,disk_add,disk_mul,disk_mul]
  simp [onDisk]

theorem error_bound {v : ℕ} (k : ℕ)
    (budget : v+d ≤ totalCost a d (n+1)+e) (lo : e ≤ n) :
    C ((2:ℤ)^(v+1)) ∣ C (w k (n+1))*onDisk a d (base n) := by
  have upper : cost a d (n+1) ≤ d := Nat.findGreatest_le _
  rw [totalCost] at budget
  apply dvd_trans _ (mul_dvd_mul (weight_dvd k (n+1)) (base_dvd a d n))
  rw [← C_mul,← pow_add]
  exact map_dvd C (pow_dvd_pow _ (by omega))

theorem peel (lo : a < 2^d) (late : e ≤ n) (next : Good k a d e (n+1)) :
    Good k a d e n := by
  obtain ⟨v,m,main,paid,count⟩ := next
  have step := main.add_high (dvd_neg.mpr (error_bound k paid late))
  rw [disk_next,add_neg_cancel_right] at step
  obtain ⟨w,old⟩ := degree2_spec (disk_nonzero (segment_nonzero k n) a d)
  obtain ⟨hv,hm⟩ := step.unique ((pole_layer a d (n+1)).mul old)
  rw [sample_add lo] at count
  rw [totalCost] at paid
  exact ⟨_,_,old,by omega,by omega⟩

theorem short (lo : a < 2^d) (enough : tri d ≤ e) (k : ℕ) :
    Good k a d e (min k e) := by
  by_cases small : k ≤ e
  · rw [min_eq_left small]
    exact full lo _ enough
  rw [min_eq_right (by omega : e ≤ k)]
  exact Nat.decreasingInduction' (motive:=Good k a d e)
    (fun _ _ late next => peel lo late next) (by omega : e ≤ k) (full lo _ enough)

/-- At this cutoff there is exactly one interpolation index on
    the disk. The remaining product has constant reduction. -/
theorem rest_layer (lo : a < 2^d) (old : a ≤ n) (small : n < 2^d) :
    ∃ s, Layer (rest a d n) s 0 ∧ totalCost a d n=d+s := by
  have main := full_base lo n
  rw [rest_eq old] at main
  have ne : rest a d n ≠ 0 := right_ne_zero_of_mul main.nonzero
  obtain ⟨s,next⟩ := degree2_spec ne
  have v : Layer (C ((2:ℤ)^d)*X) d 1 := by
    refine ⟨X,rfl,by simp,by simp⟩
  obtain ⟨cost,degree⟩ := main.unique (v.mul next)
  have one : samples n a d=1 := by
    rw [samples,ite_eq_left old,rank,Nat.div_eq_of_lt (by omega)]
  rw [show degree2 (rest a d n)=0 by omega] at next
  exact ⟨s,next,cost⟩

theorem shorten_one (lo : a < 2^d) (old : a ≤ min k e) (small : e < 2^d)
    (enough : tri d ≤ e) :
    ∃ v s, Layer (onDisk a d (segment k (min k e))) v (symbol k a d) ∧
      Layer (rest a d (min k e)) s 0 ∧ totalCost a d (min k e)=d+s ∧ v ≤ s+e := by
  obtain ⟨v,m,layer,paid,count⟩ := short lo enough k
  obtain ⟨s,den,equal⟩ := rest_layer lo old (by omega)
  rw [samples,ite_eq_left old,rank,Nat.div_eq_of_lt (by omega)] at count
  rw [show m=symbol k a d by omega] at layer
  exact ⟨v,s,layer,den,equal,by omega⟩

end Stripes.Moments
