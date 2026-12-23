import EveryEnding
import BudgetWords

/- The first two reference polynomials are constant or linear.
   The old disk content costs at most its depth. -/
noncomputable section
namespace Stripes.Expansion
open Frequency Phase Density Polynomial Window.Settling
open Window.Roots (places)

variable {b d m a n k u h D : ℕ}

theorem short_order (le : b ≤ 1)
    (part : Layer (onDisk a d (segment b b)) u h) : u ≤ d := by
  have pay := (C_dvd_iff_dvd_coeff _ _).mp part.divides b
  rcases (show b=0 ∨ b=1 by omega) with rfl|rfl
  · simp [segment,onDisk] at pay
    have cheap := (OrderTwo.pow 0).le (by simpa using pay : (2:ℤ)^u ∣ 2^0)
    omega
  · rw [onDisk_coeff,taylor_coeff_one] at pay
    simp [segment,base,w,derivative_mul] at pay
    exact (OrderTwo.pow d).le pay

theorem append (le : b ≤ 1) (lo : a < 2^d) (live : b ≤ n) :
    ∃ v j, Layer (onDisk a d (segment b n)) v j ∧ v ≤ totalCost a d n + d ∧
      j + samples b a d = size b a d + samples n a d := by
  induction n,live using Nat.le_induction with
  | base =>
    obtain ⟨u,obj⟩ := degree2_spec (disk_nonzero (segment_nonzero b b) a d)
    exact ⟨u,_,obj,(short_order le obj).trans (Nat.le_add_left _ _),by rw [size_eq]⟩
  | succ i before ih =>
    obtain ⟨u,j,part,cost,count⟩ := ih
    obtain ⟨v,low,add⟩ := cheap_pole a d (i+1)
    have gone : w b (i+1)=0 := by simp [w,Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_le before)]
    rw [segment_next,gone,map_zero,zero_mul,add_zero,disk_mul,totalCost,sample_add lo]
    exact ⟨_,_,add.mul part,by omega,by omega⟩

theorem light_index (le : b ≤ 1) (lo : a < 2^d) (same : k%2^m=b)
    (enough : 2*d < m) : symbol k a d=symbol b a d := by
  obtain ⟨v,j,part,cost,count⟩ := append le lo (show b ≤ k from same ▸ Nat.mod_le _ _)
  have secure := easy_secure (e:=m) (d:=d) (q:=v+1-totalCost a d k) a k (by omega)
  have layer := keep_layer part (change_at same (v+1) secure) le_rfl
  have top : size k a d=j := (size_eq _ _ _).trans layer.degree
  have sb := symbol_eq (k:=b) lo
  have sk := symbol_eq (k:=k) lo
  omega

theorem light_past (le : b ≤ 1) (same : k%2^m=b) (enough : 2*D < m) :
    lost (cleared k) 0 0 D=lost (cleared b) 0 0 D := by
  apply Moments.tree_congr (by decide) (Nat.le_refl _)
  intro x j lo ht
  have lim : j < D := by
    by_contra! bad
    have late := tri_mono (Nat.succ_le_succ bad)
    rw [show D.succ=D+1 from rfl,show j.succ=j+1 from rfl,tri_next] at late
    rw [Nat.zero_add] at ht
    omega
  have p := light_index le lo same (by omega)
  have l := light_index le (by rw [pow_succ];omega : x < 2^(j+1)) same (by omega)
  have r := light_index le (by rw [pow_succ];omega : x+2^j < 2^(j+1)) same (by omega)
  have fk := symbol_balance k lo
  have fb := symbol_balance b lo
  rw [l,r,p] at fk
  unfold size disk at *
  unfold loss
  omega

theorem later_seed (le : b ≤ 1) (same : k%2^m=b) (enough : 2*D < m)
    (old : 4 ≤ D) (high : horizon b ≤ D) (gap : 2+n ≤ D)
    (losses : k-(places k).card ≠ b-(places b).card) :
    ∃ a i, 2^n ≤ a ∧ D ≤ i ∧ Seed k a i := by
  have init : ∀ x < 2^D, Calm k n x D := by
    intro x lo
    have small : size b x D ≤ 1 := thin_later b high x lo
    have eq := light_index le lo same enough
    have flow := symbol_eq (k:=b) lo
    refine ⟨by omega,fun tiny => ?_⟩
    have price : (b+1).factorial < 2^2 :=
      (Nat.factorial_le (by omega : b+1 ≤ 2)).trans_lt (by decide)
    have low := low_constant tiny price
      (by have := Nat.mul_le_mul_left n le;omega : 2+n*b ≤ D)
    omega
  by_contra! failed
  have no : NoSeed k n D (max D (horizon k)) := fun i a hi _ big => failed a i big hi
  have final := old_deficit (b:=k) (le_max_right D (horizon k))
  rw [calm_plateau init old (by omega) no (le_max_left _ _),light_past le same enough] at final
  have earlier := old_deficit high
  omega

end Stripes.Expansion
