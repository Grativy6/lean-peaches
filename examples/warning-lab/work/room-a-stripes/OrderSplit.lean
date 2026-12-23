import SampleDisk
import NoSingle

noncomputable section
namespace Stripes.Density
open Polynomial

/-- After one digit the extra content, even when larger than the
    surviving degree, costs at most that digit's multiplicity. -/
theorem order_factor {P : ℤ[X]} {i v m : ℕ} (q : Layer (onDisk i 1 P) v m) :
    (X-C (red (i:ℤ)))^v ∣ P.map red := by
  have dv : X^v ∣ (taylor (i:ℤ) P).map red := by
    apply X_pow_dvd_iff.mpr
    intro j small
    have enough := (C_dvd_iff_dvd_coeff _ _).mp q.divides j
    rw [onDisk_coeff,pow_one] at enough
    have x := dvd_trans (pow_dvd_pow (2:ℤ) small) enough
    rw [pow_succ',mul_dvd_mul_iff_right (by simp : (2:ℤ)^j ≠ 0)] at x
    rwa [coeff_map,red_zero]
  obtain ⟨R,hR⟩ := dv
  rw [taylor_apply,map_comp,Polynomial.map_add,Polynomial.map_X,Polynomial.map_C] at hR
  have s := congrArg (fun f : F[X] => f.comp (X-C (red (i:ℤ)))) hR
  simp only [comp_assoc,add_comp,X_comp,C_comp,sub_add_cancel,comp_X,mul_comp,pow_comp] at s
  exact ⟨_,s⟩

theorem child_bound {P Q : ℤ[X]} {i u h v m : ℕ} (eq : P=C ((2:ℤ)^h)*Q)
    (q : Layer (onDisk i 1 P) v m) (x : Layer (onDisk i 1 Q) u (degree2 (onDisk i 1 Q))) :
    v=h+u ∧ m=degree2 (onDisk i 1 Q) := by
  have scale : Layer (C ((2:ℤ)^h)) h 0 := ⟨1,by simp,by simp,by simp⟩
  have g := scale.mul x
  rw [zero_add] at g
  rw [eq,disk_mul,show onDisk i 1 (C ((2:ℤ)^h)) = C ((2:ℤ)^h) by simp [onDisk]] at q
  exact q.unique g

theorem step_bound {P : ℤ[X]} {v D h t a b : ℕ} (main : Layer P v D)
    (l : Layer (onDisk 0 1 P) h a) (r : Layer (onDisk 1 1 P) t b) :
    h+b ≤ v+D ∧ t+a ≤ v+D := by
  obtain ⟨Q,eq,nz,deg⟩ := main
  have ne : Q≠0 := fun bad => nz (by rw [bad,Polynomial.map_zero])
  obtain ⟨u,U⟩ := degree2_spec (disk_nonzero ne 0 1)
  obtain ⟨w,W⟩ := degree2_spec (disk_nonzero ne 1 1)
  have left := child_bound eq l U
  have right := child_bound eq r W
  have p := factors_bound nz (order_factor U) (child_factor Q 1)
  have q := factors_bound nz (child_factor Q 0) (order_factor W)
  omega

theorem allocated (k a d : ℕ) :
    order k a (d+1) + size k (a+2^d) (d+1) ≤ order k a d + size k a d ∧
    order k (a+2^d) (d+1) + size k a (d+1) ≤ order k a d + size k a d := by
  have left := disk_layer k a (d+1)
  have right := disk_layer k (a+2^d) (d+1)
  apply step_bound (disk_layer k a d)
  · simpa only [disk,nesting,mul_zero,add_zero] using left
  · simpa only [disk,nesting,mul_one] using right

theorem child_ranks (k a d : ℕ) :
    rank k a (d+1) = rank k a d / 2 ∧
    rank k (a+2^d) (d+1) = (rank k a d - 1)/2 := by
  simp only [rank,pow_succ,← Nat.div_div_eq_div_mul,Nat.sub_add_eq]
  rw [← Nat.sub_mul_div (k-a) (2^d) 1,mul_one]
  exact ⟨trivial,rfl⟩

/-- The sibling's surplus is charged against both the degree and the
    adjusted order along the other path. -/
theorem budget {a d : ℕ} (k : ℕ) (lo : a < 2^d) :
    let l := surplus k a (d+1)
    let r := surplus k (a+2^d) (d+1)
    let free := if rank k a d=0 then 0 else 1
    l+r ≤ surplus k a d+free ∧
    price k a (d+1)+r ≤ price k a d+surplus k a d+free ∧
    price k (a+2^d) (d+1)+l ≤ price k a d+surplus k a d+free := by
  obtain ⟨left,right⟩ := child_ranks k a d
  have step : size k a (d+1) + size k (a+2^d) (d+1) ≤ size k a d := split _ _ _
  have ord := allocated k a d
  have contentL := twice_factorial (by omega : 2*rank k a (d+1) ≤ rank k a d)
  have contentR := twice_factorial (by omega : 2*rank k (a+2^d) (d+1) ≤ rank k a d)
  have ml := expanded (k:=k) (by rw [pow_succ];omega : a < 2^(d+1))
  have mr := expanded (k:=k) (by rw [pow_succ];omega : a+2^d < 2^(d+1))
  have mp := expanded (k:=k) lo
  dsimp only [price]
  split <;> omega

end Stripes.Density
