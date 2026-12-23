import DiskCapacity

noncomputable section
namespace Stripes
open Polynomial

def pole (j : ℕ) : ℤ[X] := X - C (j:ℤ)

theorem disk_mul (P Q : ℤ[X]) (a d : ℕ) :
    onDisk a d (P*Q) = onDisk a d P * onDisk a d Q := by
  simp only [onDisk,mul_comp]

theorem disk_add (P Q : ℤ[X]) (a d : ℕ) :
    onDisk a d (P+Q) = onDisk a d P + onDisk a d Q := by
  simp only [onDisk,add_comp]

theorem pole_term (a d j : ℕ) :
    onDisk a d (pole j) = C ((a:ℤ)-j)+ C ((2:ℤ)^d)*X := by
  rw [pole,onDisk,sub_comp,X_comp,C_comp,map_sub,add_sub_right_comm]

theorem linear_cost (a d j : ℕ) :
    ∃ h, Layer (onDisk a d (pole j)) h (degree2 (onDisk a d (pole j))) ∧ h ≤ d := by
  have ne : pole j ≠ 0 := (monic_X_sub_C _).ne_zero
  obtain ⟨h,g⟩ := degree2_spec (disk_nonzero ne a d)
  refine ⟨h,g,?_⟩
  have dv := (C_dvd_iff_dvd_coeff _ _).mp g.divides 1
  rw [pole_term,coeff_add,coeff_C,coeff_C_mul,coeff_X_one] at dv
  have small : (2:ℤ)^h ∣ 2^d := by simpa using dv
  have dvd := Int.natAbs_dvd_natAbs.mpr small
  rw [Int.natAbs_pow,Int.natAbs_pow] at dvd
  exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1<2)).mp dvd

/-- A directly computable lower bound on the content of each linear factor. -/
def cost (a d j : ℕ) : ℕ :=
  Nat.findGreatest (fun t => (2:ℤ)^t ∣ (a:ℤ)-j) d

def totalCost (a d : ℕ) : ℕ → ℕ
  | 0 => cost a d 0
  | n+1 => totalCost a d n + cost a d (n+1)

theorem pole_dvd (a d j : ℕ) : C ((2:ℤ)^cost a d j) ∣ onDisk a d (pole j) := by
  have low : (2:ℤ)^cost a d j ∣ (a:ℤ)-j :=
    Nat.findGreatest_spec (P:=fun t => (2:ℤ)^t ∣ (a:ℤ)-j) (Nat.zero_le d) (by simp)
  have high : (2:ℤ)^cost a d j ∣ (2:ℤ)^d := pow_dvd_pow _ (Nat.findGreatest_le _)
  rw [pole_term]
  exact dvd_add (map_dvd C low) (dvd_mul_of_dvd_left (map_dvd C high) _)

theorem base_next (n : ℕ) : base (n+1)=pole (n+1)*base n := by
  simp [pole,base]

theorem base_dvd (a d n : ℕ) : C ((2:ℤ)^totalCost a d n) ∣ onDisk a d (base n) := by
  induction n with
  | zero => simpa [base,pole,totalCost] using pole_dvd a d 0
  | succ n ih =>
    rw [base_next,disk_mul,totalCost,pow_add,C_mul,mul_comm (onDisk _ _ (pole _))]
    exact mul_dvd_mul ih (pole_dvd _ _ _)

def Ready (k a d n : ℕ) : Prop :=
  ∃ h c, Layer (onDisk a d (segment k n)) h (degree2 (onDisk a d (segment k n))) ∧
    C ((2:ℤ)^c) ∣ onDisk a d (base n) ∧ h+d ≤ c+n

theorem ready_of_layer {k a d n h m : ℕ} (x : Layer (onDisk a d (segment k n)) h m)
    (le : h+d ≤ totalCost a d n+n) : Ready k a d n :=
  ⟨h,_,x.degree.symm ▸ x,base_dvd _ _ _,le⟩

theorem segment_next (k n : ℕ) :
    segment k (n+1)=pole (n+1)*segment k n + C (w k (n+1))*base n := by
  simp [segment,pole]

theorem weight_dvd (k n : ℕ) : C ((2:ℤ)^n) ∣ C (w k n) := by
  apply _root_.map_dvd
  exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (by simp : (2:ℤ) ∣ -2) n) _

/-- From this cutoff forward, the new summand is too divisible to
    change the normalized degree. Every new pole contributes exactly its
    own degree, so further terms cannot undo any certified loss. -/
theorem continue_step {k a d n : ℕ} (ready : Ready k a d n) :
    Ready k a d (n+1) ∧
      degree2 (onDisk a d (segment k (n+1))) =
        degree2 (onDisk a d (pole (n+1))) + degree2 (onDisk a d (segment k n)) := by
  obtain ⟨h,c,part,bill,le⟩ := ready
  obtain ⟨t,lin,th⟩ := linear_cost a d (n+1)
  have high : C ((2:ℤ)^(t+h+1)) ∣ C (w k (n+1))*onDisk a d (base n) := by
    apply dvd_trans _ (mul_dvd_mul (weight_dvd k (n+1)) bill)
    rw [← C_mul,← pow_add]
    exact map_dvd C (pow_dvd_pow _ (by omega))
  have x := (lin.mul part).add_high high
  rw [← disk_mul,show C (w k (n+1)) = onDisk a d (C (w k (n+1))) by simp [onDisk],
     ← disk_mul,← disk_add,← segment_next] at x
  refine ⟨⟨t+h,t+c,x.degree.symm ▸ x,?_,by omega⟩,x.degree⟩
  rw [base_next,disk_mul,pow_add,C_mul]
  exact mul_dvd_mul lin.divides bill

def SplitAt (P : ℤ[X]) (a d u : ℕ) : Prop :=
  degree2 (onDisk a (d+1) P) + degree2 (onDisk (a+2^d) (d+1) P) + u ≤
    degree2 (onDisk a d P)

theorem persists {k a d n u : ℕ}
    (p : Ready k a d n) (l : Ready k a (d+1) n) (r : Ready k (a+2^d) (d+1) n)
    (drop : SplitAt (segment k n) a d u) (size : n ≤ k) :
    SplitAt (segment k k) a d u := by
  have go (m : ℕ) (h : n ≤ m) :
      Ready k a d m ∧ Ready k a (d+1) m ∧ Ready k (a+2^d) (d+1) m ∧
      SplitAt (segment k m) a d u := by
    induction m, h using Nat.le_induction with
    | base => exact ⟨p,l,r,drop⟩
    | succ i _ ih =>
      obtain ⟨P,L,R,H⟩ := ih
      refine ⟨(continue_step P).1,(continue_step L).1,(continue_step R).1,?_⟩
      unfold SplitAt at H ⊢
      rw [(continue_step P).2,(continue_step L).2,(continue_step R).2]
      have bound := split (pole (i+1)) a d
      omega
  exact (go k size).2.2.2

end Stripes
