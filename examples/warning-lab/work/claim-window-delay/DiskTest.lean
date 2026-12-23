import Preserve
import Frontier

noncomputable section
namespace Window.Delay
open Polynomial Stripes Window.Settling Window.Narrow Window.K

def disk (k d r : ℕ) := onDisk r d (cleared k)
def room (k d r : ℕ) := degree2 (disk k d r)

theorem trade (k d r : ℕ) :
    room k (d+1) r + room k (d+1) (r+2^d) ≤ room k d r := split (cleared k) r d

theorem headroom (k : ℕ) : room k 0 0 = k := by
  have h : disk k 0 0 = cleared k := by simp [disk,onDisk]
  rw [room,h]
  have z := cleared_degree k
  have e := (z.1.map red).ne_zero
  exact Layer.degree (h:=0)
    ⟨_,by simp,e,(z.1.natDegree_map red).trans z.2⟩

theorem disk_value (k d r i : ℕ) :
    (disk k d r).eval (i:ℤ) = (k.factorial:ℤ) * ways (r+2^d*i) k := by
  rw [disk,onDisk,eval_comp,eval_add,eval_mul,eval_X,eval_C,eval_C]
  simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using
    cleared_at (r+2^d*i) k

theorem disk_start (k d r : ℕ) :
    (disk k d r).eval 0 = (k.factorial:ℤ) * ways r k := by
  simpa using disk_value k d r 0

theorem translate (k d r i b : ℕ) :
    (2:ℤ)^(k.factorial.trailingZeros+b) ∣
      (disk k d r).eval (i:ℤ)-(disk k d r).eval 0 ↔
    ways r k ≡ ways (r+2^d*i) k [MOD 2^b] := by
  rw [disk_value,disk_start,←mul_sub,scale (Nat.factorial_pos k),Nat.modEq_iff_dvd,
    Nat.cast_pow,Nat.cast_ofNat]

theorem twice_start (k d r : ℕ) :
    (2:ℤ)^(k.factorial.trailingZeros+(zeros k r+1)) ∣ 2*(disk k d r).eval 0 := by
  rw [disk_start,mul_left_comm,scale (Nat.factorial_pos k),pow_succ']
  apply mul_dvd_mul_left
  exact_mod_cast (depth k r).1

theorem equal_depth (k r n : ℕ) :
    zeros k n=zeros k r ↔ ways r k ≡ ways n k [MOD 2^(zeros k r+1)] := by
  constructor
  · intro h
    have a := depth k n
    rw [h] at a
    exact (residue (depth _ _)).trans (residue a).symm
  · intro e
    have le := under_iff.mpr ((e.dvd_iff (Nat.pow_dvd_pow _ (Nat.le_succ _))).mp (depth _ _).1)
    have lt : ¬zeros k r+1≤zeros k n :=
      fun h => (depth _ _).2 ((e.dvd_iff (dvd_refl _)).mpr (under_iff.mp h))
    omega

def Still (k d r s : ℕ) :=
  ∀ i≤s, zeros k (r+2^d*i)=zeros k r

theorem enough (k d r : ℕ) (h : Still k d r (room k d r)) (n : ℕ) :
    zeros k (r+2^d*n)=zeros k r := by
  rw [equal_depth,←translate]
  exact local_test _ _ (twice_start _ _ _) (fun i hi =>
    (translate _ _ _ _ _).mpr ((equal_depth _ _ _).mp (h i hi))) n

theorem ceiling {k d r : ℕ} (sm : r<2^d) : room k d r ≤ k := by
  induction d generalizing r with
  | zero =>
    rw [show r=0 by omega,headroom]
  | succ d ih =>
    have l := ih (Nat.mod_lt r (Nat.two_pow_pos d))
    have h := trade k d (r%2^d)
    rcases two_halves _ _ sm with e|e <;> rw [e] <;> omega

theorem mixed_iff {k d r : ℕ} (sm : r<2^d) : Mixed k d r ↔ ¬Still k d r (room k d r) := by
  rw [←test_exact sm,open_iff]
  constructor
  · rintro ⟨j,_,ne⟩ h
    exact ne (enough _ _ _ h _)
  · unfold Still
    push Not
    rintro ⟨i,h,ne⟩
    cases i with
    | zero => simp at ne
    | succ i => exact ⟨i,h.trans (ceiling sm),ne⟩

end Window.Delay
