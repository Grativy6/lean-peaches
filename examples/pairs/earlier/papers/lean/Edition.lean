import Counting
namespace Columns
def edition (N k : Nat) : Press :=
  fun j i => decide (k ≤ i ∧ i+k ≤ N ∧ i%k=j)

theorem spaced {i j k : Nat} (lt : i < j) (same : i%k = j%k) :
    i+k ≤ j := by
  have a := Nat.mod_add_div i k
  have b := Nat.mod_add_div j k
  have d : i/k < j/k := by
    apply Nat.lt_of_not_ge
    intro h
    have := Nat.mul_le_mul_left k h
    omega
  have h := Nat.mul_le_mul_left k d
  rw [Nat.mul_succ] at h
  omega

theorem printed (N k q : Nat) : valid N k q (edition N k) := by
  intro j _
  constructor
  · intro i hi
    simp only [edition,decide_eq_true_eq] at hi
    exact ⟨hi.1,hi.2.1⟩
  · intro i t e x y
    simp only [edition,decide_eq_true_eq] at x y
    exact spaced e (x.2.2.trans y.2.2.symm)

theorem index {N k q d z : Nat} (lt : z < k) (l : d*k+z < slots N k) :
    combine (edition N k) q (k+d*k+z) = true ↔ z < q := by
  have e : (k+d*k+z)%k = z := by
    rw [show k+d*k+z = z+(d+1)*k by rw [Nat.succ_mul];omega,
        Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt lt]
  rw [appeared]
  simp only [edition,decide_eq_true_eq,e]
  unfold slots at l
  constructor
  · rintro ⟨i,h,_,_,g⟩;omega
  · intro u; exact ⟨z,u,by omega,by omega,rfl⟩

theorem stripe (N k q d w : Nat) (size : w ≤ k) (room : d*k+w ≤ slots N k) :
    marks (combine (edition N k) q) (k+d*k) w = min w q := by
  induction w with
  | zero => simp [marks]
  | succ w ih =>
    rw [marks,ih (by omega) (by omega)]
    have key := index (q := q) (by omega : w < k) (by omega : d*k+w < slots N k)
    clear ih
    by_cases e : w < q
    · rw [ite_eq_left (key.mpr e),Nat.min_eq_left (by omega : w ≤ q),Nat.min_eq_left e]
    · rw [ite_eq_right (mt key.mp e),Nat.min_eq_right (by omega : q ≤ w),Nat.min_eq_right (by omega : q ≤ w+1),Nat.add_zero]

theorem exact_count {N k q d r : Nat} (pos : 0 < k) (kn : k ≤ N)
    (len : slots N k = d*k+r) (w : r < k) :
    groups (edition N k) q N = bound d r k q := by
  have full (i : Nat) (l : i*k ≤ slots N k) :
      marks (combine (edition N k) q) k (i*k) = i * min k q := by
    induction i with
    | zero => simp [marks]
    | succ i ih =>
      rw [Nat.succ_mul] at l
      rw [Nat.succ_mul,cat,ih (by omega),stripe N k q i k (Nat.le_refl _) l,Nat.succ_mul]
  unfold groups bound
  rw [compress (frame (printed N k q)) pos kn,len,cat,full d (by omega),
      stripe N k q d r (by omega) (by omega)]

theorem maximum {N k q d r t : Nat} (pos : 0 < k) (kn : k ≤ N)
    (len : slots N k = d*k+r) (w : r < k) :
    reach N k q t ↔ t ≤ bound d r k q := by
  constructor
  · rintro ⟨p,h,ht⟩
    unfold groups at ht
    rw [compress (frame h) pos kn,len] at ht
    exact Nat.le_trans ht (Nat.add_le_add_left (cap h d r (by omega)) 1)
  · intro h
    exact ⟨edition N k,printed N k q,(exact_count pos kn len w).symm ▸ h⟩
end Columns
