import SignedRows
import LcmBand

namespace Window.Amp
open Window.K Window.Center Finset

theorem base_step (n j L : ℕ) (factor : j+1∣L) :
    n ∣ L*n.choose (j+1) := by
  obtain ⟨v,h⟩ := factor
  rw [h,mul_comm (j+1),mul_assoc,mul_comm (j+1)]
  cases n with
  | zero => simp
  | succ n =>
    rw [←Nat.add_one_mul_choose_eq]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

theorem origin (n k L : ℕ) (common : ∀ i, 0 < i → i≤k → i∣L) :
    (n:ℤ) ∣ (L:ℤ)*((ways n k:ℤ)-1) := by
  induction k with
  | zero => simp [zero_limit]
  | succ j ih =>
    have a := ih (fun i p l => common i p (by omega))
    have b := base_step n j L (common _ (by omega) le_rfl)
    have c : (n:ℤ) ∣ (L:ℤ)*(n.choose (j+1):ℤ) := by exact_mod_cast b
    rw [bump,Nat.cast_add,add_sub_right_comm,mul_add]
    exact dvd_add a c

theorem from_left (n k L a : ℕ) (common : ∀ i, 0 < i → i≤k → i∣L) :
    (n:ℤ) ∣ (L:ℤ)*((ways (n+a) k:ℤ)-ways a k) := by
  induction a generalizing k with
  | zero => simpa [ways] using origin n k L common
  | succ a ih =>
    cases k with
    | zero => simp [zero_limit]
    | succ j =>
      have x := ih (j+1) common
      have y := ih j (fun i p h => common i p (by omega))
      rw [Nat.add_succ,ways,ways]
      push_cast
      rw [show (ways (n+a) (j+1):ℤ) + ways (n+a) j -
          (ways a (j+1) + (ways a j:ℤ)) =
          (ways (n+a) (j+1):ℤ)-ways a (j+1)+((ways (n+a) j:ℤ)-ways a j) by ring,mul_add]
      exact dvd_add x y

theorem from_right (n k L t : ℕ) (common : ∀ i, 0 < i → i≤k → i∣L) :
    ((n:ℤ)+t) ∣ (L:ℤ)*((ways n k:ℤ)-shade k t) := by
  induction t generalizing n k with
  | zero => simpa [at_zero] using origin n k L common
  | succ t ih =>
    induction k with
    | zero => simp [first,zero_limit]
    | succ j inner =>
      have a := ih (n+1) (j+1) common
      have b := inner (fun i p h => common i p (by omega))
      rw [ways,backwards j t] at a
      push_cast at a
      rw [Nat.cast_succ,show (n:ℤ)+(t+1)=n+1+(t:ℤ) by ring] at b ⊢
      convert dvd_sub a b using 1
      ring

def L (k : ℕ) := Nat.lcmUpto k

theorem covers (k i : ℕ) (p : 0 < i) (le : i≤k) : i∣L k :=
  Finset.dvd_lcm (s:=Icc 1 k) (f:=id) (b:=i) (mem_Icc.mpr ⟨p,le⟩)

theorem positive_anchor {n k r : ℕ} (le : r≤k) (inside : k≤n) :
    ((n-r:ℕ):ℤ) ∣ (L k:ℤ)*((ways n k:ℤ)-2^r) := by
  have d := from_left (n-r) k (L k) r (covers k)
  rw [Nat.sub_add_cancel (by omega),saturated _ _ le,Nat.cast_pow,Nat.cast_ofNat] at d
  exact d

theorem negative_anchor (n k t : ℕ) :
    ((n+t:ℕ):ℤ) ∣ (L k:ℤ)*((ways n k:ℤ)-shade k t) := by
  rw [Nat.cast_add]
  exact from_right n k _ t (covers k)

end Window.Amp
