import AddressCover

noncomputable section
namespace Stripes.Address
open Density Seeds Frequency Finset

variable {a k d r u m : ℕ}

theorem run_value (m : ℕ) : vf (2^m-1)+m=2^m-1 := by
  induction m with
  | zero => decide +kernel
  | succ m ih =>
    have := Nat.two_pow_pos m
    rw [pow_succ,halve,show (2^m*2-1)/2=2^m-1 by omega]
    omega

theorem shifted_run (m u : ℕ) :
    vf ((2^m-1)*2^u)+m=(2^m-1)*2^u := by
  induction u with
  | zero => simpa using run_value m
  | succ n ih =>
    rw [pow_succ,← mul_assoc]
    have h (t : ℕ) : vf (t*2)=vf t+t := by
      rw [mul_comm]
      exact Nat.factorization_factorial_mul Nat.prime_two
    rw [h]
    omega

theorem run_bits (pos : 0 < m) (u : ℕ) : bits ((2^m-1)*2^u)+1=m+u := by
  have big := Nat.pow_le_pow_right (by decide : 0<2) (show 1 ≤ m from pos)
  have lower : 2^(m-1+u) ≤ (2^m-1)*2^u := by
    rw [pow_add]
    apply Nat.mul_le_mul_right
    have := Nat.two_pow_pos (m-1)
    have h : 2^m=2^(m-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel pos]
    omega
  have upper : (2^m-1)*2^u < 2^(m+u) := by
    rw [pow_add]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)
  have := Nat.le_log_of_pow_le (by decide) lower
  have := Nat.log_lt_of_lt_pow (by have := Nat.two_pow_pos (m-1+u);omega :
    (2^m-1)*2^u ≠ 0) upper
  unfold bits
  omega

theorem run_excluded (pos : 0 < m) (pad : 0 < u) (old : 4 ≤ d) :
    ¬Seed k ((2^m-1)*2^u) d := by
  let a := (2^m-1)*2^u
  have large : 2 ≤ a := by
    have := Nat.pow_le_pow_right (by decide : 0<2) (show 1 ≤ m from pos)
    have := Nat.pow_le_pow_right (by decide : 0<2) (show 1 ≤ u from pad)
    exact le_trans (by omega : 2 ≤ 2^u) (Nat.le_mul_of_pos_left _ (by omega))
  have low : 2^u ∣ a := dvd_mul_left _ _
  have high := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : a ≠ 0)).mp low
  have eq := vf_digits (below a)
  have size : bits a+1=m+u := run_bits pos _
  have value : vf a+m=a := shifted_run m _
  apply even_excluded large (dvd_trans (dvd_pow_self 2 pad.ne') low) _ old
  unfold zeroBits
  omega

/-- For the existing 52-bit example class the improved word width
    is common to the entire block 2^r ≤ a < 2^(r+1). -/
def width (r : ℕ) := 11258999068000+8*r

theorem block_room (late : 50 ≤ r) :
    (width r+2)*r < 2^r/2 := by
  have key : 2*((width r+2)*r)+2 ≤ 2^r := by
    induction r,late using Nat.le_induction with
    | base => decide
    | succ n big ih =>
      rw [pow_succ]
      apply le_trans _ (Nat.mul_le_mul_right _ ih)
      obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le big
      unfold width
      nlinarith
  omega

theorem block (large : 2^50 ≤ a) :
    ∃ S : Finset ℕ, S.card ≤ 2*bits a ∧
      ∀ k d, 4 ≤ d → Seed k a d → k%2^(width (bits a)+1) ∈ S := by
  have start : 50 ≤ bits a := Nat.le_log_of_pow_le (by decide) large
  have low : 2^bits a ≤ a := Nat.pow_log_le_self _ (by omega)
  have price := block_room start
  rw [Nat.add_mul] at price
  apply block_cover (by omega)
  unfold need
  omega

theorem extra_block (rem : k%2^52=1082027908414798)
    (more : (Window.Roots.places k).card+4 < k) :
    ∃ a, 2^50 ≤ a ∧ a ≤ k ∧
      ∃ S : Finset ℕ, S.card ≤ 2*bits a ∧ k%2^(width (bits a)+1) ∈ S ∧
      ∀ l d, 4 ≤ d → Seed l a d → l%2^(width (bits a)+1) ∈ S := by
  obtain ⟨i,x,after,_,big,seed⟩ := extra_seed rem more
  obtain ⟨S,small,keep⟩ := block big
  exact ⟨x,big,(seed_small seed).1,S,small,keep k i (by omega) seed,keep⟩

end Stripes.Address
