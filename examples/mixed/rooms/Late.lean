import Middle

/-! The two lost stretches can fool the reader arbitrarily late, even
with the original prime report. The congruence construction follows
Seven.late, with a different target phase and a different prime test. -/
namespace LostDigits
open Seven BinarySlices BinarySlices.Ticket

theorem phase (v u N : ℕ) (odd : Odd u) :
    ∃ k > N, 2 ≤ k ∧ v ≤ k ∧ view k 0 = view k 2 ∧ 2*2^k ≡ 2^v [MOD 2^v*u] := by
  let r := (N+4)*u.totient
  have hr : N+4 ≤ r := Nat.le_mul_of_pos_right _ (Nat.totient_pos.mpr odd.pos)
  let a := v+r
  let D := 2^a+1
  have a0 : 0 < a := by unfold a; omega
  have od : Odd D := by
    have dv : 2 ∣ 2^a := dvd_pow_self _ a0.ne'
    rw [Nat.odd_iff]
    unfold D
    omega
  let k := a + r*D.totient - 1
  have step : k+1 = a+r*D.totient := by unfold k; omega
  have larger : a < k+1 := by
    rw [step]
    exact Nat.lt_add_of_pos_right (Nat.mul_pos (by omega) (Nat.totient_pos.mpr od.pos))
  have hi : v+N+4 ≤ k := by unfold a at larger; omega
  have prime : ¬ Nat.Prime (2^(k+1)+1) := by
    have hit : 2^(k+1) ≡ 2^a [MOD D] := by
      rw [step,pow_add]
      simpa only [mul_one] using (Seven.unit od r).mul_left (2^a)
    have dvd : D ∣ 2^(k+1)+1 := Nat.modEq_zero_iff_dvd.mp
      ((hit.add_right 1).trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl D)))
    have lo : 1 < D := Nat.lt_add_of_pos_left (Nat.two_pow_pos _)
    have gt := Nat.pow_lt_pow_right (by decide : 1 < 2) larger
    exact composite (p:=D) (by unfold D; omega) lo dvd
  refine ⟨k,by omega,by omega,by omega,(zero_two (by omega)).mpr prime,?_⟩
  have hit : 2^r ≡ 1 [MOD u] := Seven.unit odd (N+4)
  have factor : 2^(k+1) = 2^v * (2^r * (2^r)^D.totient) := by
    rw [step,show a = v+r from rfl,pow_add,pow_add,pow_mul 2 r D.totient,mul_assoc]
  rw [mul_comm 2,← pow_succ,factor]
  simpa only [one_pow,one_mul,mul_one] using
    (hit.mul (hit.pow D.totient)).mul_left' (2^v)

theorem late_collision {v u d : ℕ} (pv : 1 ≤ v) (odd : Odd u) (room : 2*2^v ≤ d+2)
    (N : ℕ) :
    ∃ k > N, 2 ≤ k ∧ d < 2*2^k ∧ view k 0 = view k 2 ∧
      ∃ r s, stretch d (row (2^k) 0) r ∧ stretch d (row (2^k) 2) s ∧ r ≠ s ∧
        (row (2^k) 0 \ r).card = 2*2^v-2 ∧ (row (2^k) 2 \ s).card = 2*2^v-2 ∧
        hist (2^v*u) r = hist (2^v*u) s := by
  obtain ⟨k,hi,hk,vk,prime,hit⟩ := phase v u (N+d) odd
  have m := Nat.lt_two_pow_self (n:=k)
  exact ⟨k,by omega,hk,by omega,prime,centered (lower pv)
    (Nat.pow_le_pow_right (by decide : 0 < 2) vk) room hit⟩
end LostDigits
