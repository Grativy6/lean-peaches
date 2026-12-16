import LastDigit

/-! A fixed finite resolution can hide the same two designs arbitrarily
late. This works for *every* power sum simultaneously at that modulus. -/
namespace Seven
open Finset BinarySlices BinarySlices.Ticket CleanPeaches.CorpusReceipt

theorem unit {u : ℕ} (odd : Odd u) (n : ℕ) :
    2^(n*u.totient) ≡ 1 [MOD u] := by
  rw [mul_comm,pow_mul]
  simpa only [one_pow] using
    (Nat.ModEq.pow_totient (Nat.coprime_two_left.mpr odd)).pow n

theorem late (N v u : ℕ) (odd : Odd u) :
    ∃ k > N, 2 ≤ k ∧ view k 0 = view k 1 ∧
      2^k ≡ 0 [MOD 2^v] ∧ 2^k ≡ 1 [MOD u] := by
  let r := (N+v+2)*u.totient
  have hi : N+v+2 ≤ r := Nat.le_mul_of_pos_right _ (Nat.totient_pos.mpr odd.pos)
  let D := 3*2^r+1
  have od : Odd D := by
    unfold D
    have dv : 2 ∣ 2^r := dvd_pow_self _ (by omega)
    rw [Nat.odd_iff]
    omega
  let k := r+r*D.totient
  have larger : r < k := Nat.lt_add_of_pos_right (Nat.mul_pos (by omega) (Nat.totient_pos.mpr od.pos))
  have prime : ¬Nat.Prime (3*2^k+1) := by
    have lt : 2^r < 2^k := Nat.pow_lt_pow_right (by decide : 1 < 2) larger
    have lo : 1 < D := by unfold D; have := Nat.two_pow_pos r; omega
    have e : 2^k ≡ 2^r [MOD D] := by
      rw [show k = r+r*D.totient from rfl,pow_add]
      simpa only [mul_one] using (unit od r).mul_left (2^r)
    have dvd : D ∣ 3*2^k+1 := Nat.modEq_zero_iff_dvd.mp
      (((e.mul_left 3).add (Nat.ModEq.refl 1)).trans
        (Nat.modEq_zero_iff_dvd.mpr (dvd_refl D)))
    exact composite (by unfold D; omega) lo dvd
  refine ⟨k,by omega,by omega,(zero_one (by omega)).mpr prime,
    Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 2 (by omega : v ≤ k)),?_⟩
  have e : 2^r ≡ 1 [MOD u] := unit odd (N+v+2)
  rw [show k = r+r*D.totient from rfl,pow_add,pow_mul 2 r D.totient]
  simpa only [one_pow,mul_one] using e.mul (e.pow D.totient)

theorem separate (N v u : ℕ) (odd : Odd u) :
    ∃ k > N, 2 ≤ k ∧ view k 0 = view k 1 ∧
      counts (2^v) (2^k) 0 = counts (2^v) (2^k) 1 ∧ counts u (2^k) 0 = counts u (2^k) 1 := by
  obtain ⟨k,g,lo,h,a,b⟩ := late N v u odd
  have hm := lower (by omega : 1 ≤ k)
  refine ⟨k,g,lo,h,?_,?_⟩
  · rw [counts_iff hm]
    right
    have e : right (2^k) 1 = 3*2^k+1 := by norm_num [right,left]; omega
    rw [e]
    have t := (a.mul_left 3).add (Nat.ModEq.refl 1)
    rw [mul_zero,zero_add] at t
    exact t.symm
  rw [counts_iff hm]
  exact Or.inl b.symm

def moment (d s m : ℕ) (i : Model) := (∑ x ∈ row m i, x^s) % d

theorem powers {m : ℕ} (hm : 2 ≤ m) {i j : Model} {d : ℕ}
    (h : counts d m i = counts d m j) (s : ℕ) : moment d s m i = moment d s m j := by
  have e := (balance hm i (fun x => x^s)).trans (balance hm j (fun x => x^s)).symm
  refine Nat.ModEq.add_right_cancel (n:=d) ?_ (congrArg (fun x => x % d) e)
  rcases (counts_iff hm i j d).mp h with a|a
  · exact (Nat.ModEq.pow s a).add ((aligned hm i j d a).pow s)
  rw [add_comm (left m j ^ s)]
  exact (Nat.ModEq.pow s a).add ((crossed hm i j d a).pow s)

theorem all_moments (N d : ℕ) (hd : 0 < d) :
    ∃ k > N, 2 ≤ k ∧ view k 0 = view k 1 ∧
      ∀ s, moment d s (2^k) 0 = moment d s (2^k) 1 := by
  obtain ⟨v,u,odd,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hd.ne'
  obtain ⟨k,g,lo,h,a,b⟩ := separate N v u odd
  have hm := lower (by omega : 1 ≤ k)
  refine ⟨k,g,lo,h,fun s => ?_⟩
  exact (Nat.modEq_and_modEq_iff_modEq_mul ((Nat.coprime_two_left.mpr odd).pow_left v)).mp
    ⟨powers hm a s,powers hm b s⟩
end Seven
