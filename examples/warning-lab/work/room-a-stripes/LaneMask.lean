import LaneTest
import BundleSound

namespace Stripes.Lanes

variable {v q B M i j n x : ℕ}

def slot (B z i : ℕ) := z / B^i % B

theorem first_slot (B x : ℕ) : slot B x 0=x%B := by simp [slot]

theorem next_slot (B x i : ℕ) : slot B x (i+1)=slot B (x/B) i := by
  rw [slot,slot,pow_succ',Nat.div_div_eq_div_mul]

theorem make_mask (wide : 0<q) (v n : ℕ) :
    bits q v (n+1)=2^v-1+2^q*bits q v n := by
  let b := 2^q
  have live : 1<b := Nat.one_lt_two_pow wide.ne'
  have dvd : b-1 ∣ b^n-1 := by simpa using Nat.sub_dvd_pow_sub_pow b 1 n
  have step : (b^(n+1)-1)/(b-1)=1+b*((b^n-1)/(b-1)) := by
    apply Nat.div_eq_of_eq_mul_left (by omega)
    rw [add_mul,one_mul,mul_assoc,Nat.div_mul_cancel dvd,pow_succ',Nat.mul_sub,mul_one]
    have := Nat.mul_le_mul_left b (show 1≤b^n from Nat.pow_pos (by omega))
    omega
  rw [bits,bits,pow_mul,pow_mul,step]
  unfold b
  ring

theorem mask_slot (wide : 0<q) (room : v≤q) (inside : i<n) :
    slot (2^q) (bits q v n) i=2^v-1 := by
  have step : 2^v-1<2^q := by
    have := Nat.pow_le_pow_right (by decide : 0<2) room
    have := Nat.two_pow_pos v
    omega
  induction i generalizing n with
  | zero =>
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
    rw [first_slot,make_mask wide,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt step]
  | succ i ih =>
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
    rw [next_slot,make_mask wide,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
      Nat.div_eq_of_lt step,zero_add]
    exact ih (by omega)

/-- Reading a slot after masking is reduction of that slot modulo
    2^v. The mask has no effect on the other retained positions. -/
theorem read_mask (wide : 0<q) (room : v≤q) (inside : i<n) (x : ℕ) :
    slot (2^q) (x &&& bits q v n) i=slot (2^q) x i%2^v := by
  have dist (x y : ℕ) :
      slot (2^q) (x &&& y) i=slot (2^q) x i &&& slot (2^q) y i := by
    unfold slot
    rw [← pow_mul,Nat.and_div_two_pow,Nat.and_mod_two_pow]
  rw [dist,mask_slot wide room inside,Nat.and_two_pow_sub_one_eq_mod]

theorem read_mod (wide : 0<q) (room : v≤q) (inside : i<n) (x : ℕ) :
    (↑(slot (2^q) (x &&& bits q v n) i):ℤ) ≡ ↑(slot (2^q) x i) [ZMOD (↑(2^v:ℕ):ℤ)] := by
  rw [read_mask wide room inside,Int.natCast_modEq_iff,Nat.ModEq,Nat.mod_mod]

end Stripes.Lanes
