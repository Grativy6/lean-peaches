import LaneMask

namespace Stripes.Lanes

variable {n i q v B M p b x y w z : ℕ}

def Fits (B M n z : ℕ) := ∀ j<n, slot B z j < M

theorem mask_fits (wide : 0<q) (room : v≤q) (n z : ℕ) :
    Fits (2^q) (2^v) n (z &&& bits q v n) := by
  intro i inside
  rw [read_mask wide room inside]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem drop_fits (h : Fits B M n z) : Fits B M (n-1) (z/B) := by
  intro i inside
  rw [← next_slot]
  exact h _ (by omega)

theorem capacity (v : ℕ) : 3*2^v*2^v < 2^(2*v+2) := by
  rw [pow_add _ (2*v),two_mul,pow_add]
  have := Nat.two_pow_pos v
  nlinarith

theorem carry_step (size : 3*M*M<B) (one : x<M) (three : w<M)
    (a : p%B<M) (c : b%B<M) (start : z≤M*M) (y : ℕ) :
    x*(p%B)+w*(b%B)+z<B ∧ (x+B*y)*p+w*b+z =
      (x*(p%B)+w*(b%B)+z)+B*((x+B*y)*(p/B)+w*(b/B)+y*(p%B)) := by
  have cap : x*(p%B)+w*(b%B)+z<B := by
    apply lt_of_le_of_lt _ size
    have h := Nat.mul_le_mul one.le a.le
    have g := Nat.mul_le_mul three.le c.le
    rw [mul_assoc];omega
  have eq : (x+B*y)*p+w*b+z =
      (x*(p%B)+w*(b%B)+z)+B*((x+B*y)*(p/B)+w*(b/B)+y*(p%B)) := by
    conv_lhs => rw [← Nat.mod_add_div p B,← Nat.mod_add_div b B]
    ring
  exact ⟨cap,eq⟩

/-- Three products contribute to a slot. The slack of two bits after
    doubling the width keeps all three inside that slot, even before
    masking. The incoming z is the shifted term from the previous slot. -/
theorem separate (size : 3*M*M<B) (one : x<M) (two : y<M) (three : w<M)
    (hp : Fits B M n p) (hb : Fits B M n b) (start : z≤M*M) (inside : i<n) :
    slot B ((x+B*y)*p+w*b+z) i =
      x*slot B p i+w*slot B b i+(if i=0 then z else y*slot B p (i-1)) := by
  induction i generalizing n p b z with
  | zero =>
    have a := hp 0 (by omega)
    have c := hb 0 (by omega)
    rw [first_slot] at a c
    obtain ⟨cap,eq⟩ := carry_step size one three a c start y
    rw [eq,first_slot,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt cap,
      first_slot,first_slot,ite_eq_left rfl]
  | succ i ih =>
    have a := hp 0 (by omega)
    have c := hb 0 (by omega)
    rw [first_slot] at a c
    obtain ⟨cap,eq⟩ := carry_step size one three a c start y
    rw [eq,next_slot,Nat.add_mul_div_left _ _ (by omega : 0 < B),
      Nat.div_eq_of_lt cap,zero_add,ih (drop_fits hp) (drop_fits hb)
        (Nat.mul_le_mul two.le a.le) (by omega),← next_slot,← next_slot,
      ite_eq_right (Nat.succ_ne_zero _),Nat.add_sub_cancel]
    cases i with
    | zero => rw [ite_eq_left rfl,first_slot]
    | succ i => rw [ite_eq_right (Nat.succ_ne_zero _),Nat.add_sub_cancel,← next_slot]

end Stripes.Lanes
