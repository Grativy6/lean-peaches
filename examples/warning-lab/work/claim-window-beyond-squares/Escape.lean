import LatePrice
noncomputable section
namespace Window.Beyond
open Window.FactorGap Finset Window.K Window.Warning Window.Center

set_option exponentiation.threshold 1024
variable {k n b h q L A H : ℕ}

theorem Budget.escape (z : Budget A h q L) (sc : Scale n L H)
    (ok : Later k n b) (qk : q≤k) (wide : 128≤k)
    (abundant : 128^3*(A*A)≤k) : A*k < H := by
  by_contra! small
  have doubled := (Nat.pow_le_pow_right (by decide : 0<2) z.size).trans sc.tight
  have v := (long_size ok (by omega)).trans_le (Nat.mul_le_mul_left _ sc.cover)
  have upper : k<16*H := by
    apply (Nat.pow_lt_pow_iff_left (by decide : 2≠0)).mp
    exact v.trans_eq (by ring)
  have large := z.size
  have cap : k≤56*(L*H) := by
    have := Nat.mul_le_mul_right H large;omega
  obtain ⟨a,pa,cost⟩ := z.coefficient sc small ok qk wide abundant
  have need := distant (sc.wide z.size cap) pa
  have r := Nat.mul_le_mul_right k (show 229*L+1≤512*(29*L/64+3) by omega)
  rw [add_mul,one_mul,mul_assoc,mul_assoc] at r
  omega

theorem Budget.cross (z : Budget A h q L) (sc : Scale n L H)
    (ok : Later k n b) (qk : q≤k) (wide : 128≤k)
    (abundant : 128^3*(A*A)≤k) (round : H=n.sqrt+1) :
    (A*k)^2≤n := by
  have u := z.escape sc ok qk wide abundant
  rw [round] at u
  rw [pow_two]
  exact (Nat.mul_le_mul (Nat.le_of_lt_succ u) (Nat.le_of_lt_succ u)).trans (Nat.sqrt_le n)

def span (A : ℕ) := 16+2*A.log2
def density (A : ℕ) := 10*(span A+2)
def panel (A : ℕ) := wheel (density A)

def height (A : ℕ) :=
  512 + 128^3*(A*A) + 128*(panel A+1)*(A*A) + 2*move A*fall A

theorem span_ok (A : ℕ) : 16384*(A*A)≤2^(span A) := by
  have u := (Nat.lt_log2_self (n:=A)).le
  exact (Nat.mul_le_mul_left 16384 (Nat.mul_le_mul u u)).trans_eq
    (by rw [span,pow_add (2:ℕ) 16,mul_comm 2 A.log2,pow_mul 2 A.log2 2,pow_succ 2 A.log2];ring)

theorem setup (pos : 0<A) (tall : height A≤L) :
    Budget A (span A) (panel A) L := by
  unfold height at tall
  exact ⟨pos,by omega,span_ok _,wheel_price (density A),by omega,by omega⟩

theorem enough (pos : 0<A) (top : height A≤k) :
    panel A≤k ∧ 128≤k ∧ 128^3*(A*A)≤k := by
  unfold height at top
  have := Nat.le_mul_of_pos_right (128*(panel A+1)) (by positivity : 0<A*A)
  omega

/-- A bit-length condition directly on the row, parameterized by the requested scale. -/
theorem high_row (pos : 0<A) (wide : height A≤k) (tall : height A≤n.log2+1)
    (ok : Later k n b) : (A*k)^2≤n := by
  obtain ⟨qk,big,abundant⟩ := enough pos wide
  have past := ok.past
  exact (setup pos tall).cross (use_scale n (by omega)) ok qk big abundant rfl

end Window.Beyond
