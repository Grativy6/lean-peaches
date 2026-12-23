import NoOverlap
namespace Window.Scale
open Window.EvenRoot Window.Turn Window.K Window.Warning

-- Integer parameters that can be checked without constructing a row.
def BaseReady (m v : ℕ) := start m 0+2*m≤(2:ℤ)^v
def Price (m a : ℕ) := 7* |firstSign m| ≤ 5*D m*(2:ℤ)^a

theorem price_exists (m : ℕ) : ∃ a, Price m a := by
  let w := (7* |firstSign m|).natAbs
  refine ⟨w.log2+1,?_⟩
  have b : (w:ℤ)<2^(w.log2+1) := by exact_mod_cast Nat.lt_log2_self
  have k : 7* |firstSign m|≤(w:ℤ) := by unfold w;rw [Int.natCast_natAbs];exact le_abs_self _
  have p := positive_scale m
  exact (k.trans b.le).trans (le_mul_of_one_le_left (by positivity) (by omega))

theorem ready_exists (m : ℕ) : ∃ v, BaseReady m v := by
  let w := (start m 0+2*m).natAbs
  refine ⟨w.log2+1,?_⟩
  have b : (w:ℤ)<2^(w.log2+1) := by exact_mod_cast Nat.lt_log2_self
  exact le_trans (by unfold w;rw [Int.natCast_natAbs];exact le_abs_self _) b.le

theorem pay {m v n a d : ℕ} (pos : 0<m)
    (ready : BaseReady m v) (enough : Price m a) (lo : 2^v≤n)
    (le : d+a≤v*depth m) : Paid m d (shift (2*m) n) := by
  have p : (2:ℤ)^v ≤ (n:ℤ) := by exact_mod_cast lo
  have start_pos := mass_positive m
  have slack_pos := slack_positive pos
  have high : start m 0≤shift (2*m) n ∧ (2:ℤ)^v≤shift (2*m) n := by
    unfold BaseReady at ready
    have z : 0<start m 0 := by unfold start;positivity
    unfold shift
    push_cast
    omega
  refine ⟨high.1,?_⟩
  have cost := positive_scale m
  calc
    _ ≤ 2^d*(5*D m*2^a) := mul_le_mul_of_nonneg_left enough (by positivity)
    _ = 5*D m*2^(d+a) := by rw [pow_add];ring
    _ ≤ 5*D m*2^(v*depth m) := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by decide : (1:ℤ)≤2) le) (by positivity)
    _ ≤ _ := by
      rw [pow_mul]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) high.2 _) (by positivity)

theorem linear_pay {m v n a d : ℕ} (pos : 0<m)
    (ready : BaseReady m v) (enough : Price m a) (lo : 2^v≤n)
    (le : d+a≤v) : Paid m d (shift (2*m) n) :=
  pay pos ready enough lo (le.trans (Nat.le_mul_of_pos_right _ (deep pos).1))

theorem higher {m u v : ℕ} (r : BaseReady m u) (h : u≤v) : BaseReady m v :=
  (show start m 0+2*m≤(2:ℤ)^u from r).trans (pow_le_pow_right₀ (by decide) h)

end Window.Scale
