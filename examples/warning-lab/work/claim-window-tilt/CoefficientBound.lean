import TurnAt
namespace Window.Turn

def pitch (k : ℕ) : ℤ := 3*(k:ℤ)+5
def block (k j : ℕ) : ℤ := pitch k*j
def scale (k : ℕ) : ℤ := block k k

theorem pitch_pos (k : ℕ) : 0<pitch k := by unfold pitch;omega

theorem block_pos (k j : ℕ) : 0≤block k j :=
  mul_nonneg (pitch_pos k).le (by positivity)

theorem scale_strict {k : ℕ} (lo : 0<k) : 1≤scale k := by
  have : 0<scale k := mul_pos (pitch_pos k) (by omega : 0<(k:ℤ))
  omega

theorem block_more (k j : ℕ) : block k (j+1)=block k j+pitch k := by
  unfold block
  push_cast
  ring

theorem room (k j : ℕ) (hi : j+1≤k) :
    |offset k j|+2*((j:ℤ)+1)≤pitch k := by
  unfold pitch offset
  rw [←le_sub_iff_add_le,abs_le]
  omega

theorem bounded (k j i : ℕ) (le : j≤k) :
    |falling k j i| ≤ block k j ^ i ∧ |terms k j i| ≤ block k j ^ i := by
  induction j generalizing i with
  | zero =>
    cases i with
    | zero => simp [first_falling,first_term]
    | succ i => simp [falling,terms,block]
  | succ j ih =>
    cases i with
    | zero => simp [first_falling,first_term]
    | succ i =>
      have non := block_pos k j
      have more : block k j ≤ block k (j+1) := by rw [block_more];have := pitch_pos k;omega
      have charge := room k j le
      have b : 0≤2*((j:ℤ)+1) := by omega
      have p := pow_nonneg non i
      obtain ⟨u,v⟩ := ih i (by omega)
      have w := (ih (i+1) (by omega)).1
      have high : |falling k (j+1) (i+1)|+2*((j:ℤ)+1)*block k j^i ≤ block k (j+1)^(i+1) := by
        calc
          _ ≤ |falling k j (i+1)|+|offset k j * falling k j i|+
              2*((j:ℤ)+1)*block k j^i := by rw [falling];gcongr;exact abs_add_le _ _
          _ ≤ block k j^(i+1)+|offset k j| * block k j^i+
              2*((j:ℤ)+1)*block k j^i := by rw [abs_mul];gcongr
          _ = block k j^i*(block k j+(|offset k j|+2*((j:ℤ)+1))) := by ring
          _ ≤ block k j^i*block k (j+1) :=
            mul_le_mul_of_nonneg_left (by rw [block_more];omega) p
          _ ≤ block k (j+1)^i*block k (j+1) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ non more i) (block_pos _ _)
          _ = _ := (pow_succ _ _).symm
      refine ⟨(le_add_of_nonneg_right (mul_nonneg b p)).trans high,?_⟩
      rw [terms]
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_of_nonneg b]
      exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left v b)).trans high

theorem coefficient (k i : ℕ) : |coeff k i| ≤ scale k^i := (bounded k k i le_rfl).2

end Window.Turn
