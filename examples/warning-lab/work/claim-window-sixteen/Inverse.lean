import Period

/- A constructive inverse. Read the output from the least significant
   bit and choose the next input bit. Evaluation uses the proved
   binomial recurrence, with a strictly positive divisor at every step. -/
namespace Window.Warning.Lift
open Window.K

def inverse (m k r y : Nat) : Nat → Nat
  | 0 => 0
  | b+1 =>
    let t := inverse m k r y b
    if (along (r+2^m*t) k).2 % 2^(b+1) = y % 2^(b+1) then t else t+2^b

private theorem split_bit (x y b : Nat) (h : x%2^b=y%2^b) :
    x%2^(b+1)=y%2^(b+1) ∨ (x+2^b)%2^(b+1)=y%2^(b+1) := by
  let d := 2^b
  have pos : 0 < d := Nat.two_pow_pos b
  have cases' (z : Nat) : z%(d*2) = z%d ∨ z%(d*2) = z%d+d := by
    have a := Nat.mod_lt z (show 0 < d*2 by omega)
    have e := Nat.mod_mod_of_dvd z (Nat.dvd_mul_right d 2)
    by_cases small : z%(d*2) < d
    · left; rw [Nat.mod_eq_of_lt small] at e;exact e
    · right
      rw [Nat.mod_eq_sub_mod (Nat.le_of_not_gt small),
        Nat.mod_eq_of_lt (by omega : z%(d*2)-d < d)] at e
      omega
  change x%d=y%d at h
  rw [Nat.pow_succ]
  change x%(d*2)=y%(d*2) ∨ (x+d)%(d*2)=y%(d*2)
  have ax := cases' x
  have ay := cases' y
  have hx := Nat.mod_lt x pos
  by_cases ok : x%(d*2)=y%(d*2)
  · exact Or.inl ok
  right
  rw [← Nat.mod_add_mod]
  rcases ax with ax|ax
  · rw [ax,Nat.mod_eq_of_lt (by omega : x%d+d<d*2)]
    omega
  · rw [ax,Nat.add_assoc,← Nat.mul_two,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    omega

theorem inverse_range (m k r y b : Nat) : inverse m k r y b < 2^b := by
  induction b with
  | zero => simp [inverse]
  | succ b ih =>
    rw [inverse,Nat.pow_succ]
    dsimp only
    split <;> omega

theorem reaches (m k r b y : Nat) (hi : k < 2*2^m) (odd : response (2^m) r k % 2 = 1) :
    column m k r (inverse m k r y b) % 2^b = y%2^b := by
  induction b with
  | zero => simp [Nat.mod_one]
  | succ b ih =>
    rw [inverse]
    simp only [along_exact]
    change column m k r (if column m k r (inverse m k r y b) % 2^(b+1) = y%2^(b+1)
        then inverse m k r y b else inverse m k r y b + 2^b) % 2^(b+1) = y%2^(b+1)
    split
    · assumption
    · rename_i ne
      rw [step _ _ _ _ _ hi,odd,Nat.mul_one]
      exact (split_bit _ _ _ ih).resolve_left ne

theorem inverse_iff (m k r b y x : Nat) (hi : k < 2*2^m) (odd : response (2^m) r k % 2 = 1) :
    column m k r x % 2^b = y%2^b ↔ x % 2^b = inverse m k r y b := by
  have pin := reaches m k r b y hi odd
  have h := Nat.mod_eq_of_lt (inverse_range m k r y b)
  constructor
  · exact fun e => (reflects m k r b hi odd _ _ (e.trans pin.symm)).trans h
  · exact fun e => (preserves m k r b x _ hi (e.trans h.symm)).trans pin

-- This characterization also proves that increasing the precision by
-- one step either keeps the answer or adds one single new high bit.
theorem dyadic_inverse (m r b y x : Nat) :
    ways (r+2^m*x) (2^m) % 2^b = y%2^b ↔ x % 2^b = inverse m (2^m) r y b := by
  apply inverse_iff
  · have := Nat.two_pow_pos m;omega
  · simp [response,zero_limit]

def rebuild (m b r y : Nat) := r + 2^m * inverse m (2^m) r y b

theorem rebuild_spec (m b n y : Nat) :
    ways n (2^m) % 2^b = y%2^b ↔ n % 2^(m+b) = rebuild m b (n%2^m) y := by
  have spec := dyadic_inverse m (n%2^m) b y (n/2^m)
  rw [Nat.mod_add_div] at spec
  rw [spec,Nat.pow_add]
  have h : n % (2^m * 2^b) = n%2^m + 2^m * ((n/2^m)%2^b) := by
    have small := Nat.mod_lt n (Nat.two_pow_pos m)
    have hl := Nat.mod_lt (n/2^m) (Nat.two_pow_pos b)
    have up := Nat.mul_le_mul_left (2^m) hl
    have cap : n%2^m + 2^m * ((n/2^m)%2^b) < 2^m*2^b := by
      change 2^m * ((n/2^m)%2^b+1) ≤ _ at up
      rw [Nat.mul_succ] at up
      omega
    refine ((Nat.div_mod_unique (Nat.mul_pos (Nat.two_pow_pos m) (Nat.two_pow_pos b))).mpr
      (show _ ∧ _ from ⟨?_,cap⟩) :
        n/(2^m*2^b) = n/2^m/2^b ∧ n%(2^m*2^b) = _).2
    rw [Nat.add_assoc,Nat.mul_assoc,←Nat.mul_add,Nat.mod_add_div,Nat.mod_add_div]
  rw [h,rebuild]
  constructor
  · intro eq; rw [eq]
  · exact fun eq => Nat.mul_left_cancel (Nat.two_pow_pos m) (Nat.add_left_cancel eq)

end Window.Warning.Lift
