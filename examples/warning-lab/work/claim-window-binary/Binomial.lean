import Branches
import Gap

/- An exact filter for all allowances. The starting row is twice the
   allowance plus two, one more than the first guaranteed hit. -/
namespace Window.Binary
open Window.K Window.Warning

def factorial : Nat → Nat
  | 0 => 1
  | j+1 => (j+1)*factorial j

-- The two entries store j! S_j(base+x) and j! choose(base+x,j).
def build (base : Nat) : Nat → Poly × Poly
  | 0 => ([1],[1])
  | j+1 =>
    let prev := build base j
    let next := linear (base-j) 1 prev.2
    (plus (scale (j+1) prev.1) next,next)

theorem column_step (base x j : Nat) (lo : j ≤ base) :
    (j+1)*choose (base+x) (j+1) = (base-j+x)*choose (base+x) j := by
  have h := adjacent (base+x) j
  have e : base+x+1 = j+1+(base-j+x) := by omega
  rw [Nat.mul_add,e,Nat.add_mul (j+1)] at h
  exact Nat.add_left_cancel h

theorem build_sound (base x k : Nat) (lo : k ≤ base) :
    eval x (build base k).1 = factorial k * ways (base+x) k ∧
    eval x (build base k).2 = factorial k * choose (base+x) k := by
  induction k with
  | zero =>
    simp [build,eval,factorial,zero_limit,choose]
  | succ k ih =>
    have h := ih (by omega)
    have step : eval x (linear (base-k) 1 (build base k).2) =
        factorial (k+1)*choose (base+x) (k+1) := by
      rw [eval_linear,h.2,factorial,Nat.one_mul,Nat.mul_comm (k+1),
          Nat.mul_assoc (factorial k),column_step _ _ _ (by omega),Nat.mul_left_comm]
    rw [build]
    dsimp only
    refine ⟨?_,step⟩
    rw [eval_plus,step,eval_scale,h.1,increment,Nat.mul_add,
        factorial]
    simp only [Nat.mul_assoc]

def start (k : Nat) := 2*k+2

def threshold (k : Nat) := Nat.gcd (factorial k) (2^k) * 2^(2*k+1)

theorem threshold_forced (k n : Nat) (pos : 0 < k) (ge : start k ≤ n)
    (hit : Extra n k) : threshold k ∣ factorial k * ways n k := by
  apply Nat.mul_dvd_mul (Nat.gcd_dvd_left _ _)
  exact Lift.later_power n k (2*k+1) (2*k) pos ge (odd_half k).1 hit

def survivors (k b : Nat) : List Nat :=
  (collect (threshold k) b (trim (threshold k) (build (start k) k).1)).map (start k + ·)

theorem survivors_iff (k b n : Nat) :
    n ∈ survivors k b ↔ start k ≤ n ∧ n < start k + 2^b ∧
      threshold k ∣ factorial k * ways n k := by
  have spec (x : Nat) :
      threshold k ∣ eval x (trim (threshold k) (build (start k) k).1) ↔
      threshold k ∣ factorial k * ways (start k+x) k := by
    rw [Nat.dvd_iff_mod_eq_zero,eval_trim,(build_sound _ _ _ (by unfold start;omega)).1,
        ←Nat.dvd_iff_mod_eq_zero]
  simp only [survivors,List.mem_map,collect_iff,spec]
  constructor
  · rintro ⟨x,⟨lt,dv⟩,rfl⟩
    exact ⟨by omega,by omega,dv⟩
  · rintro ⟨ge,lt,dv⟩
    obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le ge
    exact ⟨x,⟨by omega,dv⟩,rfl⟩

def isPower (n k : Nat) : Bool :=
  let y := (along n k).2
  decide (y=2^y.log2)

theorem exact_test (n k : Nat) (gt : k < n) : isPower n k = true ↔ Extra n k := by
  simp only [isPower,along_exact,decide_eq_true_eq]
  rw [power_iff,and_iff_right gt]
  constructor
  · exact fun e => ⟨_,e⟩
  · rintro ⟨b,e⟩;rw [e,Nat.log2_two_pow]

def later (k b : Nat) := (survivors k b).filter fun n => isPower n k

theorem later_iff (k b n : Nat) (pos : 0 < k) :
    n ∈ later k b ↔ start k ≤ n ∧ n < start k + 2^b ∧ Extra n k := by
  rw [later,List.mem_filter,survivors_iff]
  have gt : k < start k := by unfold start;omega
  constructor
  · rintro ⟨⟨ge,lt,_⟩,p⟩
    exact ⟨ge,lt,(exact_test n k (by omega)).mp p⟩
  · rintro ⟨ge,lt,p⟩
    exact ⟨⟨ge,lt,threshold_forced _ _ pos ge p⟩,(exact_test n k (by omega)).mpr p⟩

def oddAfter (m : Nat) :=
  later (2*m+1) ((Odd.bound m).log2+1)

theorem odd_after_iff (m n : Nat) (pos : 0 < m) :
    n ∈ oddAfter m ↔ 2*(2*m+1)+1 < n ∧ Extra n (2*m+1) := by
  rw [oddAfter,later_iff _ _ _ (by omega)]
  unfold start
  constructor
  · exact fun h => ⟨h.1,h.2.2⟩
  · rintro ⟨gt,hit⟩
    have high : n < Odd.bound m := by
      have p : 0 < Odd.bound m := Nat.mul_pos (Odd.common_pos m) (Nat.two_pow_pos _)
      exact Nat.le_of_dvd p (Odd.compact_divisor _ _ pos hit)
    have e : Odd.bound m < 2^((Odd.bound m).log2+1) := Nat.lt_log2_self
    exact ⟨gt,by omega,hit⟩

theorem odd_result (m n : Nat) (pos : 0 < m) :
    Extra n (2*m+1) ↔ n=2*(2*m+1)+1 ∨ n ∈ oddAfter m := by
  rw [odd_after_iff _ _ pos]
  constructor
  · intro h
    have early := lower_half _ _ h
    rcases Nat.eq_or_lt_of_le early with e|lt
    · exact Or.inl e.symm
    · exact Or.inr ⟨lt,h⟩
  · rintro (rfl|l)
    · exact halfway _
    · exact l.2

end Window.Binary
