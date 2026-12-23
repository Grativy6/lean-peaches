import Pulse

/- Does the legal count remember the low bits of the quotient of n by p?
   Yes exactly when the smaller partial sum is odd on this branch. -/
namespace Window.Warning.Lift
open Window.K

def column (m k r t : Nat) := ways (r+2^m*t) k

theorem response_fixed (m k r t : Nat) (hi : k < 2*2^m) :
    response (2^m) (r+2^m*t) k % 2 = response (2^m) r k % 2 := by
  have pos := Nat.two_pow_pos m
  unfold response
  split
  · induction t with
    | zero => simp
    | succ t ih =>
      rw [Nat.mul_succ, ←Nat.add_assoc]
      have eq := pulse (r+2^m*t) (k-2^m) m 0 (by omega)
      unfold response at eq
      rw [ite_eq_right (by omega),Nat.mul_zero,Nat.add_zero] at eq
      exact eq.trans ih
  · rfl

theorem step (m k r t b : Nat) (hi : k < 2*2^m) :
    column m k r (t+2^b) % 2^(b+1) =
      (column m k r t + 2^b * (response (2^m) r k % 2)) % 2^(b+1) := by
  unfold column
  rw [Nat.mul_add,← Nat.add_assoc,← Nat.pow_add,pulse _ _ _ _ hi,Nat.pow_succ]
  rw [← Nat.add_mod_mod,Nat.mul_mod_mul_left,response_fixed _ _ _ _ hi]

theorem steps (m k r t b u : Nat) (hi : k < 2*2^m) :
    column m k r (t+2^b*u) % 2^(b+1) =
      (column m k r t + 2^b*u*(response (2^m) r k % 2)) % 2^(b+1) := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,step _ _ _ _ _ hi,←Nat.mod_add_mod,ih,
        Nat.mod_add_mod, Nat.add_assoc,Nat.add_mul]

private theorem shrink {a b s : Nat} (e : a%2^(s+1)=b%2^(s+1)) :
    a%2^s=b%2^s := by
  have d := Nat.pow_dvd_pow 2 (by omega : s ≤ s+1)
  rw [←Nat.mod_mod_of_dvd a d,e,Nat.mod_mod_of_dvd _ d]

private theorem cancel {x y q : Nat} :
    (x+y)%q=x%q ↔ q ∣ y := by
  constructor
  · intro h
    obtain ⟨a,b,e⟩ := Nat.mod_eq_mod_iff.mp h
    have z : y%q=0%q := Nat.mod_eq_mod_iff.mpr ⟨a,b,by omega⟩
    exact Nat.dvd_of_mod_eq_zero (z.trans (Nat.zero_mod _))
  · rintro ⟨z,rfl⟩
    exact Nat.add_mul_mod_self_left _ _ _

theorem preserves (m k r b x y : Nat) (hi : k < 2*2^m)
    (eq : x%2^b = y%2^b) :
    column m k r x % 2^b = column m k r y % 2^b := by
  have times (t u : Nat) : column m k r (t+u*2^b) % 2^b = column m k r t % 2^b := by
    rw [Nat.mul_comm u]
    refine (shrink (steps m k r t b u hi)).trans ?_
    exact cancel.mpr (Nat.dvd_trans (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _))
  obtain ⟨a,c,h⟩ := Nat.mod_eq_mod_iff.mp eq
  rw [← times x a,h,times]

theorem reflects (m k r b : Nat) (hi : k < 2*2^m) (odd : response (2^m) r k % 2 = 1) :
    ∀ x y : Nat, column m k r x % 2^b = column m k r y % 2^b → x%2^b = y%2^b := by
  induction b with
  | zero => simp [Nat.mod_one]
  | succ b ih =>
    have forward (x d : Nat)
        (eq : column m k r (x+d) % 2^(b+1) = column m k r x % 2^(b+1)) :
        (x+d)%2^(b+1)=x%2^(b+1) := by
      have low := ih (x+d) x (shrink eq)
      obtain ⟨u,rfl⟩ := cancel.mp low
      rw [steps _ _ _ _ _ _ hi, odd,Nat.mul_one] at eq
      exact cancel.mpr (cancel.mp eq)
    intro x y e
    rcases Nat.le_total x y with small | small
    · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le small
      exact (forward x d e.symm).symm
    · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le small
      exact forward y d e

def Faithful (m k r b : Nat) : Prop :=
  ∀ x y : Nat, column m k r x % 2^b = column m k r y % 2^b ↔ x%2^b = y%2^b

theorem faithful_iff (m k r b : Nat) (hi : k < 2*2^m) :
    Faithful m k r (b+1) ↔ response (2^m) r k % 2 = 1 := by
  constructor
  · intro faithful
    rcases Nat.mod_two_eq_zero_or_one (response (2^m) r k) with z|z
    · have h := step m k r 0 b hi
      rw [z,Nat.mul_zero,Nat.add_zero] at h
      have d := cancel.mp ((faithful _ _).mp h)
      have bad := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp d
      omega
    · exact z
  · exact fun odd x y => ⟨reflects m k r (b+1) hi odd x y,preserves m k r (b+1) x y hi⟩

theorem dyadic (m r b : Nat) : Faithful m (2^m) r b := by
  have hi : 2^m < 2*2^m := by have := Nat.two_pow_pos m; omega
  cases b with
  | zero => simp [Faithful,Nat.mod_one]
  | succ b => apply (faithful_iff m _ r b hi).mpr; simp [response,zero_limit]

end Window.Warning.Lift
