import Column

/- The exact period of the legal counts modulo a positive number of
   binary digits. The period is sharp even on an arbitrary late tail. -/
namespace Window.Warning.Lift
open Window.K

def Period (start k b d : Nat) : Prop :=
  ∀ n, start ≤ n → ways (n+d) k % 2^b = ways n k % 2^b

def Trace (k b n : Nat) := fun t : Nat => ways (n+t) k % 2^b

private theorem repeat_period {k b start d : Nat} (per : Period start k b d) (c : Nat) :
    Period start k b (d*c) := by
  intro n hn
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Nat.mul_succ, ←Nat.add_assoc, per _ (by omega)]
    exact ih

theorem period_upper (m k b : Nat) (hi : k < 2*2^m) :
    Period 0 k b (2^(m+b)) := by
  intro n _
  have h := pulse n k m b hi
  have d := Nat.pow_dvd_pow 2 (by omega : b ≤ b+1)
  have h' := congrArg (· % 2^b) h
  rw [Nat.mod_mod_of_dvd _ d, Nat.mod_mod_of_dvd _ d, Nat.add_mul_mod_self_left] at h'
  exact h'

private theorem to_odd_multiple (d t : Nat) (bad : ¬ 2^(t+1) ∣ d) :
    ∃ c u : Nat, d*c=2^t*(2*u+1) := by
  induction t generalizing d with
  | zero =>
    refine ⟨1,d/2,?_⟩
    change ¬ 2 ∣ d at bad
    rw [Nat.pow_zero,Nat.mul_one,Nat.one_mul]
    omega
  | succ t ih =>
    by_cases even : 2 ∣ d
    · obtain ⟨z,rfl⟩ := even
      have low : ¬ 2^(t+1) ∣ z := by
        intro dv
        apply bad
        rw [Nat.pow_succ']
        exact Nat.mul_dvd_mul_left 2 dv
      obtain ⟨c,u,e⟩ := ih z low
      exact ⟨c,u,by rw [Nat.mul_assoc,e,Nat.pow_succ' (n:=t),Nat.mul_assoc]⟩
    · refine ⟨2^(t+1),d/2,?_⟩
      rw [Nat.mul_comm d,show 2*(d/2)+1=d by omega]

theorem period_iff (m k b start d : Nat) (lo : 2^m ≤ k) (hi : k < 2*2^m) :
    Period start k (b+1) d ↔ 2^(m+(b+1)) ∣ d := by
  constructor
  · intro h
    apply Decidable.byContradiction
    intro bad
    obtain ⟨c,u,e⟩ := to_odd_multiple d (m+b) bad
    let big := 2^(m+(b+1))*start
    have ge : start ≤ big := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
    have hit := repeat_period h c big ge
    have shift (n : Nat) : ways (n+big) k % 2^(b+1) = ways n k % 2^(b+1) :=
      repeat_period (period_upper m k (b+1) hi) start n (Nat.zero_le _)
    have at0 := shift 0
    rw [Nat.zero_add] at at0
    rw [Nat.add_comm big,shift,at0,e,Nat.mul_add,Nat.mul_one,←Nat.mul_assoc,
        ←Nat.pow_succ, Nat.add_comm] at hit
    change ways (2^(m+b) + 2^(m+(b+1))*u) k % 2^(b+1) = ways 0 k % 2^(b+1) at hit
    have ah := repeat_period (period_upper m k (b+1) hi) u (2^(m+b)) (Nat.zero_le _)
    rw [ah] at hit
    have jump := pulse 0 k m b hi
    rw [Nat.zero_add,response,ite_eq_left lo,ways,ways,Nat.mul_one] at jump
    rw [ways] at hit
    have z := jump.symm.trans hit
    have dvd : 2^(b+1) ∣ 2^b := by
      obtain ⟨i,j,ij⟩ := Nat.mod_eq_mod_iff.mp z
      have q : 2^b%2^(b+1)=0%2^(b+1) := Nat.mod_eq_mod_iff.mpr ⟨i,j,by omega⟩
      exact Nat.dvd_of_mod_eq_zero (q.trans (Nat.zero_mod _))
    have ne := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp dvd
    omega
  · rintro ⟨c,rfl⟩ n _
    exact repeat_period (period_upper _ _ _ hi) c n (Nat.zero_le _)

theorem trace_iff (m k b x y : Nat) (lo : 2^m ≤ k) (hi : k < 2*2^m) :
    Trace k (b+1) x = Trace k (b+1) y ↔ x % 2^(m+(b+1)) = y % 2^(m+(b+1)) := by
  constructor
  · intro eq
    have fwd (n d : Nat) (same : Trace k (b+1) n = Trace k (b+1) (n+d)) :
        n%2^(m+(b+1)) = (n+d)%2^(m+(b+1)) := by
      have p : Period n k (b+1) d := by
        intro t ht
        obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le ht
        rw [Nat.add_right_comm]
        exact (congrFun same j).symm
      obtain ⟨c,rfl⟩ := (period_iff m k b n d lo hi).mp p
      exact (Nat.add_mul_mod_self_left _ _ _).symm
    rcases Nat.le_total x y with small|small
    · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le small
      exact fwd x d eq
    · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le small
      exact (fwd y d eq.symm).symm
  · intro eq
    obtain ⟨a,c,e⟩ := Nat.mod_eq_mod_iff.mp eq
    have move (n i t : Nat) : Trace k (b+1) (n+i*2^(m+(b+1))) t = Trace k (b+1) n t := by
      unfold Trace
      rw [Nat.mul_comm i,Nat.add_right_comm]
      exact repeat_period (period_upper _ _ _ hi) i _ (Nat.zero_le _)
    funext t
    rw [← move x a,e,move]

end Window.Warning.Lift
