import TopTerm

namespace Window.Amp
open Window.K Window.Warning Window.Center

-- An integer divisible by k+1 consecutive positive integers must
-- also be divisible by their product divided by k!.
def mass (n k : ℕ) := (n-k) * n.choose k

theorem mass_right (n k : ℕ) :
    mass n k = n.choose (k+1)*(k+1) := by
  rw [mass,mul_comm,Nat.choose_succ_right_eq]

theorem mass_step (n k : ℕ) :
    mass (n+1) (k+1)*(k+1) = (n+1)*mass n k ∧
    mass (n+1) (k+1)*(k+1) = (n-k)*mass (n+1) k := by
  unfold mass
  rw [Nat.add_sub_add_right,Nat.mul_assoc,Nat.choose_succ_right_eq]
  refine ⟨?_,by ring⟩
  rw [← Nat.choose_mul_succ_eq]
  ring

theorem common_mass (n k x : ℕ) (small : k<n)
    (all : ∀ i≤k, n-i ∣ x) : mass n k ∣ x := by
  induction k generalizing n with
  | zero => simpa [mass] using all 0 le_rfl
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      have low : mass n k ∣ x := ih n (by omega) (by
        intro i le
        simpa using all (i+1) (by omega))
      have high : mass (n+1) k ∣ x := ih _ (by omega) (fun i le => all _ (by omega))
      obtain ⟨a,b⟩ := mass_step n k
      have left : mass (n+1) (k+1)*(k+1) ∣ (n+1)*x := by
        rw [a]
        exact Nat.mul_dvd_mul_left _ low
      have right : mass (n+1) (k+1)*(k+1) ∣ (n-k)*x := by
        rw [b]
        exact Nat.mul_dvd_mul_left _ high
      have q := Nat.dvd_sub left right
      rw [←Nat.sub_mul,show n+1-(n-k)=k+1 by omega,mul_comm (k+1) x] at q
      exact Nat.dvd_of_mul_dvd_mul_right (by omega) q

end Window.Amp
