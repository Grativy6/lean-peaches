import Std

namespace Adjacent

/- Remove all trailing zeros. Read the bit immediately to the left of
   the least significant one. Set the reading at zero to zero. -/
def signal (x : Nat) : Nat :=
  if x=0 then 0 else if x%2=0 then signal (x/2) else x/2%2
termination_by x
decreasing_by omega

theorem zero : signal 0=0 := by rw [signal];simp

theorem twice (x : Nat) : signal (2*x)=signal x := by
  rw [signal]
  split
  · rw [show x=0 by omega,zero]
  · rw [ite_eq_left (by omega),show 2*x/2=x by omega]

theorem strip (x r : Nat) : signal (2^r*x)=signal x := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.pow_succ',Nat.mul_assoc,twice,ih]

theorem one (r : Nat) : signal (2^r)=0 := by
  have h := strip 1 r
  rw [Nat.mul_one] at h
  rw [h,signal]
  decide

theorem pair (r : Nat) : signal (2^r+2^(r+1))=1 := by
  rw [Nat.pow_succ,show 2^r+2^r*2=2^r*3 by omega,strip,signal]
  decide

theorem eventually_single (b r : Nat) (late : b+2≤r) : signal (b+2^r)=signal b := by
  induction b using Nat.strongRecOn generalizing r with
  | ind b ih =>
    by_cases nz : b=0
    · rw [nz,Nat.zero_add,one,zero]
    obtain ⟨k,rfl⟩ : ∃ k, r=k+2 := ⟨r-2,by omega⟩
    by_cases even : b%2=0
    · have smaller := ih (b/2) (by omega) (k+1) (by omega)
      have eq : b+2^(k+2)=2*(b/2+2^(k+1)) := by rw [Nat.pow_succ 2 (k+1)];omega
      rw [eq,twice,smaller]
      exact (twice (b/2)).symm.trans (congrArg signal (by omega))
    · rw [Nat.pow_succ 2 (k+1),Nat.pow_succ 2 k]
      conv => lhs; rw [signal]
      conv => rhs; rw [signal]
      repeat' first | omega | split

theorem all_patterns (B r : Nat) (late : B+2≤r) :
    ∀ b≤B, signal (b+2^r)=signal b :=
  fun b h => eventually_single b r (by omega)

theorem never_together (T : Nat → Prop)
    (run : ∀ k L : Nat, ∃ a, k≤a ∧ ∀ i, a ≤ i → i<a+L → T i) :
    ∀ k : Nat, ∃ i, k ≤ i ∧ T i ∧ T (i+1) ∧ signal (2^i+2^(i+1))≠signal 0 := by
  intro k
  obtain ⟨a,p,h⟩ := run k 2
  exact ⟨a,p,h a (Nat.le_refl a) (by omega),h (a+1) (by omega) (by omega),by rw [zero,pair];decide⟩

end Adjacent
