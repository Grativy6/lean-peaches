import Catalog

/- Recover the earlier message given both clock readings and a
   fixed final label. For k ≥ n, k ≥ 2, the most expensive case is a
   change at every one of the n opportunities (ties are possible). -/
namespace Restore
open Weights Pascal
variable {k n : Nat}

def clocks (a : Fin k) (h : List (Fin k)) := (Arrival.since a h,Events.changes a h)

theorem measured (a : Fin k) (n r f : Nat) :
    (Catalog.entries n (clocks a) (r,f)).length=atPoint a n r f := by
  rw [Catalog.entries,Catalog.mass,atPoint]
  apply Pascal.ext
  intro w _
  simp [clocks]

theorem recovery (a : Fin k) (n m : Nat) :
    Catalog.lossless n m (clocks a) ↔ ∀ r f, atPoint a n r f ≤ m := by
  rw [Catalog.exact_size]
  constructor
  · intro h r f
    rw [← measured]
    exact h _
  intro h z
  obtain ⟨r,f⟩ := z
  rw [measured]
  exact h _ _

theorem above {r f} (p : r<f) : choose r f=0 := by
  induction r generalizing f with
  | zero =>
    cases f with
    | zero => omega
    | succ f => rfl
  | succ r ih =>
    cases f with
    | zero => omega
    | succ f =>
      rw [choose,ih (by omega),ih (by omega)]

theorem diagonal (r : Nat) : choose r r=1 := by
  induction r with
  | zero => rfl
  | succ r ih => rw [choose,above (by omega),ih]

theorem power {r f x : Nat} (p : f≤r) (q : r≤x) :
    choose r f ≤ x^(r-f) := by
  induction r generalizing f x with
  | zero =>
    have e : f=0 := by omega
    subst f
    simp [choose]
  | succ r ih =>
    cases f with
    | zero =>
      rw [choose]
      exact Nat.one_le_pow _ _ (by omega)
    | succ f =>
      by_cases e : f=r
      · subst f
        rw [diagonal,Nat.sub_self,Nat.pow_zero]
        exact Nat.le_refl _
      have l := ih (x:=x-1) (f:=f+1) (by omega) (by omega)
      have u := ih (x:=x-1) (f:=f) (by omega) (by omega)
      rw [choose,Nat.succ_sub_succ_eq_sub]
      apply Nat.le_trans (Nat.add_le_add l u)
      conv => lhs; rhs; rw [show r-f=r-(f+1)+1 by omega,Nat.pow_succ]
      conv => lhs;rw [Nat.add_comm,← Nat.mul_succ]
      rw [show (x-1).succ=x by omega]
      conv => rhs; rw [show r-f=r-(f+1)+1 by omega,Nat.pow_succ]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)

theorem largest (hk : 2≤k) (h : n≤k) (a : Fin k) (r f : Nat) :
    atPoint a n r f ≤ (k-1)^n := by
  by_cases ok : ClockPair.legal n r f
  · obtain ⟨p,q,u⟩ := ok
    cases f with
    | zero =>
      rw [u rfl,quiet]
      exact Nat.one_le_pow _ _ (by omega)
    | succ f =>
      cases r with
      | zero => omega
      | succ r =>
        rw [formula a p]
        have l := power (x:=k-1) (f:=f) (r:=r) (by omega) (by omega)
        apply Nat.le_trans (Nat.mul_le_mul_right _ l)
        rw [← Nat.pow_add,show r-f+(f+1)=r+1 by omega]
        exact Nat.pow_le_pow_right (by omega) p
  · rw [impossible a ok]
    exact Nat.zero_le _

theorem reaches (a : Fin k) (n : Nat) : atPoint a n n n = (k-1)^n := by
  cases n with
  | zero => rw [quiet,Nat.pow_zero]
  | succ n => rw [formula a (Nat.le_refl _),diagonal,Nat.one_mul]

theorem price (hk : 2≤k) (h : n≤k) (a : Fin k) (m : Nat) :
    Catalog.lossless n m (clocks a) ↔ (k-1)^n ≤ m := by
  rw [recovery]
  exact ⟨fun g => (reaches a n) ▸ g n n,fun fit r f => Nat.le_trans (largest hk h a r f) fit⟩

theorem sixty_four (a : Fin 17) (b : Nat) :
    Catalog.lossless 16 (2^b) (clocks a) ↔ 64≤b := by
  rw [price (by decide) (by decide),show (17-1:Nat)^16=2^64 by decide]
  constructor
  · intro l
    apply Nat.le_of_not_gt
    intro bad
    have u := Nat.pow_le_pow_right (n:=2) (by decide) (show b≤63 by omega)
    omega
  exact Nat.pow_le_pow_right (by decide)

end Restore
