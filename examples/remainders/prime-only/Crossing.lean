import Answers
import PrimeTest

/-! Compare a collection of forced remainders at primes with the
published record of every positive modulus. Values are natural numbers. -/
namespace PrimeWorkshop.Small
open CleanPeaches.Residue

def atPrimes (f : ℕ → ℕ) :=
  ∀ p : ℕ, p.Prime → safe Nat.Prime (fun x ↦ f x % p)

def upgrade (f : ℕ → ℕ) :=
  ∀ xs ys, same Nat.Prime xs ys → summarize (xs.map f) = summarize (ys.map f)

def parityOnly (f : ℕ → ℕ) := ∀ n, f (n+2) = f n

theorem from_full {xs ys : List ℕ} (e : summarize xs = summarize ys) :
    same Nat.Prime xs ys := by
  refine ⟨by rw [← no_rows,← no_rows,e],?_⟩
  intro p _ r
  change (∀ x ∈ xs, x % p = r) ↔ ∀ y ∈ ys, y % p = r
  rw [← agrees_iff, ← agrees_iff,e]

theorem full_determines {f : ℕ → ℕ} {xs ys}
    (e : summarize (xs.map f) = summarize (ys.map f)) (m : ℕ) :
    agree (fun x ↦ f x % m) xs ys := by
  have s : xs=[] ↔ ys=[] := by
    have : xs.map f = [] ↔ ys.map f = [] := by rw [← no_rows,← no_rows,e]
    simpa using this
  refine ⟨s,fun r ↦ ?_⟩
  have t : CleanPeaches.Residue.agree (summarize (xs.map f)) m r ↔
      CleanPeaches.Residue.agree (summarize (ys.map f)) m r := by rw [e]
  simpa [agrees_iff,common] using t

theorem matched (n : ℕ) : same Nat.Prime [n,n+4] [n,n+4,n+2] := by
  refine ⟨by simp, ?_⟩
  intro p hp r
  simp only [common,rem,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  constructor
  · rintro ⟨a,b⟩
    have h4 : p ∣ 4 := by
      have h := (Nat.modEq_iff_dvd' (show n ≤ n+4 by omega)).mp (a.trans b.symm)
      simpa using h
    have h2 := hp.dvd_of_dvd_pow (show p ∣ 2^2 from h4)
    have he := (Nat.modEq_iff_dvd' (show n ≤ n+2 by omega)).mpr (by simpa using h2 : p ∣ n+2-n)
    exact ⟨a,b,(show (n+2)%p=n%p from he.symm).trans a⟩
  · exact fun h ↦ ⟨h.1,h.2.1⟩

theorem affine_primes {f : ℕ → ℕ} (h : Shape.Affine f) : atPrimes f := by
  obtain ⟨a,b,h⟩ := h
  intro p hp
  by_cases divides : p ∣ a
  · apply enlarge (q:=p)
    apply enough
    intro x z ne
    exfalso
    apply ne
    simp [h,Nat.add_mod,Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left divides _)]
  · have key (x y : ℕ) : f x % p = f y % p ↔ rem p x = rem p y := by
      rw [h,h]
      constructor
      · intro eq
        have base := Nat.ModEq.add_right_cancel' b (show a*x+b ≡ a*y+b [MOD p] from eq)
        exact base.cancel_left_of_coprime (hp.coprime_iff_not_dvd.mpr divides)
      · exact fun eq ↦ ((show x ≡ y [MOD p] from eq).mul_left a).add_right b
    apply enlarge (q:=p)
    apply enough
    intro x z ne
    exact ⟨p,⟨hp,le_rfl⟩,mt (key z x).mpr ne,fun y ↦ (key y x).mp⟩

theorem via_parity {f : ℕ → ℕ} (h : parityOnly f) (m : ℕ) :
    safe Nat.Prime (fun x ↦ f x % m) := by
  have repeat' (n : ℕ) : f n = f (n%2) := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases lt : n < 2
      · rw [Nat.mod_eq_of_lt lt]
      · obtain ⟨k,rfl⟩ : ∃ k, n=k+2 := ⟨n-2,by omega⟩
        rw [h, Nat.add_mod_right]
        exact ih _ (by omega)
  have eq (x y : ℕ) (e : x%2=y%2) : f x=f y :=
    (repeat' x).trans ((congrArg f e).trans (repeat' y).symm)
  apply enlarge (q:=2)
  apply enough
  intro x z ne
  have nx : z%2 ≠ x%2 := fun e ↦ ne (congrArg (·%m) (eq z x e))
  refine ⟨2,⟨Nat.prime_two,le_rfl⟩,nx,?_⟩
  intro y same
  change y%2=x%2
  by_contra bad
  exact ne ((congrArg (·%m) (eq z y (by omega))).trans same)

theorem boundary {f : ℕ → ℕ} (all : atPrimes f) (cycle : ∀ n, f (n+4)=f n) :
    parityOnly f := by
  intro n
  obtain ⟨p,big,hp⟩ := Nat.exists_infinite_primes (1+max (f (n+2)) (f n))
  have first : common (fun x ↦ f x % p) [n,n+4] (f n % p) := by simp [common,cycle]
  have v := ((all p hp _ _ (matched n)).2 _).mp first (n+2) (by simp)
  exact Nat.ModEq.eq_of_lt_of_lt v (by omega) (by omega)

theorem both (f : ℕ → ℕ) : Shape.Safe f ∧ atPrimes f ↔ Shape.Affine f ∨ parityOnly f := by
  rw [Shape.classification]
  constructor
  · rintro ⟨a|b,s⟩
    · exact .inl a
    · exact .inr (boundary s b.2)
  · rintro (h|h)
    · exact ⟨.inl h,affine_primes h⟩
    · have steps : Shape.EqualSteps f := by
        refine ⟨gap (f 0) (f 1),fun n ↦ ?_⟩
        induction n with
        | zero => rfl
        | succ n ih => rw [show n.succ+1=n+2 from rfl,h];unfold gap at *;omega
      exact ⟨.inr ⟨steps,fun n ↦ (h (n+2)).trans (h n)⟩,fun p _ ↦ via_parity h p⟩

#print axioms from_full
#print axioms matched
#print axioms both
end PrimeWorkshop.Small
