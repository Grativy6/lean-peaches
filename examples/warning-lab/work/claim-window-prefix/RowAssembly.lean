import Lifting
import Mathlib.Data.Nat.ChineseRemainder
noncomputable section
namespace Window.Prefix
open Window.K Window.Warning Window.Exponents Finset

variable {Q L n k f d m b a r t x q p i j u w N z : ℕ}
variable {S : Finset ℕ}

/-- The test always refers to the same n and b. -/
def Fits (Q k n b : ℕ) :=
  ∀ ⦃q : ℕ⦄, q.Prime → k<q → q≤Q → ways n k ≡ 2^b [MOD q]

def Possible (q k b : ℕ) := ∃ x, ways x k ≡ 2^b [MOD q]

def feasible (Q k b : ℕ) := ∀ ⦃q : ℕ⦄, q.Prime → k<q → q≤Q → Possible q k b

def primes (Q k : ℕ) := (Nat.primesLE Q).filter (k<·)

theorem prime_key : q∈primes Q k ↔ q.Prime ∧ k<q ∧ q≤Q := by
  simp only [primes,mem_filter,Nat.mem_primesLE]
  tauto

theorem fits_mono (h : Fits Q k n b) (le : z≤Q) : Fits z k n b :=
  fun _ g lo hi => h g lo (hi.trans le)

theorem actual_fits (Q : ℕ) (h : ways n k=2^b) : Fits Q k n b := by
  intro p _ _ _
  rw [h]

theorem row_exists (h : Fits Q k n b) : feasible Q k b :=
  fun _ g lo hi => ⟨n,h g lo hi⟩

/-- Combine the prime rows and an independent residue at a coprime modulus. -/
theorem assemble (small : ∀ q∈S, q.Prime ∧ k<q)
    (each : ∀ q∈S, Possible q k b) (free : ∀ q∈S, m.Coprime q)
    (pos : 0<m) (x L : ℕ) :
    ∃ n>L, n ≡ x [MOD m] ∧ ∀ q∈S, ways n k ≡ 2^b [MOD q] := by
  classical
  have assign : ∀ q, ∃ y, q∈S → ways y k ≡ 2^b [MOD q] := by
    intro q
    by_cases mem : q∈S
    · obtain ⟨y,hy⟩ := each q mem
      exact ⟨y,fun _ => hy⟩
    exact ⟨0,fun a => False.elim (mem a)⟩
  choose y hy using assign
  obtain ⟨z,modz⟩ := Nat.chineseRemainderOfFinset y id S
    (fun q h => (small q h).1.ne_zero)
    (fun _ h _ j ne => (Nat.coprime_primes (small _ h).1 (small _ j).1).mpr ne)
  let W := S.prod id
  have cp : m.Coprime W := Nat.coprime_prod_right_iff.mpr free
  have hp : 0<W := prod_pos fun q h => (small q h).1.pos
  obtain ⟨u,hm,hw⟩ := Nat.chineseRemainder cp x z
  let v := m*W*(L+1)
  have large : L+1≤v := Nat.le_mul_of_pos_left _ (Nat.mul_pos pos hp)
  refine ⟨u+v,by omega,?_,?_⟩
  · exact (Nat.add_modEq_left_iff.mpr ((dvd_mul_right m W).trans (dvd_mul_right _ _))).trans hm
  have all : u+v ≡ z [MOD W] :=
    (Nat.add_modEq_left_iff.mpr ((dvd_mul_left W m).trans (dvd_mul_right _ _))).trans hw
  intro q h
  have eq : u+v ≡ y q [MOD q] := (all.of_dvd (dvd_prod_of_mem id h)).trans (modz q h)
  exact (Window.Inside.row_digit (small _ h).1 eq (small _ h).2).trans (hy q h)

/-- Preserve any finite, preselected strip of binary digits independently of all odd tests. -/
theorem keep_binary (hk : 2≤k) (ok : feasible Q k b) (x w L : ℕ) :
    ∃ n>L, n ≡ x [MOD 2^w] ∧ Fits Q k n b := by
  have free : ∀ q∈primes Q k, (2^w).Coprime q := by
    intro q h
    obtain ⟨p,lo,_⟩ := prime_key.mp h
    exact (Nat.coprime_two_left.mpr (p.odd_of_ne_two (by omega))).pow_left _
  obtain ⟨n,lt,dv,all⟩ := assemble
    (fun _ h => ⟨(prime_key.mp h).1,(prime_key.mp h).2.1⟩)
    (fun _ h => ok (prime_key.mp h).1 (prime_key.mp h).2.1 (prime_key.mp h).2.2)
    free (Nat.two_pow_pos _) x L
  exact ⟨n,lt,dv,fun q p lo hi => all _ (prime_key.mpr ⟨p,lo,hi⟩)⟩

theorem above_row (hk : 0<k) (n : ℕ) : n+1 ≤ ways n k := by
  induction n with
  | zero => rw [saturated 0 k (Nat.zero_le _),pow_zero];decide
  | succ j ih => exact ih.trans_lt (Lift.strict_runs k _ _ hk (Nat.lt_succ_self j))

theorem odd_row (hk : 0<k) (hn : 0<n) (z : n ≡ 0 [MOD 2^k]) :
    ways n k%2=1 ∧ ∀ a, ways n k ≠ 2^a := by
  have odd := Odd.ways_shift 2 k 0 n (Nat.modEq_zero_iff_dvd.mp z)
  rw [zero_add,saturated 0 k (Nat.zero_le _),pow_zero] at odd
  refine ⟨odd,fun a h => ?_⟩
  cases a with
  | zero =>
    have := above_row hk n
    rw [h,pow_zero] at this
    omega
  | succ a =>
    rw [h,Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (Nat.succ_ne_zero a))] at odd
    exact (by decide : (0:ℕ) ≠ 1%2) odd

def FalsePass (Q k n b : ℕ) :=
  Fits Q k n b ∧ 2^b<ways n k ∧ ways n k%2=1 ∧ ∀ a, ways n k≠2^a

theorem common_row (hk : 2≤k) :
    feasible Q k b ↔ ∀ L, ∃ n>L, FalsePass Q k n b := by
  constructor
  · intro ok L
    obtain ⟨n,large,z,h⟩ := keep_binary hk ok 0 k (max L (2^b))
    have lt : 0<n := (Nat.two_pow_pos _).trans ((le_max_right ..).trans_lt large)
    have high := above_row (by omega : 0<k) n
    exact ⟨n,by omega,h,by omega,odd_row (by omega) lt z⟩
  intro h
  obtain ⟨n,_,ok⟩ := h 0
  exact row_exists ok.1

theorem shared_iff (hk : 2≤k) : (∃ n, Fits Q k n b) ↔ feasible Q k b := by
  refine ⟨fun ⟨_,u⟩ => row_exists u,fun a => ?_⟩
  obtain ⟨n,_,ok⟩ := (common_row hk).mp a 0
  exact ⟨n,ok.1⟩

end Window.Prefix
