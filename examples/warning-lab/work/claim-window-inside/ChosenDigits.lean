import PrimeSeat
noncomputable section
namespace Window.Inside
open Window.K Window.Warning Finset

variable {n k d c j N p a b i y t h r m : ℕ}

def cadence (k p : ℕ) := p^(Nat.log p k+1)
def window (k : ℕ) := ∏ p ∈ (fee k).primeFactors, cadence k p

def Shows (N k d p : ℕ) :=
  p^(d.factorization p) ∣ N ∧ ¬ p^(d.factorization p+1) ∣ N ∧
    (p∣d → count N k ≡ 1 [MOD p])

theorem room (hd : d∣fee k) (hp : p.Prime) :
    d.factorization p≤Nat.log p k := by
  by_cases z : d.factorization p=0
  · omega
  have nd := Nat.ne_of_gt (Nat.pos_of_dvd_of_pos hd (fee_pos k))
  have dv := (hp.pow_dvd_iff_le_factorization nd).mpr (le_refl (d.factorization p))
  obtain ⟨i,hi,di⟩ := power_seat hp (Nat.pos_of_ne_zero z) (dv.trans hd)
  exact Nat.le_log_of_pow_le hp.one_lt
    ((Nat.le_of_dvd (seat.mp hi).1 di).trans (seat.mp hi).2.1)

theorem local_start (hd : d∣fee k) (hp : p.Prime) :
    ∃ y, Shows y k d p := by
  have nd := Nat.ne_of_gt (Nat.pos_of_dvd_of_pos hd (fee_pos k))
  by_cases dv : p∣d
  · have pos : 0<d.factorization p := Nat.pos_of_ne_zero fun h => by
      rcases (Nat.factorization_eq_zero_iff d p).mp h with bad|bad|bad
      · exact bad hp
      · exact bad dv
      · exact nd bad
    have part := (hp.pow_dvd_iff_le_factorization nd).mpr (le_refl (d.factorization p))
    obtain ⟨y,seat,yes,no,minimal⟩ := first_seat hp pos (part.trans hd)
    exact ⟨y,yes,no,fun _ => single hp seat yes minimal⟩
  refine ⟨1,?_⟩
  rw [Shows,Nat.factorization_eq_zero_of_not_dvd dv,pow_zero,zero_add,pow_one]
  exact ⟨one_dvd _,hp.not_dvd_one,fun bad => (dv bad).elim⟩

theorem local_copy (hd : d∣fee k) (hp : p.Prime)
    (same : N ≡ y [MOD cadence k p]) (at_y : Shows y k d p) : Shows N k d p := by
  have nd := room hd hp
  have first : p^(d.factorization p)∣cadence k p :=
    pow_dvd_pow _ (by omega : d.factorization p≤Nat.log p k+1)
  have next : p^(d.factorization p+1)∣cadence k p :=
    pow_dvd_pow _ (Nat.succ_le_succ nd)
  exact ⟨(same.dvd_iff first).mpr at_y.1, fun e => at_y.2.1 ((same.dvd_iff next).mp e),
    fun dv => (read_count hp same (Nat.lt_pow_succ_log_self hp.one_lt k)).trans (at_y.2.2 dv)⟩

theorem positive_window (k : ℕ) : 0<window k := by
  exact prod_pos fun _ mem => Nat.pow_pos (Nat.prime_of_mem_primeFactors mem).pos

theorem at_every_prime (hd : d∣fee k) :
    ∃ z, ∀ N, N ≡ z [MOD window k] → ∀ p∈(fee k).primeFactors, Shows N k d p := by
  classical
  have loc : ∀ p∈(fee k).primeFactors, ∃ y, Shows y k d p :=
    fun p mem => local_start hd (Nat.prime_of_mem_primeFactors mem)
  let take := fun p => if mem : p∈(fee k).primeFactors then (loc p mem).choose else 0
  have follows : ∀ p∈(fee k).primeFactors, Shows (take p) k d p := by
    intro p mem
    rw [show take p=(loc p mem).choose by simp only [take,dite_eq_left mem]]
    exact (loc p mem).choose_spec
  have nz : ∀ p∈(fee k).primeFactors, cadence k p≠0 :=
    fun _ mem => (Nat.pow_pos (Nat.prime_of_mem_primeFactors mem).pos).ne'
  have pairs : ((fee k).primeFactors : Set ℕ).Pairwise (Function.onFun Nat.Coprime (cadence k)) := by
    intro p hp q hq ne
    exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr ne).pow _ _
  let z := Nat.chineseRemainderOfFinset take (cadence k) (fee k).primeFactors nz pairs
  refine ⟨z.val,?_⟩
  intro N copy p mem
  exact local_copy hd (Nat.prime_of_mem_primeFactors mem)
    ((copy.of_dvd (dvd_prod_of_mem (cadence k) mem)).trans (z.property p mem)) (follows p mem)

end Window.Inside
