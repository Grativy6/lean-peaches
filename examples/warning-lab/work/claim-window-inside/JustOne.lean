import TwoTables
import Names
noncomputable section
namespace Window.Inside
open Window.K Window.Warning Finset

variable {n k d c j N p a b i y t h r m : ℕ}

def PrimeHit (n : ℕ) := 16<n ∧ ∃ b : ℕ, b.Prime ∧ ways n 16=2^b

theorem no_halfway (prime : b.Prime) (eq : ways n 16=2^b) : n≠33 := by
  intro e
  have same : ways 33 16=2^32 := (odd_half 16).1
  rw [e,same] at eq
  have a := (Nat.pow_right_injective (by decide : 1<2)) eq
  exact (by decide : ¬ Nat.Prime 32) (a.symm ▸ prime)

set_option exponentiation.threshold 1200000 in
theorem long_enough (hit : Extra n 16) (other : n≠33) (eq : ways n 16=2^b) :
    16775000≤b := by
  have high : 2^1048572≤n := le_of_not_gt fun lt => other ((Window.Samples.million_bits n lt).mp hit)
  have large := lower_half _ _ hit
  have close := Window.Difference.growth n 16 (by omega)
  have t := (Nat.pow_le_pow_left high 16).trans close
  rw [←pow_mul,eq,←pow_add] at t
  have r := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp t
  have small : Window.Difference.cost 16≤2152 := by decide
  omega

theorem primary (hit : Extra n 16) (prime : b.Prime) (eq : ways n 16=2^b) :
    Split n 16 b 1 2 :=
  forced prime (long_enough hit (no_halfway prime eq) eq) eq

theorem frame (odd : b%2=1) (s : Split n k b 1 2) :
    n%16=1 ∧ n * ((n+1)/2) ∣ 2^b-1 := by
  obtain ⟨x,dv,e⟩ := s.low
  rw [one_mul] at e
  subst x
  obtain ⟨y,hy,f⟩ := s.high
  have u := divisor_eight odd dv
  have v := divisor_eight odd hy
  have co : Nat.Coprime n (n+1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  have smaller : Nat.Coprime n y := co.of_dvd_right (dvd_of_mul_left_eq _ f)
  rw [show (n+1)/2=y by omega]
  exact ⟨by omega, smaller.mul_dvd_of_dvd_of_dvd dv hy⟩

theorem attributes (more : 16<n) (prime : b.Prime) (eq : ways n 16=2^b) :
    n%16=1 ∧ n ≡ 1 [MOD b] ∧ n * ((n+1)/2) ∣ 2^b-1 ∧
    2^36 ∣ n-33 ∧ ¬2^37 ∣ n-33 := by
  have hit : Extra n 16 := (power_iff ..).mpr ⟨more,b,eq⟩
  have s := primary hit prime eq
  have off := no_halfway prime eq
  have odd := prime.eq_two_or_odd.resolve_left (by
    have := long_enough hit off eq;omega)
  obtain ⟨a,u⟩ := frame odd s
  have later : 33<n := by have := lower_half _ _ hit;omega
  exact ⟨a,small_anchor (by_itself prime) s.low,u,Lift.same_halfway_branch 4 n later a hit⟩

theorem one_slot (h1 : PrimeHit n) (h2 : PrimeHit y) : n=y := by
  obtain ⟨ln,b,p,e⟩ := h1
  obtain ⟨ly,d,q,f⟩ := h2
  exact Window.Slots.low_four _ _ ((power_iff ..).mpr ⟨ln,b,e⟩)
    ((power_iff ..).mpr ⟨ly,d,f⟩) (no_halfway p e) (no_halfway q f)
    ((attributes ln p e).1.trans (attributes ly q f).1.symm)

theorem at_most_one : Set.Subsingleton
    {n : ℕ | 16<n ∧ ∃ b : ℕ, b.Prime ∧ (∑ i∈range 17,n.choose i) = 2^b} := by
  have to_h {x : ℕ} (e : 16<x ∧ ∃ b : ℕ, b.Prime ∧ (∑ i∈range 17,x.choose i)=2^b) :
      PrimeHit x := by
    rw [PrimeHit,Window.Center.standard_count]
    exact e
  exact fun _ a _ b => one_slot (to_h a) (to_h b)

theorem same_low (h1 : PrimeHit n) (h2 : Extra y 16) (off : y≠33) (same : y%16=1) :
    n=y := by
  obtain ⟨ln,b,p,e⟩ := h1
  exact Window.Slots.low_four _ _ ((power_iff ..).mpr ⟨ln,b,e⟩) h2 (no_halfway p e) off
    ((attributes ln p e).1.trans same.symm)

theorem composite (hit : Extra n 16) (eq : ways n 16=2^b) (wrong : n%16≠1) :
    1<b ∧ ¬b.Prime := by
  have more := (power_iff ..).mp hit
  have div := halfway_divides _ _ hit
  rw [eq] at div
  have h := (Nat.pow_dvd_pow_iff_le_right (by decide : 1<2)).mp div
  exact ⟨by omega,fun p => wrong (attributes more.1 p eq).1⟩

end Window.Inside
