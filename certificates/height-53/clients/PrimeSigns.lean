import clients.RankPower

/-! Only prime labels carry independent signs. Every squarefree
label receives their product. The all-negative choice is Möbius. -/
namespace CleanPeaches.PrimeSigns
open Finset ParityGraph ArithmeticFunction

def primes (H : ℕ) := (labels H).filter Nat.Prime
def masks (H : ℕ) := (primes H).powerset
def active (H : ℕ) := (labels H).filter Squarefree

def value (S : Finset ℕ) (d : ℕ) : ℤ := ∏ p ∈ d.primeFactors, sign S p
def weight (S : Finset ℕ) (d : ℕ) : ℤ := if Squarefree d then value S d else 0

def edge (S : Finset ℕ) (e : Edge) := value S e.1 * value S e.2
def imbalance (G : Finset Edge) (S : Finset ℕ) := ∑ e ∈ G, edge S e

def energy (H : ℕ) (S : Finset ℕ) :=
  ∑ t ∈ range H, (imbalance (graphs H t) S).natAbs^2

def score (H : ℕ) := ParityGraph.energy H (actual H)

def upper (H : ℕ) := (masks H).filter (fun S ↦ score H ≤ energy H S)
def count (H : ℕ) := (upper H).card

theorem size (H : ℕ) : (masks H).card = 2^(primes H).card := card_powerset _

theorem contained {d H : ℕ} (le : d ≤ H) : d.primeFactors ⊆ primes H := by
  intro p hp
  obtain ⟨pr,dvd,nz⟩ := Nat.mem_primeFactors.mp hp
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨pr.pos,(Nat.le_of_dvd (Nat.pos_of_ne_zero nz) dvd).trans le⟩,pr⟩

theorem magnitude (S : Finset ℕ) (n : ℕ) : |value S n| = 1 := by
  rw [value,abs_prod]
  apply prod_eq_one
  intro p _
  unfold sign
  split <;> norm_num

theorem same_mask (S : Finset ℕ) (d : ℕ) : |weight S d| = |moebius d| := by
  rw [weight,abs_moebius]
  split
  · exact magnitude S d
  · exact abs_zero

theorem prime_sign (S : Finset ℕ) {p : ℕ} (prime : Nat.Prime p) :
    weight S p = sign S p := by
  rw [weight,ite_eq_left prime.squarefree,value,prime.primeFactors,prod_singleton]

theorem mult (S : Finset ℕ) {a b : ℕ} (cop : a.Coprime b) :
    weight S (a*b) = weight S a * weight S b := by
  by_cases sf : Squarefree (a*b)
  · have pa := sf.squarefree_of_dvd (dvd_mul_right a b)
    have pb := sf.squarefree_of_dvd (dvd_mul_left b a)
    have dis : Disjoint a.primeFactors b.primeFactors := by
      apply disjoint_left.mpr
      intro p hp kp
      obtain ⟨pr,da,_⟩ := Nat.mem_primeFactors.mp hp
      exact pr.not_dvd_one (cop.gcd_eq_one ▸ Nat.dvd_gcd da (Nat.mem_primeFactors.mp kp).2.1)
    rw [weight,weight,weight,ite_eq_left sf,ite_eq_left pa,ite_eq_left pb,value,value,value,
      Nat.primeFactors_mul pa.ne_zero pb.ne_zero,prod_union dis]
  rw [weight,ite_eq_right sf]
  have z := congrArg (fun t : ℤ ↦ |t|) (isMultiplicative_moebius.map_mul_of_coprime cop)
  rw [moebius_eq_zero_of_not_squarefree sf,abs_zero,abs_mul,← same_mask S,← same_mask S,
    ← abs_mul] at z
  exact (abs_eq_zero.mp z.symm).symm

theorem realized {H d : ℕ} (le : d ≤ H) : weight (primes H) d = moebius d := by
  unfold weight
  split
  · rename_i sf
    rw [moebius_apply_of_squarefree sf,← (cardDistinctFactors_eq_cardFactors_iff_squarefree
      sf.ne_zero).mpr sf,cardDistinctFactors_eq_card_primeFactors,value]
    exact (prod_congr rfl (fun p hp ↦ show sign (primes H) p = -1 by
      rw [sign,ite_eq_left (contained le hp)])).trans (prod_const _)
  · exact (moebius_eq_zero_of_not_squarefree (by assumption)).symm

theorem active_edge {H n : ℕ} {e : Edge} (h : e ∈ edges H n) :
    e.1 ∈ active H ∧ e.2 ∈ active H := by
  obtain ⟨mem,_,p,q,_⟩ := mem_filter.mp h
  exact ⟨mem_filter.mpr ⟨(mem_product.mp mem).1,moebius_ne_zero_iff_squarefree.mp p⟩,
    mem_filter.mpr ⟨(mem_product.mp mem).2,moebius_ne_zero_iff_squarefree.mp q⟩⟩

theorem same {H n : ℕ} : imbalance (edges H n) (primes H) =
    ParityGraph.imbalance (edges H n) (actual H) := by
  have agree {d : ℕ} (h : d ∈ active H) : value (primes H) d = sign (actual H) d := by
    obtain ⟨hd,sf⟩ := mem_filter.mp h
    have eq := realized (mem_Ioc.mp hd).2
    rw [weight,ite_eq_left sf] at eq
    exact eq.trans (actual_sign hd (moebius_ne_zero_iff_squarefree.mpr sf)).symm
  apply sum_congr rfl
  intro e he
  obtain ⟨a,b⟩ := active_edge he
  exact congrArg₂ (· * ·) (agree a) (agree b)

theorem actual_energy (H : ℕ) : energy H (primes H) = score H := by
  simp only [energy,score,ParityGraph.energy,graphs,same]

end CleanPeaches.PrimeSigns
