import clients.PrimeMoment

/-! A surviving term uses each prime at least twice. The product of
all distinct primes in an m-letter term therefore has square at most H^m. -/
namespace CleanPeaches.PrimeSigns
open Finset

def words (H m : ℕ) := Fintype.piFinset (fun _ : Fin m ↦ active H)
def used {m : ℕ} (w : Fin m → ℕ) := univ.biUnion fun i ↦ (w i).primeFactors
def hits {m : ℕ} (w : Fin m → ℕ) (p : ℕ) :=
  ∑ i, if p ∈ (w i).primeFactors then 1 else 0
def radical {m : ℕ} (w : Fin m → ℕ) := ∏ p ∈ used w, p
def reading {m : ℕ} (w : Fin m → ℕ) (S : Finset ℕ) := ∏ i, value S (w i)

theorem occurs {m p : ℕ} {w : Fin m → ℕ} (h : p ∈ used w) : 0 < hits w p := by
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
  apply sum_pos' (fun _ _ ↦ Nat.zero_le _)
  exact ⟨i,mem_univ _,by simp [hi]⟩

theorem includes {m : ℕ} (w : Fin m → ℕ) (i : Fin m) : (w i).primeFactors ⊆ used w :=
  subset_biUnion_of_mem (fun j ↦ (w j).primeFactors) (mem_univ i)

theorem expand {M : Type*} [CommMonoid M] {m : ℕ} (w : Fin m → ℕ) (f : ℕ → M) :
    (∏ i, ∏ p ∈ (w i).primeFactors, f p) = ∏ p ∈ used w, (f p)^(hits w p) := by
  unfold hits
  simp only [← prod_pow_eq_pow_sum]
  rw [prod_comm (s:=used w)]
  apply prod_congr rfl
  intro i _
  simp only [pow_ite,pow_zero,pow_one]
  rw [prod_ite_mem,inter_eq_right.mpr (includes w i)]

theorem sub {H m : ℕ} {w : Fin m → ℕ} (hw : w ∈ words H m) : used w ⊆ primes H := by
  intro p hp
  obtain ⟨i,_,hit⟩ := mem_biUnion.mp hp
  have b := (mem_filter.mp (Fintype.mem_piFinset.mp hw i)).1
  exact contained (mem_Ioc.mp b).2 hit

theorem flip_once {m p : ℕ} {w : Fin m → ℕ} (hp : p ∈ used w) (one : hits w p = 1)
    (S : Finset ℕ) : reading w (ParityGraph.flip p S) = -reading w S := by
  unfold reading value
  rw [expand,expand,← mul_prod_erase _ _ hp,← mul_prod_erase _ (fun q ↦
    (ParityGraph.sign S q)^(hits w q)) hp,one,pow_one,pow_one,ParityGraph.flipped,
    ite_eq_left rfl,neg_mul]
  congr 2
  apply prod_congr rfl
  intro q hq
  rw [ParityGraph.flipped,ite_eq_right (mem_erase.mp hq).1]

theorem vanish {H m p : ℕ} {w : Fin m → ℕ} (hw : w ∈ words H m)
    (hp : p ∈ used w) (one : hits w p = 1) : (∑ S ∈ masks H, reading w S) = 0 := by
  have h := permute (sub hw hp) (reading w)
  simp only [flip_once hp one,sum_neg_distrib] at h
  omega

theorem factorization {H m : ℕ} {w : Fin m → ℕ} (hw : w ∈ words H m) :
    ∏ p ∈ used w, p^(hits w p) = ∏ i, w i := by
  rw [← expand w (fun p ↦ p)]
  exact prod_congr rfl fun i _ ↦ Nat.prod_primeFactors_of_squarefree
    (mem_filter.mp (Fintype.mem_piFinset.mp hw i)).2

theorem radical_factors {m : ℕ} (w : Fin m → ℕ) : (radical w).primeFactors = used w := by
  apply Nat.primeFactors_prod
  intro p hp
  obtain ⟨_,_,hit⟩ := mem_biUnion.mp hp
  exact (Nat.mem_primeFactors.mp hit).1

theorem radical_pos {m : ℕ} (w : Fin m → ℕ) : 0 < radical w := by
  apply prod_pos
  intro p hp
  obtain ⟨_,_,hit⟩ := mem_biUnion.mp hp
  exact (Nat.mem_primeFactors.mp hit).1.pos

theorem size_limit {H m : ℕ} {w : Fin m → ℕ} (hw : w ∈ words H m)
    (hz : (∑ S ∈ masks H, reading w S) ≠ 0) : (radical w)^2 ≤ H^m := by
  have le : ∏ i, w i ≤ H^m := by
    have h (i : Fin m) (_ : i ∈ univ) : w i ≤ H :=
      (mem_Ioc.mp (mem_filter.mp (Fintype.mem_piFinset.mp hw i)).1).2
    simpa only [prod_const,card_univ,Fintype.card_fin] using prod_le_prod h
  rw [←factorization hw] at le
  apply le_trans _ le
  rw [radical,←prod_pow]
  apply prod_le_prod
  intro p hp
  have h : 2 ≤ hits w p := by
    have pp := occurs hp
    have bad : hits w p ≠ 1 := fun one ↦ hz (vanish hw hp one)
    omega
  exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero (fun z ↦ by
    subst p;have := sub hw hp; simp [primes,ParityGraph.labels] at this)) h

end CleanPeaches.PrimeSigns
