import Price
import Mathlib.Algebra.GCDMonoid.FinsetLemmas

/-! A family of permitted survivor sets need not arise from withdrawing
individual names. Pairwise overlap is the precise universal condition. -/
noncomputable section
namespace PrimeWorkshop.Common
open Finset CleanPeaches.Residue
variable {I : Type*} [DecidableEq I]

private theorem divisor {J : Type*} (items : Finset J) (m : J → ℕ)
    {p k : ℕ} (hp : p.Prime) (hk : 0 < k)
    (h : p^k ∣ items.lcm m) : ∃ i ∈ items, p^k ∣ m i := by
  by_cases zero : ∃ i∈items, m i=0
  · obtain ⟨i,hi,hz⟩ := zero
    exact ⟨i,hi,by rw [hz]; exact dvd_zero _⟩
  push Not at zero
  have nz : items.lcm m ≠ 0 := by
    have pos : 0 < items.prod m := Finset.prod_pos (fun j hj ↦ Nat.pos_of_ne_zero (zero j hj))
    exact (Nat.pos_of_dvd_of_pos (items.lcm_dvd_prod m) pos).ne'
  rw [hp.pow_dvd_iff_le_factorization nz, Finset.factorization_lcm zero] at h
  have lt : k-1 < items.sup (fun i ↦ (m i).factorization p) := by omega
  obtain ⟨i,hi,big⟩ := Finset.lt_sup_iff.mp lt
  exact ⟨i,hi,(hp.pow_dvd_iff_le_factorization (zero i hi)).mpr (by omega)⟩

def crosses (sets : Finset (Finset I)) :=
  ∀ t ∈ sets, ∀ u ∈ sets, (t ∩ u).Nonempty

def shared (v : I → ℕ) (sets : Finset (Finset I)) (z : ℕ) :=
  ∀ t ∈ sets, ∀ j∈t, z ≡ v j [MOD period v t]

theorem overlap_gives (v : I → ℕ) (sets : Finset (Finset I))
    (h : crosses sets) : ∃ z, shared v sets z := by
  induction sets using Finset.induction_on with
  | empty => exact ⟨0,by simp [shared]⟩
  | @insert t rest _ ih =>
    have it : t ∈ insert t rest := mem_insert_self _ _
    have up {u} (mem : u ∈ rest) : u ∈ insert t rest := mem_insert_of_mem mem
    obtain ⟨z,hz⟩ := ih (fun _ hu _ hw ↦ h _ (up hu) _ (up hw))
    obtain ⟨j,hj⟩ := h t it t it
    have jt := (mem_inter.mp hj).1
    let L := rest.lcm (period v)
    have compat : z ≡ v j [MOD Nat.gcd L (period v t)] := by
      rw [Nat.ModEq, ← gap_iff,Nat.dvd_iff_prime_pow_dvd_dvd]
      intro p k hp dv
      by_cases k0 : k=0
      · simp [k0]
      obtain ⟨u,hu,pow⟩ := divisor rest (period v) hp (Nat.pos_of_ne_zero k0)
        (dv.trans (Nat.gcd_dvd_left _ _))
      obtain ⟨i,hit⟩ := h u (up hu) t it
      obtain ⟨iu,it'⟩ := mem_inter.mp hit
      exact (gap_iff ..).mpr (((hz u hu i iu).of_dvd pow).trans
        ((same v t it' jt).of_dvd (dv.trans (Nat.gcd_dvd_right _ _))))
    obtain ⟨x,left,right⟩ := Nat.chineseRemainder' compat
    refine ⟨x,?_⟩
    intro u hu i hi
    rcases mem_insert.mp hu with rfl|inside
    · exact right.trans (same v _ jt hi)
    · exact (left.of_dvd (Finset.dvd_lcm inside)).trans (hz _ inside _ hi)

theorem shared_iff (sets : Finset (Finset I)) :
    (∀ v : I → ℕ, ∃ z, ∀ t ∈ sets,
      record v t = some (make (period v t) z)) ↔ crosses sets := by
  constructor
  · intro use t ht u hu
    by_contra empty
    let v : I → ℕ := fun i ↦ if i∈t then 0 else 1
    obtain ⟨z,hz⟩ := use v
    have a := (all_at v t 2 0).mpr (fun i hi ↦ by simp [v,hi])
    have b := (all_at v u 2 1).mpr (fun i hi ↦ by
      have out : i ∉ t := fun hi' ↦ empty ⟨i,mem_inter.mpr ⟨hi',hi⟩⟩
      simp [v,out])
    rw [hz t ht, meaning] at a
    rw [hz u hu, meaning] at b
    exact (by decide : (0:ℕ) ≠ 1) (a.2.symm.trans b.2)
  · intro h v
    obtain ⟨z,ok⟩ := overlap_gives v sets h
    refine ⟨z,?_⟩
    intro t ht
    obtain ⟨j,hj⟩ := h t ht t ht
    have mem := (mem_inter.mp hj).1
    rw [from_member v t mem]
    exact congrArg some (Class.ext rfl (ok t ht j mem).symm)

def survivors (s : Finset I) (k : ℕ) :=
  s.powerset.filter fun t ↦ s.card ≤ t.card + k

theorem majority (s : Finset I) (k : ℕ) :
    (∀ v : I → ℕ, ∃ z, ∀ t ∈ survivors s k,
      record v t = some (make (period v t) z)) ↔ 2*k < s.card := by
  rw [shared_iff]
  have eligible (t : Finset I) : t ∈ survivors s k ↔ t ⊆ s ∧ s.card ≤ t.card+k := by
    simp [survivors]
  constructor
  · intro all
    by_contra! low
    obtain ⟨t,sub,size⟩ := Finset.exists_subset_card_eq
      (show min k s.card ≤ s.card from min_le_right _ _)
    have c := card_sdiff_of_subset sub
    have a := (eligible t).mpr ⟨sub,by omega⟩
    have b := (eligible (s \ t)).mpr ⟨sdiff_subset,by omega⟩
    obtain ⟨j,hj⟩ := all _ a _ b
    have d := mem_inter.mp hj
    exact (mem_sdiff.mp d.2).2 d.1
  · intro big t h u g
    obtain ⟨ts,ct⟩ := (eligible t).mp h
    obtain ⟨us,cu⟩ := (eligible u).mp g
    have le := card_le_card (union_subset ts us)
    have eq := card_union_add_card_inter t u
    exact card_pos.mp (by omega)

#print axioms majority
#print axioms overlap_gives
#print axioms shared_iff
end PrimeWorkshop.Common
