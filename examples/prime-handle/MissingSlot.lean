import Eleven

/-! Small certificates over unrestricted prime rosters. If a single
place must repair several misses, its prime divides their common gcd. -/
namespace PrimeWorkshop.Handle
open Frontier

def checks (n k : ℕ) (A : Roster) (R : List (List ℕ)) :=
  ∀ I ∈ R, Growth.legal n k I ∧ Growth.panel n I ≠ 1 ∧ ∀ p ∈ A, ¬p ∣ Growth.panel n I

def residual (n : ℕ) (R : List (List ℕ)) :=
  (R.map (Growth.panel n)).foldr Nat.gcd 0

variable {n k p : ℕ} {D A : Roster} {R : List (List ℕ)}

theorem panel_answer (ok : serves n k D) {I : List ℕ}
    (legal : Growth.legal n k I) (ne : Growth.panel n I ≠ 1) :
    ∃ q ∈ D, Nat.Prime q ∧ q ∣ Growth.panel n I := by
  rw [←actual] at ne ⊢
  exact ok _ legal ne

theorem fixed {I : List ℕ} (ok : serves n k D) (legal : Growth.legal n k I)
    (pp : p.Prime) (bad : Growth.panel n I ≠ 1) (source : Growth.panel n I ∣ p^2) :
    p ∈ D := by
  obtain ⟨q,mem,pr,d⟩ := panel_answer ok legal bad
  exact (pp.dvd_iff_eq pr.ne_one).mp (pr.dvd_of_dvd_pow (d.trans source)) ▸ mem

theorem join (n p : ℕ) (R : List (List ℕ)) :
    p ∣ residual n R ↔ ∀ I ∈ R, p ∣ Growth.panel n I := by
  induction R with
  | nil => simp [residual]
  | cons I R ih =>
    change p ∣ Nat.gcd (Growth.panel n I) (residual n R) ↔ _
    rw [Nat.dvd_gcd_iff,ih,List.forall_mem_cons]

theorem last_slot (ok : serves n k D) (known : A ⊆ D) (limit : D.card ≤ A.card+1)
    (has : R ≠ []) (miss : checks n k A R) :
    ∃ p ∉ A, Nat.Prime p ∧ D = insert p A ∧ p ∣ residual n R := by
  obtain ⟨I,hi⟩ := List.exists_mem_of_ne_nil _ has
  obtain ⟨p,mem,pr,d⟩ := panel_answer ok (miss I hi).1 (miss I hi).2.1
  have out : p ∉ A := fun h => (miss I hi).2.2 p h d
  have eq : D = insert p A :=
    (Finset.eq_of_subset_of_card_le (Finset.insert_subset mem known)
      (by rw [Finset.card_insert_of_notMem out];exact limit)).symm
  refine ⟨p,out,pr,eq,(join ..).mpr ?_⟩
  intro J hJ
  obtain ⟨q,hq,_,div⟩ := panel_answer ok (miss J hJ).1 (miss J hJ).2.1
  rw [eq,Finset.mem_insert] at hq
  exact (hq.resolve_right fun h => (miss J hJ).2.2 q h div) ▸ div

def forced (k : ℕ) (L : List (ℕ × List ℕ)) :=
  ∀ t ∈ L, t.1.Prime ∧ Growth.legal 4566 k t.2 ∧ Growth.panel 4566 t.2 ≠ 1 ∧
    Growth.panel 4566 t.2 ∣ t.1^2

theorem force {L : List (ℕ × List ℕ)} (ok : serves 4566 k D) (table : forced k L) :
    (L.map Prod.fst).toFinset ⊆ D := by
  intro p hp
  obtain ⟨t,mem,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
  obtain ⟨pr,legal,ne,le⟩ := table t mem
  exact fixed ok legal pr ne le

theorem reduce {j : ℕ} (le : k ≤ j) (ok : serves n j D) : serves n k D :=
  fun I h => ok I ⟨h.1.trans le,h.2⟩

end PrimeWorkshop.Handle
