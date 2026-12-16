import All1274

/-! Lower certificates apply to arbitrary natural labels. If several
panels avoid all the base labels, one remaining label would have to
divide the gcd of all these panel gcds. -/
namespace PrimeWorkshop.Second
open Finset Growth

abbrev Pack := Finset ℕ
abbrev Checks := List (List ℕ)

def blind (k : ℕ) (R : Checks) (base : Pack) :=
  R ≠ [] ∧ ∀ I ∈ R, legal 1274 k I ∧ panel 1274 I ≠ 1 ∧
    ∀ p ∈ base, ¬p ∣ panel 1274 I

def combined (R : Checks) := FourColumns.joint 0 (R.map (panel 1274))

variable {k : ℕ} {D F B : Pack} {R : Checks}

theorem force {W : List Witness} (ok : serves 1274 k D)
    (cert : ∀ w ∈ W, genuine 1274 k w)
    (every : ∀ p ∈ F, ∃ w ∈ W, w.2 = [p]) : F ⊆ D := by
  intro p hp
  obtain ⟨w,hw,e⟩ := every p hp
  obtain ⟨q,hq,m⟩ := necessary ok cert w hw
  rw [e,List.mem_singleton] at hq
  exact hq ▸ m

theorem outside (ok : serves 1274 k D) (h : blind k R B)
    {I : List ℕ} (hi : I ∈ R) : ∃ p ∈ D \ B, p.Prime ∧ p ∣ panel 1274 I := by
  obtain ⟨legalI,bad,out⟩ := h.2 I hi
  obtain ⟨p,hp,pr,dv⟩ := ok I legalI bad
  exact ⟨p,mem_sdiff.mpr ⟨hp,fun g => out p g dv⟩,pr,dv⟩

theorem at_least_one (ok : serves 1274 k D) (h : blind k R B) :
    1 ≤ (D \ B).card := by
  obtain ⟨I,hi⟩ := List.exists_mem_of_ne_nil R h.1
  obtain ⟨p,hp,_⟩ := outside ok h hi
  exact card_pos.mpr ⟨p,hp⟩

theorem single (ok : serves 1274 k D) (h : blind k R B) (cost : (D \ B).card ≤ 1) :
    ∃ p ∈ D, p.Prime ∧ p ∣ combined R := by
  obtain ⟨I,hi⟩ := List.exists_mem_of_ne_nil R h.1
  obtain ⟨p,hp,pr,_⟩ := outside ok h hi
  refine ⟨p,(mem_sdiff.mp hp).1,pr,(FourColumns.divisor ..).mpr ⟨Nat.dvd_zero _,?_⟩⟩
  intro v hv
  obtain ⟨J,hj,rfl⟩ := List.mem_map.mp hv
  obtain ⟨q,hq,_,dv⟩ := outside ok h hj
  rwa [card_le_one_iff.mp cost hp hq]

theorem two (ok : serves 1274 k D) (h : blind k R B) (unit : combined R = 1) :
    2 ≤ (D \ B).card := by
  by_contra! low
  obtain ⟨p,_,pr,d⟩ := single ok h (by omega)
  exact pr.not_dvd_one (unit ▸ d)

theorem early (ok : serves 1274 k D) (h : blind k R F) (sub : F ⊆ D)
    {options : Pack} (valid : PrimeRoutes.valid options)
    (eq : combined R = PrimeRoutes.code options) :
    F.card+1 ≤ D.card ∧ (D.card = F.card+1 → ∃ p ∈ options, p ∈ D) := by
  have bill := card_sdiff_add_card_eq_card sub
  have := at_least_one ok h
  refine ⟨by omega,fun low => ?_⟩
  obtain ⟨p,hp,pr,d⟩ := single ok h (by omega)
  rw [eq] at d
  exact ⟨p,(PrimeRoutes.named valid pr).mp d,hp⟩

/-- Two further labels are needed outside the forced set and all
the forbidden earlier options. At minimum no forbidden label can fit. -/
theorem late (ok : serves 1274 k D) (h : blind k R (F ∪ B)) (sub : F ⊆ D)
    (apart : Disjoint F B) (unit : combined R = 1) :
    F.card+2 ≤ D.card ∧ (D.card = F.card+2 → Disjoint D B) := by
  have need := two ok h unit
  have cost := card_sdiff_add_card_inter D (F ∪ B)
  have inc : F ⊆ D ∩ (F ∪ B) := subset_inter sub subset_union_left
  have low := card_le_card inc
  refine ⟨by omega,fun eq => ?_⟩
  have same := eq_of_subset_of_card_le inc (by omega)
  apply disjoint_left.mpr
  intro i hi hb
  have m : i ∈ D ∩ (F ∪ B) := mem_inter.mpr ⟨hi,mem_union_right _ hb⟩
  exact disjoint_left.mp apart (same.symm ▸ m) hb

#print axioms single
#print axioms early
#print axioms late

end PrimeWorkshop.Second
