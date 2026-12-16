import OneSwap

/-! Classify all minimum menus when the column can be seen.
No restriction to addresses at most 23 is imposed. -/
namespace PrimeWorkshop.Column
open Handle

def pattern (a z : ℕ) : Finset ℕ := {1,a,6,12,18,z}
def shape (a z : ℕ) := (a = 2 ∨ a = 3) ∧ 23 ≤ z ∧ z ≤ 28

def possibleMenu (L : Finset ℕ) := ∃ f dec, validPlan 23 f L dec

variable {L : Finset ℕ} {a z s i : ℕ}

theorem must_hit (ok : possibleMenu L) (pos : 0 < s) (cap : s ≤ 23) :
    ∃ i ∈ L, s ≤ i ∧ i ≤ limit s := by
  obtain ⟨f,d,h⟩ := ok
  have mem := (h _ ((tight_ask pos).le.trans cap) (tight_clear pos)).1
  rw [tight_ask] at mem
  refine ⟨f s,mem,required (dec:=d) pos ?_⟩
  intro x e pre
  rw [←e]
  exact (h x (e.le.trans cap) pre).2

theorem inside_limit (ok : possibleMenu L) (pos : 0 < s) (cap : s ≤ 19) :
    ∃ i ∈ L, s ≤ i ∧ i ≤ finiteLimit s := by
  rw [←small_limit cap]
  exact must_hit ok pos (by omega)

theorem form (small : L.card ≤ 6) (ok : possibleMenu L) :
    ∃ a z, shape a z ∧ L = pattern a z := by
  obtain ⟨i,hi,lo,up⟩ := inside_limit ok (by decide : 0 < 1) (by decide)
  rw [show finiteLimit 1 = 1 by decide +kernel] at up
  have one : 1 ∈ L := by rwa [show 1=i by omega]
  obtain ⟨a,ha,la,ua⟩ := inside_limit ok (by decide : 0 < 2) (by decide)
  obtain ⟨b,hb,lb,ub⟩ := inside_limit ok (by decide : 0 < 6) (by decide)
  obtain ⟨c,hc,lc,uc⟩ := inside_limit ok (by decide : 0 < 12) (by decide)
  obtain ⟨d,hd,ld,ud⟩ := inside_limit ok (by decide : 0 < 18) (by decide)
  obtain ⟨z,hz,lz,_⟩ := must_hit ok (by decide : 0 < 23) le_rfl
  rw [show finiteLimit 2 = 3 by decide +kernel] at ua
  rw [show finiteLimit 6 = 10 by decide +kernel] at ub
  rw [show finiteLimit 12 = 16 by decide +kernel] at uc
  rw [show finiteLimit 18 = 22 by decide +kernel] at ud
  have sub : ({1,a,b,c,d,z} : Finset ℕ) ⊆ L :=
    Finset.insert_subset one (Finset.insert_subset ha (Finset.insert_subset hb
      (Finset.insert_subset hc (Finset.insert_subset hd (Finset.singleton_subset_iff.mpr hz)))))
  have size : ({1,a,b,c,d,z} : Finset ℕ).card = 6 := by
    iterate 5 rw [Finset.card_insert_of_notMem (by simp;omega)]
    rw [Finset.card_singleton]
  have eq := (Finset.eq_of_subset_of_card_le sub (small.trans_eq size.symm)).symm
  have cover {t u : ℕ} (p : 0 < t) (q : t ≤ 19) (r : finiteLimit t = u) :
      ∃ j, (j = 1 ∨ j = a ∨ j = b ∨ j = c ∨ j = d ∨ j = z) ∧ t ≤ j ∧ j ≤ u := by
    obtain ⟨j,hj,h⟩ := inside_limit ok p q
    rw [r] at h
    exact ⟨j,by simpa only [eq,Finset.mem_insert,Finset.mem_singleton] using hj,h⟩
  obtain ⟨j,hj⟩ := cover (by decide : 0 < 4) (by decide) (by decide +kernel : finiteLimit 4 = 6)
  have eb : b=6 := by omega
  obtain ⟨k,hk⟩ := cover (by decide : 0 < 7) (by decide) (by decide +kernel : finiteLimit 7 = 12)
  have ec : c=12 := by omega
  obtain ⟨v,hv⟩ := cover (by decide : 0 < 13) (by decide) (by decide +kernel : finiteLimit 13 = 18)
  have ed : d=18 := by omega
  obtain ⟨w,hw⟩ := cover (by decide : 0 < 19) (by decide) (by decide +kernel : finiteLimit 19 = 28)
  exact ⟨a,z,⟨by omega,lz,by omega⟩,by rw [eq,eb,ec,ed];rfl⟩

end PrimeWorkshop.Column
