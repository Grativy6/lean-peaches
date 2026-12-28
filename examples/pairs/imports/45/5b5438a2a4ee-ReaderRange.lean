import BitDebts

namespace DivisorDesk
open Window.Exponents Window.Hundred Window.K

def steps : List ℕ :=
  [144403552893600,
   5342931457063200,
   219060189739591200,
   9419588158802421600,
   442720643463713815200,
   3099044504245996706400,
   164249358725037825439200,
   9690712164777231700912800,
   591133442051411133755680800,
   1182266884102822267511361600,
   79211881234889091923261227200,
   5624043567677125526551547131200,
   410555180440430163438262940577600,
   32433859254793982911622772305630400,
   97301577764381948734868316916891200,
   8076030954443701744994070304101969600,
   718766754945489455304472257065075294400,
   69720375229712477164533808935312303556800]

set_option maxHeartbeats 11000000
set_option maxRecDepth 18000

theorem late_check : ∀ i ∈ List.range 69,
    32 < Nat.lcmUpto (32+i) ∧ codeBase ∣ Nat.lcmUpto (32+i) ∧
      Nat.lcmUpto (32+i) ∈ steps := by decide +kernel

theorem early_check : ∀ i ∈ List.range 16,
    32 < Nat.lcmUpto (16+i) ∧ ¬ codeBase ∣ Nat.lcmUpto (16+i) := by decide +kernel

theorem staged (m : ℕ) (k : m∈steps) : Tight m := by
  simp only [steps,List.mem_cons,List.not_mem_nil,or_false] at k
  rcases k with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact stage8
  · exact reach1
  · exact reach2
  · exact reach3
  · exact reach4
  · exact reach5
  · exact reach6
  · exact reach7
  · exact reach8
  · exact reach9
  · exact reach10
  · exact reach11
  · exact reach12
  · exact reach13
  · exact reach14
  · exact reach15
  · exact reach16
  · exact reach17

theorem late {n : ℕ} (cap : 32≤n ∧ n≤100) : 32<Nat.lcmUpto n ∧
    codeBase ∣ Nat.lcmUpto n ∧ Tight (Nat.lcmUpto n) := by
  have chk := late_check (n-32) (List.mem_range.mpr (by omega))
  rw [Nat.add_sub_of_le cap.1] at chk
  exact ⟨chk.1,chk.2.1,staged _ chk.2.2⟩

theorem early {n : ℕ} (cap : 16≤n ∧ n<32) : 32<Nat.lcmUpto n ∧ ¬codeBase ∣ Nat.lcmUpto n := by
  have chk := early_check (n-16) (List.mem_range.mpr (by omega))
  rwa [Nat.add_sub_of_le cap.1] at chk

theorem interval {n : ℕ} (cap : 16≤n ∧ n≤100) (k : ℕ) :
    ((∃ T, valid (Nat.lcmUpto n) T ∧ depth T≤k) ↔ 32≤n ∧ 6≤k) ∧
    ((∃ xs, works (Nat.lcmUpto n) xs ∧ List.length xs≤k) ↔ 32≤n ∧ 11≤k) := by
  by_cases e : 32≤n
  · obtain ⟨big,pay,t⟩ := late ⟨e,cap.2⟩
    rw [cost_tree big t,cost_list big t]
    simp [e,pay]
  · obtain ⟨big,no⟩ := early ⟨cap.1,by omega⟩
    refine ⟨⟨?_,fun h => (e h.1).elim⟩,⟨?_,fun h => (e h.1).elim⟩⟩
    · rintro ⟨T,o,_⟩
      exact (no (necessary big (from_tree T o))).elim
    · rintro ⟨xs,o,_⟩
      exact (no (necessary big (from_list _ ((as_set _ _).mp o)))).elim

end DivisorDesk
