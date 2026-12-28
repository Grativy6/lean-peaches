import SunflowerGaps
open SunflowerGaps
namespace Seventy
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

def report : Field := [(-202,-67),(-236,-150),(-249,168),(-336,-208),(-145,-160),(-306,234),(-253,-241),(-175,220),(-551,-70),(-408,246),(-238,293),(-510,228),(-92,242),(-349,321),(14,85),(-177,-330),(34,-94),(47,-196),(79,158),(-645,-238),(-332,-426),(24,-288),(131,80),(-168,-434),(132,-186),(112,-289),(-546,-437),(-383,-513),(114,327),(-203,-533),(99,426),(-378,578),(-262,625),(325,16),(-238,-622),(-468,598),(292,242),(165,-458),(-349,661),(369,199),(385,-190),(-179,-721),(115,615),(367,307),(69,-650),(441,-100),(482,-180),(276,-586),(150,-711),(-6,-797),(569,34),(528,336),(-74,850),(356,615),(363,-621),(-71,-887),(239,-758),(623,-35),(647,88),(660,-118),(398,690),(635,-320)]

theorem size : lengthOf report = 62 := by rfl
theorem eligible : Admits (Lens 1000 300 0) report := by rfl
theorem none_on_axis : hits report (Seam 300 1) = 0 := by rfl
theorem in_lens : Only (Lens 1000 300 0) (Seam 300 0) report := by
  exact ⟨eligible,fun h => (by decide : false ≠ true) h⟩

theorem no_split_only : ∀ e l, ¬ Only (Seam 300 e) (Lens 1000 300 e) l := by
  intro e
  exact (no_split_only_law 1000 300 e).mpr (by unfold below plus; decide)

theorem too_early : ¬ ∃ p, yes (ClosedBy 100 30 72 p) := by
  exact fun h => (by decide : false ≠ true) ((pinch_law 100 30 72).mp h)

theorem exact_witness : Attains 0 report 2 := by
  refine ⟨83,-34,-28976,?_,?_⟩
  · unfold Proper deny eqZ; decide
  · rfl

theorem cell_witness : Attains 1 report 4 := by
  refine ⟨88,380,83452,?_,?_⟩
  · unfold Proper deny eqZ; decide
  · rfl

theorem exact_scan : yes (Scan 0 0 report) := by rfl

theorem cell_scan : yes (Scan 1 2 report) := by rfl

theorem exact_ceiling : Ceiling 0 report 2 := bound_law 0 0 report exact_scan
theorem cell_ceiling : Ceiling 1 report 4 := bound_law 1 2 report cell_scan

theorem exact_price (f : Nat) : CanExplain 0 report f ↔ 60 ≤ f := by
  have e := threshold_law 0 report 2 f exact_ceiling exact_witness
  change CanExplain 0 report f ↔ 62 ≤ 2 + f at e
  exact Iff.trans e (by omega)

theorem cell_price (f : Nat) : CanExplain 1 report f ↔ 58 ≤ f := by
  have e := threshold_law 1 report 4 f cell_ceiling cell_witness
  change CanExplain 1 report f ↔ 62 ≤ 4 + f at e
  exact Iff.trans e (by omega)

end Seventy
