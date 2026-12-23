import DeepEndings
namespace Window.Growing
open Window.Meters
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 5400

def missesC : List ℕ := [92,94,95]

theorem restC : attempts four 4200 125 (witnessesC ++ [470391904870973509370303956445550566863181251101589521]) missesC=true := by
  decide +kernel

theorem skipC94 (n : ℕ) : ¬Echo 24 (2^94*four) (125-94) n 4200 :=
  impossible (u:=3113098444485826677340213219200746074394329088) (v:=2059993542655412563512986602510109914372767745) (first:=startB) (last:=469474466901194312604572475038386463102698066274680847)
    four_odd (by decide) add_places level94 (by unfold Weights;decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) n

theorem skipC95 (n : ℕ) : ¬Echo 24 (2^95*four) (125-95) n 4200 :=
  impossible (u:=3113098444485826677340213219200746074394329088) (v:=7233085529796651804366186424220965903139864577) (first:=startB) (last:=469474466909464713172438681525030864079521726478598154)
    four_odd (by decide) add_places level95 (by unfold Weights;decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) n

theorem everyC (d : ℕ) (le : d≤125) :
    (∃ n, Echo 24 (2^d*four) (125-d) n 4200) ↔ d∉missesC := by
  apply verified (by decide) restC _ d le
  intro i mem
  simp only [missesC,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact fail_four
  · exact skipC94
  · exact skipC95

end Window.Growing
