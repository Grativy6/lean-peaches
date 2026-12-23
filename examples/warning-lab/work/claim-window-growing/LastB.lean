import DeepEndings
namespace Window.Growing
open Window.Meters
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 5400

def missesB : List ℕ := [0,11,15,79,82]

theorem restB : attempts three 4200 129 (witnessesB ++ [480186641018481739764690181858641331619080821194883092]) missesB=true := by
  decide +kernel

theorem skipB11 (n : ℕ) : ¬Echo 24 (2^11*three) (129-11) n 4200 :=
  impossible (u:=4611641969310564352) (v:=13832674404468097025) (first:=startB) (last:=469474466890083391137189265517930803607154106367903752)
    three_odd (by decide) new_places level11 (by unfold Weights;decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) n

theorem skipB15 (n : ℕ) : ¬Echo 24 (2^15*three) (129-15) n 4200 :=
  impossible (u:=78388907464425209856) (v:=216720154516033372161) (first:=startB) (last:=469474466890083391137189265517930804619562365656498194)
    three_odd (by decide) new_places level15 (by unfold Weights;decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) n

theorem skipB79 (n : ℕ) : ¬Echo 24 (2^79*three) (129-79) n 4200 :=
  impossible (u:=766285715326575851327822917603606659072) (v:=4677515624859433250122288020854914678785) (first:=startB) (last:=469474466890083411627874222996486271959446392355684401)
    three_odd (by decide) new_places level79 (by unfold Weights;decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) n

theorem skipB82 (n : ℕ) : ¬Echo 24 (2^82*three) (129-82) n 4200 :=
  impossible (u:=27985292416256621358578377609896213348352) (v:=15565118305231451453022509897771957354497) (first:=startB) (last:=469474466890083533566467308333367454347939972806344726)
    three_odd (by decide) new_places level82 (by unfold Weights;decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) n

theorem everyB (d : ℕ) (le : d≤129) :
    (∃ n, Echo 24 (2^d*three) (129-d) n 4200) ↔ d∉missesB := by
  apply verified (by decide) restB _ d le
  intro i mem
  simp only [missesB,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · exact fail_new
  · exact skipB11
  · exact skipB15
  · exact skipB79
  · exact skipB82

end Window.Growing
