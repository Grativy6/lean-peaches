import DeepEndings
namespace Window.Growing
open Window.Meters
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 5400

def missesA : List ℕ := [3,4,10,11,34,48,109,114,129]

theorem restA : attempts three 4199 131 (witnessesA ++ [461878784403178460795100058428443542752030202671849348]) missesA=true := by
  decide +kernel

theorem skipA4 (n : ℕ) : ¬Echo 24 (2^4*three) (131-4) n 4199 :=
  impossible (u:=562875865899008) (v:=143533345804246785) (first:=startA) (last:=456109440139776983982819606538734847109541374767301522)
    three_odd (by decide) old_places level4 (by unfold Weights;decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) n

theorem skipA10 (n : ℕ) : ¬Echo 24 (2^10*three) (131-10) n 4199 :=
  impossible (u:=4611641969310564352) (v:=4610516217578766337) (first:=startA) (last:=456109440139776983982819606538734847120536271649786374)
    three_odd (by decide) old_places level10 (by unfold Weights;decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) n

theorem skipA11 (n : ℕ) : ¬Echo 24 (2^11*three) (131-11) n 4199 :=
  impossible (u:=4611641969310564352) (v:=13832674404468097025) (first:=startA) (last:=456109440139776983982819606538734847125529689562513457)
    three_odd (by decide) old_places level11 (by unfold Weights;decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) n

theorem skipA34 (n : ℕ) : ¬Echo 24 (2^34*three) (131-34) n 4199 :=
  impossible (u:=51410732967461173539635200) (v:=103311406920149495508369409) (first:=startA) (last:=456109440139776983982819606538929088317383210524737560)
    three_odd (by decide) old_places level34 (by unfold Weights;decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) n

theorem skipA48 (n : ℕ) : ¬Echo 24 (2^48*three) (131-48) n 4199 :=
  impossible (u:=421359797646931312991256182784) (v:=2113607742271681888691251314689) (first:=startA) (last:=456109440139776983982819609791313720106587413995096072)
    three_odd (by decide) old_places level48 (by unfold Weights;decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) n

theorem skipA109 (n : ℕ) : ¬Echo 24 (2^109*three) (131-109) n 4199 :=
  impossible (u:=172219691679309785309368952218576314258918735872) (v:=5673017488825660126562274211844228135393502953473) (first:=startA) (last:=456109449034175448656172945409578658179109690621009929)
    three_odd (by decide) old_places level109 (by unfold Weights;decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) n

theorem skipA114 (n : ℕ) : ¬Echo 24 (2^114*three) (131-114) n 4199 :=
  impossible (u:=117076963301778708022742232233474665307307352522752) (v:=69970626474380329157150349016535077081570141536257) (first:=startA) (last:=456109589979322767660884315666296009377862966450620424)
    three_odd (by decide) old_places level114 (by unfold Weights;decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) n

theorem skipA129 (n : ℕ) : ¬Echo 24 (2^129*three) (131-129) n 4199 :=
  impossible (u:=4534337700727172998985798804313719639914086640836935680) (v:=1594837721058006331324921298086599598684651084488638465) (first:=startA) (last:=461878784403178460795100058428443542752030202671849348)
    three_odd (by decide) old_places level129 (by unfold Weights;decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) n

theorem everyA (d : ℕ) (le : d≤131) :
    (∃ n, Echo 24 (2^d*three) (131-d) n 4199) ↔ d∉missesA := by
  apply verified (by decide) restA _ d le
  intro i mem
  simp only [missesA,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fail_old
  · exact skipA4
  · exact skipA10
  · exact skipA11
  · exact skipA34
  · exact skipA48
  · exact skipA109
  · exact skipA114
  · exact skipA129

end Window.Growing
