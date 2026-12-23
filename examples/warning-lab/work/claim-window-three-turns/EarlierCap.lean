import Bounded
/- The prefix through factor 67 from Window.Prefix.StartingPoint, here with each bound rechecked at 9857. -/
noncomputable section
namespace Window.Three
open Window.K Window.Warning Window.Exponents Finset

open Window.Prefix Window.Hundred
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 32768

set_option exponentiation.threshold 1000000

theorem start : Forces 9857 720720 := by
  intro n b pass
  have cap : within 9857 set0 = true := by decide +kernel
  have loops : aligned 720720 set0 = true := by decide +kernel
  have size : set0.all (fun g => decide (0<g.d))=true := by decide +kernel
  have endOfStack : stackBits 720720 set0=wanted := by decide +kernel
  rw [←bit_equiv,←endOfStack]
  exact light (measured safeSet0 cap loops pass) (Nat.mod_lt _ (by decide)) size

theorem lower1 : Forces 9857 1441440 :=
  via start (meter_step (f:=2) (by decide) (by decide) (by decide) safeSet1
    (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem lower2 : Forces 9857 4324320 :=
  via lower1 (meter_step (f:=3) (by decide) (by decide) (by decide) safeSet2
    (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem lower3 : Forces 9857 21621600 :=
  via lower2 (meter_step (f:=5) (by decide) (by decide) (by decide) safeSet3
    (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem lower4 : Forces 9857 367567200 :=
  via lower3 (meter_step (f:=17) (by decide) (by decide) (by decide) safeSet4
    (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem lower5 : Forces 9857 6983776800 :=
  via lower4 (meter_step (f:=19) (by decide) (by decide) (by decide) safeSet5
    (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem lower6 : Forces 9857 160626866400 :=
  via lower5 (meter_step (f:=23) (by decide) (by decide) (by decide) safeSet6
    (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem lower7 : Forces 9857 4658179125600 :=
  via lower6 (meter_step (f:=29) (by decide) (by decide) (by decide) safeSet7
    (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem lower8 : Forces 9857 144403552893600 :=
  via lower7 (meter_step (f:=31) (by decide) (by decide) (by decide) safeSet8
    (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem up1 : Forces 9857 5342931457063200 :=
  via lower8 (panel_step (f:=37) (by decide) (by decide) (by decide) set1
    (by decide +kernel) (by decide +kernel) paid1)

theorem up2 : Forces 9857 219060189739591200 :=
  via up1 (panel_step (f:=41) (by decide) (by decide) (by decide) set2
    (by decide +kernel) (by decide +kernel) paid2)

theorem up3 : Forces 9857 9419588158802421600 :=
  via up2 (panel_step (f:=43) (by decide) (by decide) (by decide) set3
    (by decide +kernel) (by decide +kernel) paid3)

theorem up4 : Forces 9857 442720643463713815200 :=
  via up3 (panel_step (f:=47) (by decide) (by decide) (by decide) set4
    (by decide +kernel) (by decide +kernel) paid4)

theorem up5 : Forces 9857 3099044504245996706400 :=
  via up4 (panel_step (f:=7) (by decide) (by decide) (by decide) set5
    (by decide +kernel) (by decide +kernel) paid5)

theorem up6 : Forces 9857 164249358725037825439200 :=
  via up5 (panel_step (f:=53) (by decide) (by decide) (by decide) set6
    (by decide +kernel) (by decide +kernel) paid6)

theorem up7 : Forces 9857 9690712164777231700912800 :=
  via up6 (panel_step (f:=59) (by decide) (by decide) (by decide) set7
    (by decide +kernel) (by decide +kernel) paid7)

theorem up8 : Forces 9857 591133442051411133755680800 :=
  via up7 (panel_step (f:=61) (by decide) (by decide) (by decide) set8
    (by decide +kernel) (by decide +kernel) paid8)

theorem up9 : Forces 9857 1182266884102822267511361600 :=
  via up8 (panel_step (f:=2) (by decide) (by decide) (by decide) set9
    (by decide +kernel) (by decide +kernel) paid9)

theorem up10 : Forces 9857 79211881234889091923261227200 :=
  via up9 (panel_step (f:=67) (by decide) (by decide) (by decide) set10
    (by decide +kernel) (by decide +kernel) paid10)

end Window.Three
