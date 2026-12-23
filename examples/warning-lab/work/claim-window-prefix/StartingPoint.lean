import Bounded
noncomputable section
namespace Window.Prefix
open Window.K Window.Warning Window.Exponents Finset

open Window.Hundred
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 32768

set_option exponentiation.threshold 1000000

theorem start : Forces 12497 720720 := by
  intro n b pass
  have cap : within 12497 set0 = true := by decide +kernel
  have loops : aligned 720720 set0 = true := by decide +kernel
  have size : set0.all (fun g => decide (0<g.d))=true := by decide +kernel
  have endOfStack : stackBits 720720 set0=wanted := by decide +kernel
  rw [←bit_equiv,←endOfStack]
  exact light (measured safeSet0 cap loops pass) (Nat.mod_lt _ (by decide)) size

theorem lower1 : Forces 12497 1441440 :=
  via start (meter_step (f:=2) (by decide) (by decide) (by decide) safeSet1
    (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem lower2 : Forces 12497 4324320 :=
  via lower1 (meter_step (f:=3) (by decide) (by decide) (by decide) safeSet2
    (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem lower3 : Forces 12497 21621600 :=
  via lower2 (meter_step (f:=5) (by decide) (by decide) (by decide) safeSet3
    (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem lower4 : Forces 12497 367567200 :=
  via lower3 (meter_step (f:=17) (by decide) (by decide) (by decide) safeSet4
    (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem lower5 : Forces 12497 6983776800 :=
  via lower4 (meter_step (f:=19) (by decide) (by decide) (by decide) safeSet5
    (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem lower6 : Forces 12497 160626866400 :=
  via lower5 (meter_step (f:=23) (by decide) (by decide) (by decide) safeSet6
    (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem lower7 : Forces 12497 4658179125600 :=
  via lower6 (meter_step (f:=29) (by decide) (by decide) (by decide) safeSet7
    (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem lower8 : Forces 12497 144403552893600 :=
  via lower7 (meter_step (f:=31) (by decide) (by decide) (by decide) safeSet8
    (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem up1 : Forces 12497 5342931457063200 :=
  via lower8 (panel_step (f:=37) (by decide) (by decide) (by decide) set1
    (by decide +kernel) (by decide +kernel) paid1)

theorem up2 : Forces 12497 219060189739591200 :=
  via up1 (panel_step (f:=41) (by decide) (by decide) (by decide) set2
    (by decide +kernel) (by decide +kernel) paid2)

theorem up3 : Forces 12497 9419588158802421600 :=
  via up2 (panel_step (f:=43) (by decide) (by decide) (by decide) set3
    (by decide +kernel) (by decide +kernel) paid3)

theorem up4 : Forces 12497 442720643463713815200 :=
  via up3 (panel_step (f:=47) (by decide) (by decide) (by decide) set4
    (by decide +kernel) (by decide +kernel) paid4)

theorem up5 : Forces 12497 3099044504245996706400 :=
  via up4 (panel_step (f:=7) (by decide) (by decide) (by decide) set5
    (by decide +kernel) (by decide +kernel) paid5)

theorem up6 : Forces 12497 164249358725037825439200 :=
  via up5 (panel_step (f:=53) (by decide) (by decide) (by decide) set6
    (by decide +kernel) (by decide +kernel) paid6)

theorem up7 : Forces 12497 9690712164777231700912800 :=
  via up6 (panel_step (f:=59) (by decide) (by decide) (by decide) set7
    (by decide +kernel) (by decide +kernel) paid7)

theorem up8 : Forces 12497 591133442051411133755680800 :=
  via up7 (panel_step (f:=61) (by decide) (by decide) (by decide) set8
    (by decide +kernel) (by decide +kernel) paid8)

theorem up9 : Forces 12497 1182266884102822267511361600 :=
  via up8 (panel_step (f:=2) (by decide) (by decide) (by decide) set9
    (by decide +kernel) (by decide +kernel) paid9)

theorem up10 : Forces 12497 79211881234889091923261227200 :=
  via up9 (panel_step (f:=67) (by decide) (by decide) (by decide) set10
    (by decide +kernel) (by decide +kernel) paid10)

theorem up11 : Forces 12497 5624043567677125526551547131200 :=
  via up10 (panel_step (f:=71) (by decide) (by decide) (by decide) set11
    (by decide +kernel) (by decide +kernel) paid11)

theorem up12 : Forces 12497 410555180440430163438262940577600 :=
  via up11 (panel_step (f:=73) (by decide) (by decide) (by decide) set12
    (by decide +kernel) (by decide +kernel) paid12)

theorem up13 : Forces 12497 32433859254793982911622772305630400 :=
  via up12 (panel_step (f:=79) (by decide) (by decide) (by decide) set13
    (by decide +kernel) (by decide +kernel) paid13)

theorem up14 : Forces 12497 97301577764381948734868316916891200 :=
  via up13 (panel_step (f:=3) (by decide) (by decide) (by decide) set14
    (by decide +kernel) (by decide +kernel) paid14)

theorem up15 : Forces 12497 8076030954443701744994070304101969600 :=
  via up14 (panel_step (f:=83) (by decide) (by decide) (by decide) set15
    (by decide +kernel) (by decide +kernel) paid15)

theorem up16 : Forces 12497 718766754945489455304472257065075294400 :=
  via up15 (panel_step (f:=89) (by decide) (by decide) (by decide) set16
    (by decide +kernel) (by decide +kernel) paid16)

def base96 : ℕ := 718766754945489455304472257065075294400

theorem upto96 : Nat.lcmUpto 96=base96 := by decide +kernel

theorem at96 : Forces 12497 base96 := up16

end Window.Prefix
