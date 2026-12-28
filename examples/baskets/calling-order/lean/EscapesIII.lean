import ImageForm
import FourSigns
import ConicClock
import WallTimes
import TimeBoxes
import ClockFaces
import ThreeKnots
import FourY
import ThreeX
import Secants
import Parabola
import FewValues
import PickEvents
import BowForm
import Cap
import BandTable
import SwapY
import FourRivals
import TileChoice
import AllFour
import FineWindows
import OneAway
import Survival
import ExactCell
import FarSide
import Landmarks
import Layouts
import FieldTest
import EllipseTest
noncomputable section
namespace EscapesIII
open ClockAlgebra ClockRank Crossings ImageForm FourSigns ConicClock WallTimes TimeBoxes ClockFaces ThreeKnots FourY ThreeX Secants Parabola FewValues PickEvents BowForm Cap BandTable SwapY FourRivals TileChoice AllFour FineWindows OneAway Survival ExactCell FarSide Landmarks Layouts FieldTest EllipseTest
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192




theorem escape17_law : Defeat 1402 := by
  let p : Q := mkQ 3836646410092372655150523768344 110347482919105114038840259618629 (-61579157506047157160593621521)
  let q : Q := mkQ 37934907929312993186527555332625 45120369575522049362269353849168 (-73172384509826384825517438518)
  let d : Q := mkQ 100000000000000000000000000000000 (-174749201158760728094023547260) 77524141987462046865374084
  have ok : GoodOval p q d := by
    norm_num [GoodOval,Climb,z0,z1,z2,area,volume,inner3,perp,p,q,d,qa,qb,qc,mkQ]
  have values :
      Across p d 3 101147140894 ∧
      Across p d 7 282299118225 ∧
      Across p d 9 372845833787 ∧
      Across p d 11 463373043019 ∧
      Across p d 13 553880752719 ∧
      Across p d 17 734837700707 ∧
      Across p d 21 915716732076 ∧
      Across q d 9 156350375109 ∧
      Across q d 11 377639585578 ∧
      Across q d 13 598916371742 := by
    norm_num [Across,swing,leftEnd,rightEnd,p,q,d,val,mkQ,qa,qb,qc]
  obtain ⟨hX2,hX4,hX5,hX6,hX7,hX9,hX11,hY1,hY2,hY3⟩ := values
  apply rival_law 1402 p q d ok ⟨hY1,hY2,hY3⟩
  intro w input
  rcases input.2 with ⟨f,_⟩|⟨_,rfl⟩|⟨f,_⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨f,_⟩|⟨_,rfl⟩|⟨f,_⟩|⟨_,rfl⟩
  · exact (by decide : ¬Nat.testBit 1402 0 = true) f |>.elim
  · exact mimic_law _ _ _ _ _ sourceX2_law hX2
  · exact (by decide : ¬Nat.testBit 1402 2 = true) f |>.elim
  · exact mimic_law _ _ _ _ _ sourceX4_law hX4
  · exact mimic_law _ _ _ _ _ sourceX5_law hX5
  · exact mimic_law _ _ _ _ _ sourceX6_law hX6
  · exact mimic_law _ _ _ _ _ sourceX7_law hX7
  · exact (by decide : ¬Nat.testBit 1402 7 = true) f |>.elim
  · exact mimic_law _ _ _ _ _ sourceX9_law hX9
  · exact (by decide : ¬Nat.testBit 1402 9 = true) f |>.elim
  · exact mimic_law _ _ _ _ _ sourceX11_law hX11

theorem escape18_law : Defeat 255 := by
  let p : Q := mkQ 3836646410517225116239204364674 110346893877856813464716991426992 (-78520986076809578054630950562)
  let q : Q := mkQ 37934908190228703058840793070671 45114542679258815416319269457736 (-80094549243327420256401053475)
  let d : Q := mkQ 100000000000000000000000000000000 (-190102081677567878385797854062) 95798000606119166890701820
  have ok : GoodOval p q d := by
    norm_num [GoodOval,Climb,z0,z1,z2,area,volume,inner3,perp,p,q,d,qa,qb,qc,mkQ]
  have values :
      Across p d 1 10541865509 ∧
      Across p d 3 101147140894 ∧
      Across p d 5 191732889530 ∧
      Across p d 7 282299118225 ∧
      Across p d 9 372845833787 ∧
      Across p d 11 463373043019 ∧
      Across p d 13 553880752719 ∧
      Across p d 15 644368969685 ∧
      Across q d 9 156350375109 ∧
      Across q d 11 377639585578 ∧
      Across q d 13 598916371742 := by
    norm_num [Across,swing,leftEnd,rightEnd,p,q,d,val,mkQ,qa,qb,qc]
  obtain ⟨hX1,hX2,hX3,hX4,hX5,hX6,hX7,hX8,hY1,hY2,hY3⟩ := values
  apply rival_law 255 p q d ok ⟨hY1,hY2,hY3⟩
  intro w input
  rcases input.2 with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨f,_⟩|⟨f,_⟩|⟨f,_⟩
  · exact mimic_law _ _ _ _ _ sourceX1_law hX1
  · exact mimic_law _ _ _ _ _ sourceX2_law hX2
  · exact mimic_law _ _ _ _ _ sourceX3_law hX3
  · exact mimic_law _ _ _ _ _ sourceX4_law hX4
  · exact mimic_law _ _ _ _ _ sourceX5_law hX5
  · exact mimic_law _ _ _ _ _ sourceX6_law hX6
  · exact mimic_law _ _ _ _ _ sourceX7_law hX7
  · exact mimic_law _ _ _ _ _ sourceX8_law hX8
  · exact (by decide : ¬Nat.testBit 255 8 = true) f |>.elim
  · exact (by decide : ¬Nat.testBit 255 9 = true) f |>.elim
  · exact (by decide : ¬Nat.testBit 255 10 = true) f |>.elim

theorem escape19_law : Defeat 383 := by
  let p : Q := mkQ 3836646410466183201434577045849 110346894169446785499953959508370 (-78512636278534327364792620486)
  let q : Q := mkQ 37934908190019127020041453845220 45114545553622533073198274591746 (-80091140134100077136531190150)
  let d : Q := mkQ 100000000000000000000000000000000 (-190094510501951808970555110856) 95783926395494901536440817
  have ok : GoodOval p q d := by
    norm_num [GoodOval,Climb,z0,z1,z2,area,volume,inner3,perp,p,q,d,qa,qb,qc,mkQ]
  have values :
      Across p d 1 10541865509 ∧
      Across p d 3 101147140894 ∧
      Across p d 5 191732889530 ∧
      Across p d 7 282299118225 ∧
      Across p d 9 372845833787 ∧
      Across p d 11 463373043019 ∧
      Across p d 13 553880752719 ∧
      Across p d 17 734837700707 ∧
      Across q d 9 156350375109 ∧
      Across q d 11 377639585578 ∧
      Across q d 13 598916371742 := by
    norm_num [Across,swing,leftEnd,rightEnd,p,q,d,val,mkQ,qa,qb,qc]
  obtain ⟨hX1,hX2,hX3,hX4,hX5,hX6,hX7,hX9,hY1,hY2,hY3⟩ := values
  apply rival_law 383 p q d ok ⟨hY1,hY2,hY3⟩
  intro w input
  rcases input.2 with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨f,_⟩|⟨_,rfl⟩|⟨f,_⟩|⟨f,_⟩
  · exact mimic_law _ _ _ _ _ sourceX1_law hX1
  · exact mimic_law _ _ _ _ _ sourceX2_law hX2
  · exact mimic_law _ _ _ _ _ sourceX3_law hX3
  · exact mimic_law _ _ _ _ _ sourceX4_law hX4
  · exact mimic_law _ _ _ _ _ sourceX5_law hX5
  · exact mimic_law _ _ _ _ _ sourceX6_law hX6
  · exact mimic_law _ _ _ _ _ sourceX7_law hX7
  · exact (by decide : ¬Nat.testBit 383 7 = true) f |>.elim
  · exact mimic_law _ _ _ _ _ sourceX9_law hX9
  · exact (by decide : ¬Nat.testBit 383 9 = true) f |>.elim
  · exact (by decide : ¬Nat.testBit 383 10 = true) f |>.elim

theorem escape20_law : Defeat 639 := by
  let p : Q := mkQ 3836646410454517978055534025779 110347455516177030429484041778928 (-62367190567903860608165639525)
  let q : Q := mkQ 37934907941562089430722059865892 45120098538065784748354110118436 (-73494360542978905437549634811)
  let d : Q := mkQ 100000000000000000000000000000000 (-175463335572624474160791482729) 78381195715809628754729072
  have ok : GoodOval p q d := by
    norm_num [GoodOval,Climb,z0,z1,z2,area,volume,inner3,perp,p,q,d,qa,qb,qc,mkQ]
  have values :
      Across p d 1 10541865509 ∧
      Across p d 3 101147140894 ∧
      Across p d 5 191732889530 ∧
      Across p d 7 282299118225 ∧
      Across p d 9 372845833787 ∧
      Across p d 11 463373043019 ∧
      Across p d 13 553880752719 ∧
      Across p d 19 825286952576 ∧
      Across q d 9 156350375109 ∧
      Across q d 11 377639585578 ∧
      Across q d 13 598916371742 := by
    norm_num [Across,swing,leftEnd,rightEnd,p,q,d,val,mkQ,qa,qb,qc]
  obtain ⟨hX1,hX2,hX3,hX4,hX5,hX6,hX7,hX10,hY1,hY2,hY3⟩ := values
  apply rival_law 639 p q d ok ⟨hY1,hY2,hY3⟩
  intro w input
  rcases input.2 with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨f,_⟩|⟨f,_⟩|⟨_,rfl⟩|⟨f,_⟩
  · exact mimic_law _ _ _ _ _ sourceX1_law hX1
  · exact mimic_law _ _ _ _ _ sourceX2_law hX2
  · exact mimic_law _ _ _ _ _ sourceX3_law hX3
  · exact mimic_law _ _ _ _ _ sourceX4_law hX4
  · exact mimic_law _ _ _ _ _ sourceX5_law hX5
  · exact mimic_law _ _ _ _ _ sourceX6_law hX6
  · exact mimic_law _ _ _ _ _ sourceX7_law hX7
  · exact (by decide : ¬Nat.testBit 639 7 = true) f |>.elim
  · exact (by decide : ¬Nat.testBit 639 8 = true) f |>.elim
  · exact mimic_law _ _ _ _ _ sourceX10_law hX10
  · exact (by decide : ¬Nat.testBit 639 10 = true) f |>.elim

theorem escape21_law : Defeat 495 := by
  let p : Q := mkQ 3836646410452501945047131730186 110347537504166227468318101453961 (-60009056975973736390868938281)
  let q : Q := mkQ 37934907905271361657130705721200 45120909583058994758444781662564 (-72530863473923220540690880261)
  let d : Q := mkQ 100000000000000000000000000000000 (-173326369234381382932676298193) 75839292490686437123299864
  have ok : GoodOval p q d := by
    norm_num [GoodOval,Climb,z0,z1,z2,area,volume,inner3,perp,p,q,d,qa,qb,qc,mkQ]
  have values :
      Across p d 1 10541865509 ∧
      Across p d 3 101147140894 ∧
      Across p d 5 191732889530 ∧
      Across p d 7 282299118225 ∧
      Across p d 11 463373043019 ∧
      Across p d 13 553880752719 ∧
      Across p d 15 644368969685 ∧
      Across p d 17 734837700707 ∧
      Across q d 9 156350375109 ∧
      Across q d 11 377639585578 ∧
      Across q d 13 598916371742 := by
    norm_num [Across,swing,leftEnd,rightEnd,p,q,d,val,mkQ,qa,qb,qc]
  obtain ⟨hX1,hX2,hX3,hX4,hX6,hX7,hX8,hX9,hY1,hY2,hY3⟩ := values
  apply rival_law 495 p q d ok ⟨hY1,hY2,hY3⟩
  intro w input
  rcases input.2 with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨f,_⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨f,_⟩|⟨f,_⟩
  · exact mimic_law _ _ _ _ _ sourceX1_law hX1
  · exact mimic_law _ _ _ _ _ sourceX2_law hX2
  · exact mimic_law _ _ _ _ _ sourceX3_law hX3
  · exact mimic_law _ _ _ _ _ sourceX4_law hX4
  · exact (by decide : ¬Nat.testBit 495 4 = true) f |>.elim
  · exact mimic_law _ _ _ _ _ sourceX6_law hX6
  · exact mimic_law _ _ _ _ _ sourceX7_law hX7
  · exact mimic_law _ _ _ _ _ sourceX8_law hX8
  · exact mimic_law _ _ _ _ _ sourceX9_law hX9
  · exact (by decide : ¬Nat.testBit 495 9 = true) f |>.elim
  · exact (by decide : ¬Nat.testBit 495 10 = true) f |>.elim

theorem escape22_law : Defeat 879 := by
  let p : Q := mkQ 3836646410448245242014503629196 110347492521736032323804373428539 (-61302846149610695759627254177)
  let q : Q := mkQ 37934907925164951136200811853869 45120464604095831176426168759669 (-73059486288716268455270528797)
  let d : Q := mkQ 100000000000000000000000000000000 (-174498814005331326498937611785) 77232823812501864123975370
  have ok : GoodOval p q d := by
    norm_num [GoodOval,Climb,z0,z1,z2,area,volume,inner3,perp,p,q,d,qa,qb,qc,mkQ]
  have values :
      Across p d 1 10541865509 ∧
      Across p d 3 101147140894 ∧
      Across p d 5 191732889530 ∧
      Across p d 7 282299118225 ∧
      Across p d 11 463373043019 ∧
      Across p d 13 553880752719 ∧
      Across p d 17 734837700707 ∧
      Across p d 19 825286952576 ∧
      Across q d 9 156350375109 ∧
      Across q d 11 377639585578 ∧
      Across q d 13 598916371742 := by
    norm_num [Across,swing,leftEnd,rightEnd,p,q,d,val,mkQ,qa,qb,qc]
  obtain ⟨hX1,hX2,hX3,hX4,hX6,hX7,hX9,hX10,hY1,hY2,hY3⟩ := values
  apply rival_law 879 p q d ok ⟨hY1,hY2,hY3⟩
  intro w input
  rcases input.2 with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨f,_⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨f,_⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨f,_⟩
  · exact mimic_law _ _ _ _ _ sourceX1_law hX1
  · exact mimic_law _ _ _ _ _ sourceX2_law hX2
  · exact mimic_law _ _ _ _ _ sourceX3_law hX3
  · exact mimic_law _ _ _ _ _ sourceX4_law hX4
  · exact (by decide : ¬Nat.testBit 879 4 = true) f |>.elim
  · exact mimic_law _ _ _ _ _ sourceX6_law hX6
  · exact mimic_law _ _ _ _ _ sourceX7_law hX7
  · exact (by decide : ¬Nat.testBit 879 7 = true) f |>.elim
  · exact mimic_law _ _ _ _ _ sourceX9_law hX9
  · exact mimic_law _ _ _ _ _ sourceX10_law hX10
  · exact (by decide : ¬Nat.testBit 879 10 = true) f |>.elim

theorem escape23_law : Defeat 507 := by
  let p : Q := mkQ 3836646410446085053666328700217 110347272338028588107045540358285 (-67635786548115494399355679483)
  let q : Q := mkQ 37934908022602826758344679031719 45118286484852422853326407199161 (-75647028076058985797323252234)
  let d : Q := mkQ 100000000000000000000000000000000 (-180237790363349562339359766506) 84057818235681407681140242
  have ok : GoodOval p q d := by
    norm_num [GoodOval,Climb,z0,z1,z2,area,volume,inner3,perp,p,q,d,qa,qb,qc,mkQ]
  have values :
      Across p d 1 10541865509 ∧
      Across p d 3 101147140894 ∧
      Across p d 7 282299118225 ∧
      Across p d 9 372845833787 ∧
      Across p d 11 463373043019 ∧
      Across p d 13 553880752719 ∧
      Across p d 15 644368969685 ∧
      Across p d 17 734837700707 ∧
      Across q d 9 156350375109 ∧
      Across q d 11 377639585578 ∧
      Across q d 13 598916371742 := by
    norm_num [Across,swing,leftEnd,rightEnd,p,q,d,val,mkQ,qa,qb,qc]
  obtain ⟨hX1,hX2,hX4,hX5,hX6,hX7,hX8,hX9,hY1,hY2,hY3⟩ := values
  apply rival_law 507 p q d ok ⟨hY1,hY2,hY3⟩
  intro w input
  rcases input.2 with ⟨_,rfl⟩|⟨_,rfl⟩|⟨f,_⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨f,_⟩|⟨f,_⟩
  · exact mimic_law _ _ _ _ _ sourceX1_law hX1
  · exact mimic_law _ _ _ _ _ sourceX2_law hX2
  · exact (by decide : ¬Nat.testBit 507 2 = true) f |>.elim
  · exact mimic_law _ _ _ _ _ sourceX4_law hX4
  · exact mimic_law _ _ _ _ _ sourceX5_law hX5
  · exact mimic_law _ _ _ _ _ sourceX6_law hX6
  · exact mimic_law _ _ _ _ _ sourceX7_law hX7
  · exact mimic_law _ _ _ _ _ sourceX8_law hX8
  · exact mimic_law _ _ _ _ _ sourceX9_law hX9
  · exact (by decide : ¬Nat.testBit 507 9 = true) f |>.elim
  · exact (by decide : ¬Nat.testBit 507 10 = true) f |>.elim

theorem escape24_law : Defeat 891 := by
  let p : Q := mkQ 3836646410445845893274993322442 110347420439826919967174056613866 (-63376083754150291386271506917)
  let q : Q := mkQ 37934907957050191019914479719257 45119751545866602013174743105866 (-73906579467680926198801257453)
  let d : Q := mkQ 100000000000000000000000000000000 (-176377602391927883337293918171) 79466311449928120809823493
  have ok : GoodOval p q d := by
    norm_num [GoodOval,Climb,z0,z1,z2,area,volume,inner3,perp,p,q,d,qa,qb,qc,mkQ]
  have values :
      Across p d 1 10541865509 ∧
      Across p d 3 101147140894 ∧
      Across p d 7 282299118225 ∧
      Across p d 9 372845833787 ∧
      Across p d 11 463373043019 ∧
      Across p d 13 553880752719 ∧
      Across p d 17 734837700707 ∧
      Across p d 19 825286952576 ∧
      Across q d 9 156350375109 ∧
      Across q d 11 377639585578 ∧
      Across q d 13 598916371742 := by
    norm_num [Across,swing,leftEnd,rightEnd,p,q,d,val,mkQ,qa,qb,qc]
  obtain ⟨hX1,hX2,hX4,hX5,hX6,hX7,hX9,hX10,hY1,hY2,hY3⟩ := values
  apply rival_law 891 p q d ok ⟨hY1,hY2,hY3⟩
  intro w input
  rcases input.2 with ⟨_,rfl⟩|⟨_,rfl⟩|⟨f,_⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨f,_⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨f,_⟩
  · exact mimic_law _ _ _ _ _ sourceX1_law hX1
  · exact mimic_law _ _ _ _ _ sourceX2_law hX2
  · exact (by decide : ¬Nat.testBit 891 2 = true) f |>.elim
  · exact mimic_law _ _ _ _ _ sourceX4_law hX4
  · exact mimic_law _ _ _ _ _ sourceX5_law hX5
  · exact mimic_law _ _ _ _ _ sourceX6_law hX6
  · exact mimic_law _ _ _ _ _ sourceX7_law hX7
  · exact (by decide : ¬Nat.testBit 891 7 = true) f |>.elim
  · exact mimic_law _ _ _ _ _ sourceX9_law hX9
  · exact mimic_law _ _ _ _ _ sourceX10_law hX10
  · exact (by decide : ¬Nat.testBit 891 10 = true) f |>.elim
end EscapesIII
