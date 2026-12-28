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
namespace Escapes
open ClockAlgebra ClockRank Crossings ImageForm FourSigns ConicClock WallTimes TimeBoxes ClockFaces ThreeKnots FourY ThreeX Secants Parabola FewValues PickEvents BowForm Cap BandTable SwapY FourRivals TileChoice AllFour FineWindows OneAway Survival ExactCell FarSide Landmarks Layouts FieldTest EllipseTest
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192




theorem escape1_law : Defeat 903 := by
  let p : Q := mkQ 3836646410565224333016946544318 110346894110159000225580608456059 (-78514316436126803667989915300)
  let q : Q := mkQ 37934908190007574567134024238412 45114544976447042510543755662876 (-80091828362880413610585245978)
  let d : Q := mkQ 100000000000000000000000000000000 (-190096032317353068165043411621) 95783396585513618200378306
  have ok : GoodOval p q d := by
    norm_num [GoodOval,Climb,z0,z1,z2,area,volume,inner3,perp,p,q,d,qa,qb,qc,mkQ]
  have values :
      Across p d 1 10541865509 ∧
      Across p d 3 101147140894 ∧
      Across p d 5 191732889530 ∧
      Across p d 15 644368969685 ∧
      Across p d 17 734837700707 ∧
      Across p d 19 825286952576 ∧
      Across q d 9 156350375109 ∧
      Across q d 11 377639585578 ∧
      Across q d 13 598916371742 := by
    norm_num [Across,swing,leftEnd,rightEnd,p,q,d,val,mkQ,qa,qb,qc]
  obtain ⟨hX1,hX2,hX3,hX8,hX9,hX10,hY1,hY2,hY3⟩ := values
  apply rival_law 903 p q d ok ⟨hY1,hY2,hY3⟩
  intro w input
  rcases input.2 with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨f,_⟩|⟨f,_⟩|⟨f,_⟩|⟨f,_⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨f,_⟩
  · exact mimic_law _ _ _ _ _ sourceX1_law hX1
  · exact mimic_law _ _ _ _ _ sourceX2_law hX2
  · exact mimic_law _ _ _ _ _ sourceX3_law hX3
  · exact (by decide : ¬Nat.testBit 903 3 = true) f |>.elim
  · exact (by decide : ¬Nat.testBit 903 4 = true) f |>.elim
  · exact (by decide : ¬Nat.testBit 903 5 = true) f |>.elim
  · exact (by decide : ¬Nat.testBit 903 6 = true) f |>.elim
  · exact mimic_law _ _ _ _ _ sourceX8_law hX8
  · exact mimic_law _ _ _ _ _ sourceX9_law hX9
  · exact mimic_law _ _ _ _ _ sourceX10_law hX10
  · exact (by decide : ¬Nat.testBit 903 10 = true) f |>.elim

theorem escape2_law : Defeat 1415 := by
  let p : Q := mkQ 3836646410503692990813949224801 110346894517782501063880561747394 (-78502631033708439629210753332)
  let q : Q := mkQ 37934908189766527929957688812794 45114548997753187039717314261880 (-80087055360153314453407591351)
  let d : Q := mkQ 100000000000000000000000000000000 (-190085438581890312420996945527) 95766969733459164643402651
  have ok : GoodOval p q d := by
    norm_num [GoodOval,Climb,z0,z1,z2,area,volume,inner3,perp,p,q,d,qa,qb,qc,mkQ]
  have values :
      Across p d 1 10541865509 ∧
      Across p d 3 101147140894 ∧
      Across p d 5 191732889530 ∧
      Across p d 15 644368969685 ∧
      Across p d 17 734837700707 ∧
      Across p d 21 915716732076 ∧
      Across q d 9 156350375109 ∧
      Across q d 11 377639585578 ∧
      Across q d 13 598916371742 := by
    norm_num [Across,swing,leftEnd,rightEnd,p,q,d,val,mkQ,qa,qb,qc]
  obtain ⟨hX1,hX2,hX3,hX8,hX9,hX11,hY1,hY2,hY3⟩ := values
  apply rival_law 1415 p q d ok ⟨hY1,hY2,hY3⟩
  intro w input
  rcases input.2 with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨f,_⟩|⟨f,_⟩|⟨f,_⟩|⟨f,_⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨f,_⟩|⟨_,rfl⟩
  · exact mimic_law _ _ _ _ _ sourceX1_law hX1
  · exact mimic_law _ _ _ _ _ sourceX2_law hX2
  · exact mimic_law _ _ _ _ _ sourceX3_law hX3
  · exact (by decide : ¬Nat.testBit 1415 3 = true) f |>.elim
  · exact (by decide : ¬Nat.testBit 1415 4 = true) f |>.elim
  · exact (by decide : ¬Nat.testBit 1415 5 = true) f |>.elim
  · exact (by decide : ¬Nat.testBit 1415 6 = true) f |>.elim
  · exact mimic_law _ _ _ _ _ sourceX8_law hX8
  · exact mimic_law _ _ _ _ _ sourceX9_law hX9
  · exact (by decide : ¬Nat.testBit 1415 9 = true) f |>.elim
  · exact mimic_law _ _ _ _ _ sourceX11_law hX11

theorem escape3_law : Defeat 1799 := by
  let p : Q := mkQ 3836646410445327238495286002436 110347296314868392818540512847669 (-66946176462204342920824512555)
  let q : Q := mkQ 37934908011922849933171092242234 45118523668010203943596744503524 (-75365266211284398613397893885)
  let d : Q := mkQ 100000000000000000000000000000000 (-179612854765094882615954956514) 83310264257721499645991832
  have ok : GoodOval p q d := by
    norm_num [GoodOval,Climb,z0,z1,z2,area,volume,inner3,perp,p,q,d,qa,qb,qc,mkQ]
  have values :
      Across p d 1 10541865509 ∧
      Across p d 3 101147140894 ∧
      Across p d 5 191732889530 ∧
      Across p d 17 734837700707 ∧
      Across p d 19 825286952576 ∧
      Across p d 21 915716732076 ∧
      Across q d 9 156350375109 ∧
      Across q d 11 377639585578 ∧
      Across q d 13 598916371742 := by
    norm_num [Across,swing,leftEnd,rightEnd,p,q,d,val,mkQ,qa,qb,qc]
  obtain ⟨hX1,hX2,hX3,hX9,hX10,hX11,hY1,hY2,hY3⟩ := values
  apply rival_law 1799 p q d ok ⟨hY1,hY2,hY3⟩
  intro w input
  rcases input.2 with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨f,_⟩|⟨f,_⟩|⟨f,_⟩|⟨f,_⟩|⟨f,_⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩
  · exact mimic_law _ _ _ _ _ sourceX1_law hX1
  · exact mimic_law _ _ _ _ _ sourceX2_law hX2
  · exact mimic_law _ _ _ _ _ sourceX3_law hX3
  · exact (by decide : ¬Nat.testBit 1799 3 = true) f |>.elim
  · exact (by decide : ¬Nat.testBit 1799 4 = true) f |>.elim
  · exact (by decide : ¬Nat.testBit 1799 5 = true) f |>.elim
  · exact (by decide : ¬Nat.testBit 1799 6 = true) f |>.elim
  · exact (by decide : ¬Nat.testBit 1799 7 = true) f |>.elim
  · exact mimic_law _ _ _ _ _ sourceX9_law hX9
  · exact mimic_law _ _ _ _ _ sourceX10_law hX10
  · exact mimic_law _ _ _ _ _ sourceX11_law hX11

theorem escape4_law : Defeat 1419 := by
  let p : Q := mkQ 3836646410440054733771059825328 110347496165236168553229377363252 (-61198080901549139522743609970)
  let q : Q := mkQ 37934907923495034601422178831440 45120500638605794810634594587394 (-73016682316838316683182599654)
  let d : Q := mkQ 100000000000000000000000000000000 (-174403870792901318223431341994) 77116288183460096776923228
  have ok : GoodOval p q d := by
    norm_num [GoodOval,Climb,z0,z1,z2,area,volume,inner3,perp,p,q,d,qa,qb,qc,mkQ]
  have values :
      Across p d 1 10541865509 ∧
      Across p d 3 101147140894 ∧
      Across p d 7 282299118225 ∧
      Across p d 15 644368969685 ∧
      Across p d 17 734837700707 ∧
      Across p d 21 915716732076 ∧
      Across q d 9 156350375109 ∧
      Across q d 11 377639585578 ∧
      Across q d 13 598916371742 := by
    norm_num [Across,swing,leftEnd,rightEnd,p,q,d,val,mkQ,qa,qb,qc]
  obtain ⟨hX1,hX2,hX4,hX8,hX9,hX11,hY1,hY2,hY3⟩ := values
  apply rival_law 1419 p q d ok ⟨hY1,hY2,hY3⟩
  intro w input
  rcases input.2 with ⟨_,rfl⟩|⟨_,rfl⟩|⟨f,_⟩|⟨_,rfl⟩|⟨f,_⟩|⟨f,_⟩|⟨f,_⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨f,_⟩|⟨_,rfl⟩
  · exact mimic_law _ _ _ _ _ sourceX1_law hX1
  · exact mimic_law _ _ _ _ _ sourceX2_law hX2
  · exact (by decide : ¬Nat.testBit 1419 2 = true) f |>.elim
  · exact mimic_law _ _ _ _ _ sourceX4_law hX4
  · exact (by decide : ¬Nat.testBit 1419 4 = true) f |>.elim
  · exact (by decide : ¬Nat.testBit 1419 5 = true) f |>.elim
  · exact (by decide : ¬Nat.testBit 1419 6 = true) f |>.elim
  · exact mimic_law _ _ _ _ _ sourceX8_law hX8
  · exact mimic_law _ _ _ _ _ sourceX9_law hX9
  · exact (by decide : ¬Nat.testBit 1419 9 = true) f |>.elim
  · exact mimic_law _ _ _ _ _ sourceX11_law hX11

theorem escape5_law : Defeat 1929 := by
  let p : Q := mkQ 3836646410446904897985954767666 110347371940795318116189258126169 (-64771062413537768160597508919)
  let q : Q := mkQ 37934907978431434701908740517004 45119271767066034175446365254551 (-74476548205218002982477583611)
  let d : Q := mkQ 100000000000000000000000000000000 (-177641740809160239088020336500) 80964561521462826564552812
  have ok : GoodOval p q d := by
    norm_num [GoodOval,Climb,z0,z1,z2,area,volume,inner3,perp,p,q,d,qa,qb,qc,mkQ]
  have values :
      Across p d 1 10541865509 ∧
      Across p d 7 282299118225 ∧
      Across p d 15 644368969685 ∧
      Across p d 17 734837700707 ∧
      Across p d 19 825286952576 ∧
      Across p d 21 915716732076 ∧
      Across q d 9 156350375109 ∧
      Across q d 11 377639585578 ∧
      Across q d 13 598916371742 := by
    norm_num [Across,swing,leftEnd,rightEnd,p,q,d,val,mkQ,qa,qb,qc]
  obtain ⟨hX1,hX4,hX8,hX9,hX10,hX11,hY1,hY2,hY3⟩ := values
  apply rival_law 1929 p q d ok ⟨hY1,hY2,hY3⟩
  intro w input
  rcases input.2 with ⟨_,rfl⟩|⟨f,_⟩|⟨f,_⟩|⟨_,rfl⟩|⟨f,_⟩|⟨f,_⟩|⟨f,_⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩
  · exact mimic_law _ _ _ _ _ sourceX1_law hX1
  · exact (by decide : ¬Nat.testBit 1929 1 = true) f |>.elim
  · exact (by decide : ¬Nat.testBit 1929 2 = true) f |>.elim
  · exact mimic_law _ _ _ _ _ sourceX4_law hX4
  · exact (by decide : ¬Nat.testBit 1929 4 = true) f |>.elim
  · exact (by decide : ¬Nat.testBit 1929 5 = true) f |>.elim
  · exact (by decide : ¬Nat.testBit 1929 6 = true) f |>.elim
  · exact mimic_law _ _ _ _ _ sourceX8_law hX8
  · exact mimic_law _ _ _ _ _ sourceX9_law hX9
  · exact mimic_law _ _ _ _ _ sourceX10_law hX10
  · exact mimic_law _ _ _ _ _ sourceX11_law hX11

theorem escape6_law : Defeat 1087 := by
  let p : Q := mkQ 3836646410455768224443212976064 110347199281240505862504528019287 (-69737024814416712299820358389)
  let q : Q := mkQ 37934908054938667678311872817781 45117563794822146300959635916290 (-76505562200496776019063500931)
  let d : Q := mkQ 100000000000000000000000000000000 (-182141956362022666439817985890) 86322720586034825756775531
  have ok : GoodOval p q d := by
    norm_num [GoodOval,Climb,z0,z1,z2,area,volume,inner3,perp,p,q,d,qa,qb,qc,mkQ]
  have values :
      Across p d 1 10541865509 ∧
      Across p d 3 101147140894 ∧
      Across p d 5 191732889530 ∧
      Across p d 7 282299118225 ∧
      Across p d 9 372845833787 ∧
      Across p d 11 463373043019 ∧
      Across p d 21 915716732076 ∧
      Across q d 9 156350375109 ∧
      Across q d 11 377639585578 ∧
      Across q d 13 598916371742 := by
    norm_num [Across,swing,leftEnd,rightEnd,p,q,d,val,mkQ,qa,qb,qc]
  obtain ⟨hX1,hX2,hX3,hX4,hX5,hX6,hX11,hY1,hY2,hY3⟩ := values
  apply rival_law 1087 p q d ok ⟨hY1,hY2,hY3⟩
  intro w input
  rcases input.2 with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨f,_⟩|⟨f,_⟩|⟨f,_⟩|⟨f,_⟩|⟨_,rfl⟩
  · exact mimic_law _ _ _ _ _ sourceX1_law hX1
  · exact mimic_law _ _ _ _ _ sourceX2_law hX2
  · exact mimic_law _ _ _ _ _ sourceX3_law hX3
  · exact mimic_law _ _ _ _ _ sourceX4_law hX4
  · exact mimic_law _ _ _ _ _ sourceX5_law hX5
  · exact mimic_law _ _ _ _ _ sourceX6_law hX6
  · exact (by decide : ¬Nat.testBit 1087 6 = true) f |>.elim
  · exact (by decide : ¬Nat.testBit 1087 7 = true) f |>.elim
  · exact (by decide : ¬Nat.testBit 1087 8 = true) f |>.elim
  · exact (by decide : ¬Nat.testBit 1087 9 = true) f |>.elim
  · exact mimic_law _ _ _ _ _ sourceX11_law hX11

theorem escape7_law : Defeat 1135 := by
  let p : Q := mkQ 3836646410453276773855670681439 110347435156793374820313405066697 (-62952775692855308567165074069)
  let q : Q := mkQ 37934907950541876619456484149063 45119897135755397399698155890672 (-73733622631943180807859629821)
  let d : Q := mkQ 100000000000000000000000000000000 (-175993997491920931780510810084) 79010404733350577123746395
  have ok : GoodOval p q d := by
    norm_num [GoodOval,Climb,z0,z1,z2,area,volume,inner3,perp,p,q,d,qa,qb,qc,mkQ]
  have values :
      Across p d 1 10541865509 ∧
      Across p d 3 101147140894 ∧
      Across p d 5 191732889530 ∧
      Across p d 7 282299118225 ∧
      Across p d 11 463373043019 ∧
      Across p d 13 553880752719 ∧
      Across p d 21 915716732076 ∧
      Across q d 9 156350375109 ∧
      Across q d 11 377639585578 ∧
      Across q d 13 598916371742 := by
    norm_num [Across,swing,leftEnd,rightEnd,p,q,d,val,mkQ,qa,qb,qc]
  obtain ⟨hX1,hX2,hX3,hX4,hX6,hX7,hX11,hY1,hY2,hY3⟩ := values
  apply rival_law 1135 p q d ok ⟨hY1,hY2,hY3⟩
  intro w input
  rcases input.2 with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨f,_⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨f,_⟩|⟨f,_⟩|⟨f,_⟩|⟨_,rfl⟩
  · exact mimic_law _ _ _ _ _ sourceX1_law hX1
  · exact mimic_law _ _ _ _ _ sourceX2_law hX2
  · exact mimic_law _ _ _ _ _ sourceX3_law hX3
  · exact mimic_law _ _ _ _ _ sourceX4_law hX4
  · exact (by decide : ¬Nat.testBit 1135 4 = true) f |>.elim
  · exact mimic_law _ _ _ _ _ sourceX6_law hX6
  · exact mimic_law _ _ _ _ _ sourceX7_law hX7
  · exact (by decide : ¬Nat.testBit 1135 7 = true) f |>.elim
  · exact (by decide : ¬Nat.testBit 1135 8 = true) f |>.elim
  · exact (by decide : ¬Nat.testBit 1135 9 = true) f |>.elim
  · exact mimic_law _ _ _ _ _ sourceX11_law hX11

theorem escape8_law : Defeat 1147 := by
  let p : Q := mkQ 3836646410446791081489221229238 110347014454063540312272869242871 (-75053048293446494615545186362)
  let q : Q := mkQ 37934908136706630350329379948454 45115735429620476138821927150137 (-78677608067932026116564820027)
  let d : Q := mkQ 100000000000000000000000000000000 (-186959390557416513458148678133) 92050299903542402262645113
  have ok : GoodOval p q d := by
    norm_num [GoodOval,Climb,z0,z1,z2,area,volume,inner3,perp,p,q,d,qa,qb,qc,mkQ]
  have values :
      Across p d 1 10541865509 ∧
      Across p d 3 101147140894 ∧
      Across p d 7 282299118225 ∧
      Across p d 9 372845833787 ∧
      Across p d 11 463373043019 ∧
      Across p d 13 553880752719 ∧
      Across p d 21 915716732076 ∧
      Across q d 9 156350375109 ∧
      Across q d 11 377639585578 ∧
      Across q d 13 598916371742 := by
    norm_num [Across,swing,leftEnd,rightEnd,p,q,d,val,mkQ,qa,qb,qc]
  obtain ⟨hX1,hX2,hX4,hX5,hX6,hX7,hX11,hY1,hY2,hY3⟩ := values
  apply rival_law 1147 p q d ok ⟨hY1,hY2,hY3⟩
  intro w input
  rcases input.2 with ⟨_,rfl⟩|⟨_,rfl⟩|⟨f,_⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨f,_⟩|⟨f,_⟩|⟨f,_⟩|⟨_,rfl⟩
  · exact mimic_law _ _ _ _ _ sourceX1_law hX1
  · exact mimic_law _ _ _ _ _ sourceX2_law hX2
  · exact (by decide : ¬Nat.testBit 1147 2 = true) f |>.elim
  · exact mimic_law _ _ _ _ _ sourceX4_law hX4
  · exact mimic_law _ _ _ _ _ sourceX5_law hX5
  · exact mimic_law _ _ _ _ _ sourceX6_law hX6
  · exact mimic_law _ _ _ _ _ sourceX7_law hX7
  · exact (by decide : ¬Nat.testBit 1147 7 = true) f |>.elim
  · exact (by decide : ¬Nat.testBit 1147 8 = true) f |>.elim
  · exact (by decide : ¬Nat.testBit 1147 9 = true) f |>.elim
  · exact mimic_law _ _ _ _ _ sourceX11_law hX11
end Escapes
