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
namespace EscapesIV
open ClockAlgebra ClockRank Crossings ImageForm FourSigns ConicClock WallTimes TimeBoxes ClockFaces ThreeKnots FourY ThreeX Secants Parabola FewValues PickEvents BowForm Cap BandTable SwapY FourRivals TileChoice AllFour FineWindows OneAway Survival ExactCell FarSide Landmarks Layouts FieldTest EllipseTest
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192




theorem escape25_law : Defeat 1017 := by
  let p : Q := mkQ 3836646410439555179640802509047 110347423701253899455225948592225 (-63282304865228874586928901020)
  let q : Q := mkQ 37934907955575324290135153763955 45119783801038176147510514804017 (-73868263458392291750344616273)
  let d : Q := mkQ 100000000000000000000000000000000 (-176292616364120953740089551029) 79363243775876430513750969
  have ok : GoodOval p q d := by
    norm_num [GoodOval,Climb,z0,z1,z2,area,volume,inner3,perp,p,q,d,qa,qb,qc,mkQ]
  have values :
      Across p d 1 10541865509 ∧
      Across p d 7 282299118225 ∧
      Across p d 9 372845833787 ∧
      Across p d 11 463373043019 ∧
      Across p d 13 553880752719 ∧
      Across p d 15 644368969685 ∧
      Across p d 17 734837700707 ∧
      Across p d 19 825286952576 ∧
      Across q d 9 156350375109 ∧
      Across q d 11 377639585578 ∧
      Across q d 13 598916371742 := by
    norm_num [Across,swing,leftEnd,rightEnd,p,q,d,val,mkQ,qa,qb,qc]
  obtain ⟨hX1,hX4,hX5,hX6,hX7,hX8,hX9,hX10,hY1,hY2,hY3⟩ := values
  apply rival_law 1017 p q d ok ⟨hY1,hY2,hY3⟩
  intro w input
  rcases input.2 with ⟨_,rfl⟩|⟨f,_⟩|⟨f,_⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨f,_⟩
  · exact mimic_law _ _ _ _ _ sourceX1_law hX1
  · exact (by decide : ¬Nat.testBit 1017 1 = true) f |>.elim
  · exact (by decide : ¬Nat.testBit 1017 2 = true) f |>.elim
  · exact mimic_law _ _ _ _ _ sourceX4_law hX4
  · exact mimic_law _ _ _ _ _ sourceX5_law hX5
  · exact mimic_law _ _ _ _ _ sourceX6_law hX6
  · exact mimic_law _ _ _ _ _ sourceX7_law hX7
  · exact mimic_law _ _ _ _ _ sourceX8_law hX8
  · exact mimic_law _ _ _ _ _ sourceX9_law hX9
  · exact mimic_law _ _ _ _ _ sourceX10_law hX10
  · exact (by decide : ¬Nat.testBit 1017 10 = true) f |>.elim

theorem escape26_law : Defeat 510 := by
  let p : Q := mkQ 3836646410273639524849617022617 110347398300644516657381427353536 (-64012875180819645200878032058)
  let q : Q := mkQ 37934907966848303433324426100399 45119532531357817720449604396245 (-74166762245324174824333104507)
  let d : Q := mkQ 100000000000000000000000000000000 (-176954668619747014224316191510) 80152612110725419136824150
  have ok : GoodOval p q d := by
    norm_num [GoodOval,Climb,z0,z1,z2,area,volume,inner3,perp,p,q,d,qa,qb,qc,mkQ]
  have values :
      Across p d 3 101147140894 ∧
      Across p d 5 191732889530 ∧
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
  obtain ⟨hX2,hX3,hX4,hX5,hX6,hX7,hX8,hX9,hY1,hY2,hY3⟩ := values
  apply rival_law 510 p q d ok ⟨hY1,hY2,hY3⟩
  intro w input
  rcases input.2 with ⟨f,_⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨f,_⟩|⟨f,_⟩
  · exact (by decide : ¬Nat.testBit 510 0 = true) f |>.elim
  · exact mimic_law _ _ _ _ _ sourceX2_law hX2
  · exact mimic_law _ _ _ _ _ sourceX3_law hX3
  · exact mimic_law _ _ _ _ _ sourceX4_law hX4
  · exact mimic_law _ _ _ _ _ sourceX5_law hX5
  · exact mimic_law _ _ _ _ _ sourceX6_law hX6
  · exact mimic_law _ _ _ _ _ sourceX7_law hX7
  · exact mimic_law _ _ _ _ _ sourceX8_law hX8
  · exact mimic_law _ _ _ _ _ sourceX9_law hX9
  · exact (by decide : ¬Nat.testBit 510 9 = true) f |>.elim
  · exact (by decide : ¬Nat.testBit 510 10 = true) f |>.elim

theorem escape27_law : Defeat 894 := by
  let p : Q := mkQ 3836646410279198590766733295742 110347568579402027395276943469872 (-59115315562818364581627521064)
  let q : Q := mkQ 37934907891483974675380606317849 45121216973518924880037296262263 (-72165695110616021762506964448)
  let d : Q := mkQ 100000000000000000000000000000000 (-172516448311249491192538155632) 74873832328767612061701330
  have ok : GoodOval p q d := by
    norm_num [GoodOval,Climb,z0,z1,z2,area,volume,inner3,perp,p,q,d,qa,qb,qc,mkQ]
  have values :
      Across p d 3 101147140894 ∧
      Across p d 5 191732889530 ∧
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
  obtain ⟨hX2,hX3,hX4,hX5,hX6,hX7,hX9,hX10,hY1,hY2,hY3⟩ := values
  apply rival_law 894 p q d ok ⟨hY1,hY2,hY3⟩
  intro w input
  rcases input.2 with ⟨f,_⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨f,_⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨f,_⟩
  · exact (by decide : ¬Nat.testBit 894 0 = true) f |>.elim
  · exact mimic_law _ _ _ _ _ sourceX2_law hX2
  · exact mimic_law _ _ _ _ _ sourceX3_law hX3
  · exact mimic_law _ _ _ _ _ sourceX4_law hX4
  · exact mimic_law _ _ _ _ _ sourceX5_law hX5
  · exact mimic_law _ _ _ _ _ sourceX6_law hX6
  · exact mimic_law _ _ _ _ _ sourceX7_law hX7
  · exact (by decide : ¬Nat.testBit 894 7 = true) f |>.elim
  · exact mimic_law _ _ _ _ _ sourceX9_law hX9
  · exact mimic_law _ _ _ _ _ sourceX10_law hX10
  · exact (by decide : ¬Nat.testBit 894 10 = true) f |>.elim

theorem escape28_law : Defeat 1018 := by
  let p : Q := mkQ 3836646410173041422447777668535 110347282454714373464818970253450 (-67344889268882246797598931381)
  let q : Q := mkQ 37934908018057126447286113022873 45118386537588819408266299235722 (-75528173146594617040089921771)
  let d : Q := mkQ 100000000000000000000000000000000 (-179974170273008614350194585013) 83739938793343298680129540
  have ok : GoodOval p q d := by
    norm_num [GoodOval,Climb,z0,z1,z2,area,volume,inner3,perp,p,q,d,qa,qb,qc,mkQ]
  have values :
      Across p d 3 101147140894 ∧
      Across p d 7 282299118225 ∧
      Across p d 9 372845833787 ∧
      Across p d 11 463373043019 ∧
      Across p d 13 553880752719 ∧
      Across p d 15 644368969685 ∧
      Across p d 17 734837700707 ∧
      Across p d 19 825286952576 ∧
      Across q d 9 156350375109 ∧
      Across q d 11 377639585578 ∧
      Across q d 13 598916371742 := by
    norm_num [Across,swing,leftEnd,rightEnd,p,q,d,val,mkQ,qa,qb,qc]
  obtain ⟨hX2,hX4,hX5,hX6,hX7,hX8,hX9,hX10,hY1,hY2,hY3⟩ := values
  apply rival_law 1018 p q d ok ⟨hY1,hY2,hY3⟩
  intro w input
  rcases input.2 with ⟨f,_⟩|⟨_,rfl⟩|⟨f,_⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨f,_⟩
  · exact (by decide : ¬Nat.testBit 1018 0 = true) f |>.elim
  · exact mimic_law _ _ _ _ _ sourceX2_law hX2
  · exact (by decide : ¬Nat.testBit 1018 2 = true) f |>.elim
  · exact mimic_law _ _ _ _ _ sourceX4_law hX4
  · exact mimic_law _ _ _ _ _ sourceX5_law hX5
  · exact mimic_law _ _ _ _ _ sourceX6_law hX6
  · exact mimic_law _ _ _ _ _ sourceX7_law hX7
  · exact mimic_law _ _ _ _ _ sourceX8_law hX8
  · exact mimic_law _ _ _ _ _ sourceX9_law hX9
  · exact mimic_law _ _ _ _ _ sourceX10_law hX10
  · exact (by decide : ¬Nat.testBit 1018 10 = true) f |>.elim

theorem escape29_law : Defeat 1978 := by
  let p : Q := mkQ 3836646410088545711168518633988 110347492181217515484068375974044 (-61312769080128101852476990185)
  let q : Q := mkQ 37934907925198726580432724775336 45120461196423113500331231039837 (-73063542636490167084704466417)
  let d : Q := mkQ 100000000000000000000000000000000 (-174507795998785610844914225388) 77236076688886642571612133
  have ok : GoodOval p q d := by
    norm_num [GoodOval,Climb,z0,z1,z2,area,volume,inner3,perp,p,q,d,qa,qb,qc,mkQ]
  have values :
      Across p d 3 101147140894 ∧
      Across p d 7 282299118225 ∧
      Across p d 9 372845833787 ∧
      Across p d 11 463373043019 ∧
      Across p d 15 644368969685 ∧
      Across p d 17 734837700707 ∧
      Across p d 19 825286952576 ∧
      Across p d 21 915716732076 ∧
      Across q d 9 156350375109 ∧
      Across q d 11 377639585578 ∧
      Across q d 13 598916371742 := by
    norm_num [Across,swing,leftEnd,rightEnd,p,q,d,val,mkQ,qa,qb,qc]
  obtain ⟨hX2,hX4,hX5,hX6,hX8,hX9,hX10,hX11,hY1,hY2,hY3⟩ := values
  apply rival_law 1978 p q d ok ⟨hY1,hY2,hY3⟩
  intro w input
  rcases input.2 with ⟨f,_⟩|⟨_,rfl⟩|⟨f,_⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨f,_⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩
  · exact (by decide : ¬Nat.testBit 1978 0 = true) f |>.elim
  · exact mimic_law _ _ _ _ _ sourceX2_law hX2
  · exact (by decide : ¬Nat.testBit 1978 2 = true) f |>.elim
  · exact mimic_law _ _ _ _ _ sourceX4_law hX4
  · exact mimic_law _ _ _ _ _ sourceX5_law hX5
  · exact mimic_law _ _ _ _ _ sourceX6_law hX6
  · exact (by decide : ¬Nat.testBit 1978 6 = true) f |>.elim
  · exact mimic_law _ _ _ _ _ sourceX8_law hX8
  · exact mimic_law _ _ _ _ _ sourceX9_law hX9
  · exact mimic_law _ _ _ _ _ sourceX10_law hX10
  · exact mimic_law _ _ _ _ _ sourceX11_law hX11

theorem escape30_law : Defeat 2034 := by
  let p : Q := mkQ 3836646409994982398411735355963 110347595498411387067573718343965 (-58341191997294275764173323649)
  let q : Q := mkQ 37934907879462607235853856840363 45121483226522649216957411353540 (-71849401928087972090231735880)
  let d : Q := mkQ 100000000000000000000000000000000 (-171814919734988675598091560228) 74032627375843399364394189
  have ok : GoodOval p q d := by
    norm_num [GoodOval,Climb,z0,z1,z2,area,volume,inner3,perp,p,q,d,qa,qb,qc,mkQ]
  have values :
      Across p d 3 101147140894 ∧
      Across p d 9 372845833787 ∧
      Across p d 11 463373043019 ∧
      Across p d 13 553880752719 ∧
      Across p d 15 644368969685 ∧
      Across p d 17 734837700707 ∧
      Across p d 19 825286952576 ∧
      Across p d 21 915716732076 ∧
      Across q d 9 156350375109 ∧
      Across q d 11 377639585578 ∧
      Across q d 13 598916371742 := by
    norm_num [Across,swing,leftEnd,rightEnd,p,q,d,val,mkQ,qa,qb,qc]
  obtain ⟨hX2,hX5,hX6,hX7,hX8,hX9,hX10,hX11,hY1,hY2,hY3⟩ := values
  apply rival_law 2034 p q d ok ⟨hY1,hY2,hY3⟩
  intro w input
  rcases input.2 with ⟨f,_⟩|⟨_,rfl⟩|⟨f,_⟩|⟨f,_⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩
  · exact (by decide : ¬Nat.testBit 2034 0 = true) f |>.elim
  · exact mimic_law _ _ _ _ _ sourceX2_law hX2
  · exact (by decide : ¬Nat.testBit 2034 2 = true) f |>.elim
  · exact (by decide : ¬Nat.testBit 2034 3 = true) f |>.elim
  · exact mimic_law _ _ _ _ _ sourceX5_law hX5
  · exact mimic_law _ _ _ _ _ sourceX6_law hX6
  · exact mimic_law _ _ _ _ _ sourceX7_law hX7
  · exact mimic_law _ _ _ _ _ sourceX8_law hX8
  · exact mimic_law _ _ _ _ _ sourceX9_law hX9
  · exact mimic_law _ _ _ _ _ sourceX10_law hX10
  · exact mimic_law _ _ _ _ _ sourceX11_law hX11

theorem escape31_law : Defeat 2044 := by
  let p : Q := mkQ 3836646409194914493521243076073 110346930828336838776191725448308 (-77458568795772827505289700553)
  let q : Q := mkQ 37934908173555969810465160194273 45114908095293726684867260081478 (-79660468044223603559860942258)
  let d : Q := mkQ 100000000000000000000000000000000 (-189139281342158151197386235484) 94632602349249314217803836
  have ok : GoodOval p q d := by
    norm_num [GoodOval,Climb,z0,z1,z2,area,volume,inner3,perp,p,q,d,qa,qb,qc,mkQ]
  have values :
      Across p d 5 191732889530 ∧
      Across p d 7 282299118225 ∧
      Across p d 9 372845833787 ∧
      Across p d 11 463373043019 ∧
      Across p d 13 553880752719 ∧
      Across p d 15 644368969685 ∧
      Across p d 17 734837700707 ∧
      Across p d 19 825286952576 ∧
      Across p d 21 915716732076 ∧
      Across q d 9 156350375109 ∧
      Across q d 11 377639585578 ∧
      Across q d 13 598916371742 := by
    norm_num [Across,swing,leftEnd,rightEnd,p,q,d,val,mkQ,qa,qb,qc]
  obtain ⟨hX3,hX4,hX5,hX6,hX7,hX8,hX9,hX10,hX11,hY1,hY2,hY3⟩ := values
  apply rival_law 2044 p q d ok ⟨hY1,hY2,hY3⟩
  intro w input
  rcases input.2 with ⟨f,_⟩|⟨f,_⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩
  · exact (by decide : ¬Nat.testBit 2044 0 = true) f |>.elim
  · exact (by decide : ¬Nat.testBit 2044 1 = true) f |>.elim
  · exact mimic_law _ _ _ _ _ sourceX3_law hX3
  · exact mimic_law _ _ _ _ _ sourceX4_law hX4
  · exact mimic_law _ _ _ _ _ sourceX5_law hX5
  · exact mimic_law _ _ _ _ _ sourceX6_law hX6
  · exact mimic_law _ _ _ _ _ sourceX7_law hX7
  · exact mimic_law _ _ _ _ _ sourceX8_law hX8
  · exact mimic_law _ _ _ _ _ sourceX9_law hX9
  · exact mimic_law _ _ _ _ _ sourceX10_law hX10
  · exact mimic_law _ _ _ _ _ sourceX11_law hX11
end EscapesIV
