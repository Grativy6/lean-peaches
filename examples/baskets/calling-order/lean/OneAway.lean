import FourSigns
import ImageForm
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
import FineWindows
noncomputable section
namespace OneAway
open ClockAlgebra ClockRank Crossings FourSigns ImageForm ConicClock WallTimes TimeBoxes ClockFaces ThreeKnots FourY ThreeX Secants Parabola FewValues PickEvents FineWindows
set_option maxHeartbeats 10000000
set_option maxRecDepth 8192




theorem distant_law (p d : Q) (h : 0<qa d)
    (s0 : Bin p d 1 210837310170 210837310190)
    (s1 : Bin p d 5 3834657790589 3834657790610)
    (s2 : Bin p d 9 7456916675730 7456916675750)
    (s3 : Bin p d 15 12887379393688 12887379393710)
    (s4 : Bin p d 21 18314334641510 18314334641532) :
    val d 2000<0 := by
  have a := s0.2
  have b := s1.1
  have c := s2.2
  have e := s3.1
  have f := s4.2
  unfold point swing val at *
  linarith only [a,b,c,e,f,h]

theorem loss1_law (p q d : Q) (ok : Allowed p q d)
    (s0 : Bin p d 1 210837310170 210837310190)
    (s1 : Bin p d 5 3834657790589 3834657790610)
    (s2 : Bin p d 9 7456916675730 7456916675750)
    (s3 : Bin p d 15 12887379393688 12887379393710)
    (s4 : Bin p d 21 18314334641510 18314334641532)
    (s6 : Bin q d 11 7552791711550 7552791711570)
    (s7 : Bin q d 13 11978327434828 11978327434850)
    (s8 : Bin q d 15 16403613666350 16403613666370) :
    Hyper p q d := by
  have h : 0<qa d := by simpa [val] using ok.1 0 le_rfl (by norm_num)
  apply fit_law p q d ok
  · have t0 := s0.2
    have t1 := s1.1
    have t2 := s2.2
    have t3 := s3.1
    have t4 := s4.2
    have t6 := s6.1
    have t7 := s7.2
    have t8 := s8.1
    unfold point swing chord val at *
    linarith only [t0,t1,t2,t3,t4,t6,t7,t8,h]
  · have t0 := s0.2
    have t1 := s1.1
    have t2 := s2.2
    have t3 := s3.1
    have t4 := s4.2
    have t6 := s6.2
    have t7 := s7.2
    have t8 := s8.1
    unfold point swing chord val at *
    linarith only [t0,t1,t2,t3,t4,t6,t7,t8,h]
  · have t0 := s0.2
    have t1 := s1.1
    have t2 := s2.2
    have t3 := s3.1
    have t4 := s4.2
    have t6 := s6.1
    have t7 := s7.2
    have t8 := s8.1
    unfold point swing chord val at *
    linarith only [t0,t1,t2,t3,t4,t6,t7,t8,h]
  · exact distant_law p d h s0 s1 s2 s3 s4

theorem loss2_law (p q d : Q) (ok : Allowed p q d)
    (s0 : Bin p d 1 210837310170 210837310190)
    (s1 : Bin p d 5 3834657790589 3834657790610)
    (s2 : Bin p d 9 7456916675730 7456916675750)
    (s3 : Bin p d 15 12887379393688 12887379393710)
    (s4 : Bin p d 21 18314334641510 18314334641532)
    (s5 : Bin q d 9 3127007502170 3127007502190)
    (s7 : Bin q d 13 11978327434828 11978327434850)
    (s8 : Bin q d 15 16403613666350 16403613666370) :
    Hyper p q d := by
  have h : 0<qa d := by simpa [val] using ok.1 0 le_rfl (by norm_num)
  apply fit_law p q d ok
  · have t0 := s0.2
    have t1 := s1.1
    have t2 := s2.2
    have t3 := s3.1
    have t4 := s4.2
    have t5 := s5.1
    have t7 := s7.2
    have t8 := s8.1
    unfold point swing chord val at *
    linarith only [t0,t1,t2,t3,t4,t5,t7,t8,h]
  · have t0 := s0.2
    have t1 := s1.1
    have t2 := s2.2
    have t3 := s3.1
    have t4 := s4.2
    have t5 := s5.2
    have t7 := s7.2
    have t8 := s8.1
    unfold point swing chord val at *
    linarith only [t0,t1,t2,t3,t4,t5,t7,t8,h]
  · have t0 := s0.2
    have t1 := s1.1
    have t2 := s2.2
    have t3 := s3.1
    have t4 := s4.2
    have t5 := s5.1
    have t7 := s7.2
    have t8 := s8.1
    unfold point swing chord val at *
    linarith only [t0,t1,t2,t3,t4,t5,t7,t8,h]
  · exact distant_law p d h s0 s1 s2 s3 s4

theorem loss3_law (p q d : Q) (ok : Allowed p q d)
    (s0 : Bin p d 1 210837310170 210837310190)
    (s1 : Bin p d 5 3834657790589 3834657790610)
    (s2 : Bin p d 9 7456916675730 7456916675750)
    (s3 : Bin p d 15 12887379393688 12887379393710)
    (s4 : Bin p d 21 18314334641510 18314334641532)
    (s5 : Bin q d 9 3127007502170 3127007502190)
    (s6 : Bin q d 11 7552791711550 7552791711570)
    (s8 : Bin q d 15 16403613666350 16403613666370) :
    Hyper p q d := by
  have h : 0<qa d := by simpa [val] using ok.1 0 le_rfl (by norm_num)
  apply fit_law p q d ok
  · have t0 := s0.2
    have t1 := s1.1
    have t2 := s2.2
    have t3 := s3.1
    have t4 := s4.2
    have t5 := s5.1
    have t6 := s6.2
    have t8 := s8.1
    unfold point swing chord val at *
    linarith only [t0,t1,t2,t3,t4,t5,t6,t8,h]
  · have t0 := s0.2
    have t1 := s1.1
    have t2 := s2.2
    have t3 := s3.1
    have t4 := s4.2
    have t5 := s5.1
    have t6 := s6.2
    have t8 := s8.2
    unfold point swing chord val at *
    linarith only [t0,t1,t2,t3,t4,t5,t6,t8,h]
  · have t0 := s0.2
    have t1 := s1.1
    have t2 := s2.2
    have t3 := s3.1
    have t4 := s4.2
    have t5 := s5.1
    have t6 := s6.2
    have t8 := s8.1
    unfold point swing chord val at *
    linarith only [t0,t1,t2,t3,t4,t5,t6,t8,h]
  · exact distant_law p d h s0 s1 s2 s3 s4

theorem loss4_law (p q d : Q) (ok : Allowed p q d)
    (s0 : Bin p d 1 210837310170 210837310190)
    (s1 : Bin p d 5 3834657790589 3834657790610)
    (s2 : Bin p d 9 7456916675730 7456916675750)
    (s3 : Bin p d 15 12887379393688 12887379393710)
    (s4 : Bin p d 21 18314334641510 18314334641532)
    (s5 : Bin q d 9 3127007502170 3127007502190)
    (s6 : Bin q d 11 7552791711550 7552791711570)
    (s7 : Bin q d 13 11978327434828 11978327434850) :
    Hyper p q d := by
  have h : 0<qa d := by simpa [val] using ok.1 0 le_rfl (by norm_num)
  apply fit_law p q d ok
  · have t0 := s0.2
    have t1 := s1.1
    have t2 := s2.2
    have t3 := s3.1
    have t4 := s4.2
    have t5 := s5.1
    have t6 := s6.2
    have t7 := s7.1
    unfold point swing chord val at *
    linarith only [t0,t1,t2,t3,t4,t5,t6,t7,h]
  · have t0 := s0.2
    have t1 := s1.1
    have t2 := s2.2
    have t3 := s3.1
    have t4 := s4.2
    have t5 := s5.1
    have t6 := s6.2
    have t7 := s7.2
    unfold point swing chord val at *
    linarith only [t0,t1,t2,t3,t4,t5,t6,t7,h]
  · have t0 := s0.1
    have t1 := s1.2
    have t2 := s2.1
    have t3 := s3.2
    have t4 := s4.1
    have t5 := s5.1
    have t6 := s6.2
    have t7 := s7.1
    unfold point swing chord val at *
    linarith only [t0,t1,t2,t3,t4,t5,t6,t7,h]
  · exact distant_law p d h s0 s1 s2 s3 s4
end OneAway
