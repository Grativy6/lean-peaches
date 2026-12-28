From Stdlib Require Import ZArith Reals Lra Lia NArith List Bool.
Require Import ClockAlgebra ClockRank Crossings ImageForm FourSigns ConicClock WallTimes TimeBoxes ClockFaces ThreeKnots FourY ThreeX Secants Parabola FewValues PickEvents BowForm Cap BandTable SwapY FourRivals TileChoice AllFour FineWindows OneAway Survival ExactCell FarSide Landmarks Layouts FieldTest EllipseTest.
Import ListNotations.
Open Scope R_scope.
Local Abbreviation K := R.
Local Abbreviation Q := (Quad R).
Local Abbreviation mkQ := (ClockAlgebra.mkQ R).
Local Abbreviation qa := (ClockAlgebra.qa R).
Local Abbreviation qb := (ClockAlgebra.qb R).
Local Abbreviation qc := (ClockAlgebra.qc R).
Local Abbreviation val := (ClockAlgebra.val R Rplus Rmult).
Local Abbreviation cast := IZR.

Local Abbreviation perp := (ImageForm.perp R Rmult Rminus).
Local Abbreviation volume := (ImageForm.volume R Rplus Rmult Rminus).
Local Abbreviation area := (ImageForm.area R Rplus Rmult Rminus).
Local Abbreviation slopeGap := (ImageForm.slopeGap R Rplus Rmult Rminus).



Theorem escape9_law : Defeat 939%N.
Proof.
  set (p:=mkQ 3836646410447365230656273561953 110347620948644796516487748834893 (-57609048351809898286484329488)).
  set (q:=mkQ 37934907868304265754307547052440 45121735031355525903937787332560 (-71550257898568448856770918690)).
  set (d:=mkQ 100000000000000000000000000000000 (-171151453529183142002979078813) 73250252850470281969434371).
  assert (ok:GoodOval p q d).
  { unfold GoodOval,Climb,z0,z1,z2,ImageForm.area,ImageForm.volume,ImageForm.inner3,ImageForm.perp,p,q,d.
    cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd]. repeat split;lra. }
  assert (values:
      Across p d 1 10541865509 /\
      Across p d 3 101147140894 /\
      Across p d 7 282299118225 /\
      Across p d 11 463373043019 /\
      Across p d 15 644368969685 /\
      Across p d 17 734837700707 /\
      Across p d 19 825286952576 /\
      Across q d 9 156350375109 /\
      Across q d 11 377639585578 /\
      Across q d 13 598916371742).
  { unfold Across,swing,leftEnd,rightEnd,p,q,d,ClockAlgebra.val.
    cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd]. repeat split;lra. }
  destruct values as [hX1 [hX2 [hX4 [hX6 [hX8 [hX9 [hX10 [hY1 [hY2 hY3]]]]]]]]].
  apply (rival_law 939%N p q d ok (conj hY1 (conj hY2 hY3))).
  intros w [_ input]. destruct input as [[_ k]|[[_ k]|[[f _]|[[_ k]|[[f _]|[[_ k]|[[f _]|[[_ k]|[[_ k]|[[_ k]|[f _]]]]]]]]]]].
  - subst w. exact (mimic_law _ _ _ _ _ sourceX1_law hX1).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX2_law hX2).
  - discriminate f.
  - subst w. exact (mimic_law _ _ _ _ _ sourceX4_law hX4).
  - discriminate f.
  - subst w. exact (mimic_law _ _ _ _ _ sourceX6_law hX6).
  - discriminate f.
  - subst w. exact (mimic_law _ _ _ _ _ sourceX8_law hX8).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX9_law hX9).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX10_law hX10).
  - discriminate f.
Qed.

Theorem escape10_law : Defeat 1465%N.
Proof.
  set (p:=mkQ 3836646410437764331943314287948 110347300221959801492228054171147 (-66833833214383808140039582682)).
  set (q:=mkQ 37934908010186767933815405188180 45118562307430591190547245004967 (-75319364230576819429156912579)).
  set (d:=mkQ 100000000000000000000000000000000 (-179511046631234270175197628844) 83188717594637474857146398).
  assert (ok:GoodOval p q d).
  { unfold GoodOval,Climb,z0,z1,z2,ImageForm.area,ImageForm.volume,ImageForm.inner3,ImageForm.perp,p,q,d.
    cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd]. repeat split;lra. }
  assert (values:
      Across p d 1 10541865509 /\
      Across p d 7 282299118225 /\
      Across p d 9 372845833787 /\
      Across p d 11 463373043019 /\
      Across p d 15 644368969685 /\
      Across p d 17 734837700707 /\
      Across p d 21 915716732076 /\
      Across q d 9 156350375109 /\
      Across q d 11 377639585578 /\
      Across q d 13 598916371742).
  { unfold Across,swing,leftEnd,rightEnd,p,q,d,ClockAlgebra.val.
    cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd]. repeat split;lra. }
  destruct values as [hX1 [hX4 [hX5 [hX6 [hX8 [hX9 [hX11 [hY1 [hY2 hY3]]]]]]]]].
  apply (rival_law 1465%N p q d ok (conj hY1 (conj hY2 hY3))).
  intros w [_ input]. destruct input as [[_ k]|[[f _]|[[f _]|[[_ k]|[[_ k]|[[_ k]|[[f _]|[[_ k]|[[_ k]|[[f _]|[_ k]]]]]]]]]]].
  - subst w. exact (mimic_law _ _ _ _ _ sourceX1_law hX1).
  - discriminate f.
  - discriminate f.
  - subst w. exact (mimic_law _ _ _ _ _ sourceX4_law hX4).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX5_law hX5).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX6_law hX6).
  - discriminate f.
  - subst w. exact (mimic_law _ _ _ _ _ sourceX8_law hX8).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX9_law hX9).
  - discriminate f.
  - subst w. exact (mimic_law _ _ _ _ _ sourceX11_law hX11).
Qed.

Theorem escape11_law : Defeat 1521%N.
Proof.
  set (p:=mkQ 3836646410503165374162329908764 110347417008752893186991777110312 (-63474829693477313223590863760)).
  set (q:=mkQ 37934907958485439561361931378308 45119717587041298523930344872032 (-73946927305836535213898146031)).
  set (d:=mkQ 100000000000000000000000000000000 (-176467080530858054528417454614) 79567469978433425295508002).
  assert (ok:GoodOval p q d).
  { unfold GoodOval,Climb,z0,z1,z2,ImageForm.area,ImageForm.volume,ImageForm.inner3,ImageForm.perp,p,q,d.
    cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd]. repeat split;lra. }
  assert (values:
      Across p d 1 10541865509 /\
      Across p d 9 372845833787 /\
      Across p d 11 463373043019 /\
      Across p d 13 553880752719 /\
      Across p d 15 644368969685 /\
      Across p d 17 734837700707 /\
      Across p d 21 915716732076 /\
      Across q d 9 156350375109 /\
      Across q d 11 377639585578 /\
      Across q d 13 598916371742).
  { unfold Across,swing,leftEnd,rightEnd,p,q,d,ClockAlgebra.val.
    cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd]. repeat split;lra. }
  destruct values as [hX1 [hX5 [hX6 [hX7 [hX8 [hX9 [hX11 [hY1 [hY2 hY3]]]]]]]]].
  apply (rival_law 1521%N p q d ok (conj hY1 (conj hY2 hY3))).
  intros w [_ input]. destruct input as [[_ k]|[[f _]|[[f _]|[[f _]|[[_ k]|[[_ k]|[[_ k]|[[_ k]|[[_ k]|[[f _]|[_ k]]]]]]]]]]].
  - subst w. exact (mimic_law _ _ _ _ _ sourceX1_law hX1).
  - discriminate f.
  - discriminate f.
  - discriminate f.
  - subst w. exact (mimic_law _ _ _ _ _ sourceX5_law hX5).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX6_law hX6).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX7_law hX7).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX8_law hX8).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX9_law hX9).
  - discriminate f.
  - subst w. exact (mimic_law _ _ _ _ _ sourceX11_law hX11).
Qed.

Theorem escape12_law : Defeat 1969%N.
Proof.
  set (p:=mkQ 3836646410495785024924356683379 110346894753142328926269387478008 (-78495970392456480322550869247)).
  set (q:=mkQ 37934908189581184347281171893545 45114551292636332219444089554464 (-80084334772709170520828226753)).
  set (d:=mkQ 100000000000000000000000000000000 (-190079394287461528723395768731) 95754605512438750380289042).
  assert (ok:GoodOval p q d).
  { unfold GoodOval,Climb,z0,z1,z2,ImageForm.area,ImageForm.volume,ImageForm.inner3,ImageForm.perp,p,q,d.
    cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd]. repeat split;lra. }
  assert (values:
      Across p d 1 10541865509 /\
      Across p d 9 372845833787 /\
      Across p d 11 463373043019 /\
      Across p d 15 644368969685 /\
      Across p d 17 734837700707 /\
      Across p d 19 825286952576 /\
      Across p d 21 915716732076 /\
      Across q d 9 156350375109 /\
      Across q d 11 377639585578 /\
      Across q d 13 598916371742).
  { unfold Across,swing,leftEnd,rightEnd,p,q,d,ClockAlgebra.val.
    cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd]. repeat split;lra. }
  destruct values as [hX1 [hX5 [hX6 [hX8 [hX9 [hX10 [hX11 [hY1 [hY2 hY3]]]]]]]]].
  apply (rival_law 1969%N p q d ok (conj hY1 (conj hY2 hY3))).
  intros w [_ input]. destruct input as [[_ k]|[[f _]|[[f _]|[[f _]|[[_ k]|[[_ k]|[[f _]|[[_ k]|[[_ k]|[[_ k]|[_ k]]]]]]]]]]].
  - subst w. exact (mimic_law _ _ _ _ _ sourceX1_law hX1).
  - discriminate f.
  - discriminate f.
  - discriminate f.
  - subst w. exact (mimic_law _ _ _ _ _ sourceX5_law hX5).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX6_law hX6).
  - discriminate f.
  - subst w. exact (mimic_law _ _ _ _ _ sourceX8_law hX8).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX9_law hX9).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX10_law hX10).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX11_law hX11).
Qed.

Theorem escape13_law : Defeat 2017%N.
Proof.
  set (p:=mkQ 3836646410420447697798725591057 110347327876036040225014618023227 (-66038505997230834106602720731)).
  set (q:=mkQ 37934907997902806238561883869770 45118835850529428529364855181117 (-74994406275153539814123831742)).
  set (d:=mkQ 100000000000000000000000000000000 (-178790308091409788231326132709) 82328644441896730929007972).
  assert (ok:GoodOval p q d).
  { unfold GoodOval,Climb,z0,z1,z2,ImageForm.area,ImageForm.volume,ImageForm.inner3,ImageForm.perp,p,q,d.
    cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd]. repeat split;lra. }
  assert (values:
      Across p d 1 10541865509 /\
      Across p d 11 463373043019 /\
      Across p d 13 553880752719 /\
      Across p d 15 644368969685 /\
      Across p d 17 734837700707 /\
      Across p d 19 825286952576 /\
      Across p d 21 915716732076 /\
      Across q d 9 156350375109 /\
      Across q d 11 377639585578 /\
      Across q d 13 598916371742).
  { unfold Across,swing,leftEnd,rightEnd,p,q,d,ClockAlgebra.val.
    cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd]. repeat split;lra. }
  destruct values as [hX1 [hX6 [hX7 [hX8 [hX9 [hX10 [hX11 [hY1 [hY2 hY3]]]]]]]]].
  apply (rival_law 2017%N p q d ok (conj hY1 (conj hY2 hY3))).
  intros w [_ input]. destruct input as [[_ k]|[[f _]|[[f _]|[[f _]|[[f _]|[[_ k]|[[_ k]|[[_ k]|[[_ k]|[[_ k]|[_ k]]]]]]]]]]].
  - subst w. exact (mimic_law _ _ _ _ _ sourceX1_law hX1).
  - discriminate f.
  - discriminate f.
  - discriminate f.
  - discriminate f.
  - subst w. exact (mimic_law _ _ _ _ _ sourceX6_law hX6).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX7_law hX7).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX8_law hX8).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX9_law hX9).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX10_law hX10).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX11_law hX11).
Qed.

Theorem escape14_law : Defeat 1150%N.
Proof.
  set (p:=mkQ 3836646410265118968165379342403 110346977628146739139467461816904 (-76112267120036204926461273571)).
  set (q:=mkQ 37934908152989682313331538435233 45115371128024785004502707814642 (-79110388635159662373786233524)).
  set (d:=mkQ 100000000000000000000000000000000 (-187919264130993853697501014264) 93190943476477472163584305).
  assert (ok:GoodOval p q d).
  { unfold GoodOval,Climb,z0,z1,z2,ImageForm.area,ImageForm.volume,ImageForm.inner3,ImageForm.perp,p,q,d.
    cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd]. repeat split;lra. }
  assert (values:
      Across p d 3 101147140894 /\
      Across p d 5 191732889530 /\
      Across p d 7 282299118225 /\
      Across p d 9 372845833787 /\
      Across p d 11 463373043019 /\
      Across p d 13 553880752719 /\
      Across p d 21 915716732076 /\
      Across q d 9 156350375109 /\
      Across q d 11 377639585578 /\
      Across q d 13 598916371742).
  { unfold Across,swing,leftEnd,rightEnd,p,q,d,ClockAlgebra.val.
    cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd]. repeat split;lra. }
  destruct values as [hX2 [hX3 [hX4 [hX5 [hX6 [hX7 [hX11 [hY1 [hY2 hY3]]]]]]]]].
  apply (rival_law 1150%N p q d ok (conj hY1 (conj hY2 hY3))).
  intros w [_ input]. destruct input as [[f _]|[[_ k]|[[_ k]|[[_ k]|[[_ k]|[[_ k]|[[_ k]|[[f _]|[[f _]|[[f _]|[_ k]]]]]]]]]]].
  - discriminate f.
  - subst w. exact (mimic_law _ _ _ _ _ sourceX2_law hX2).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX3_law hX3).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX4_law hX4).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX5_law hX5).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX6_law hX6).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX7_law hX7).
  - discriminate f.
  - discriminate f.
  - discriminate f.
  - subst w. exact (mimic_law _ _ _ _ _ sourceX11_law hX11).
Qed.

Theorem escape15_law : Defeat 942%N.
Proof.
  set (p:=mkQ 3836646410259700160499005941040 110347303237281171401492600802986 (-66747099366004661125149184269)).
  set (q:=mkQ 37934908008889987280213121430519 45118592136976664642157458582261 (-75283925025022234604048019651)).
  set (d:=mkQ 100000000000000000000000000000000 (-179432449752025782608410348230) 83097603768371396998783992).
  assert (ok:GoodOval p q d).
  { unfold GoodOval,Climb,z0,z1,z2,ImageForm.area,ImageForm.volume,ImageForm.inner3,ImageForm.perp,p,q,d.
    cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd]. repeat split;lra. }
  assert (values:
      Across p d 3 101147140894 /\
      Across p d 5 191732889530 /\
      Across p d 7 282299118225 /\
      Across p d 11 463373043019 /\
      Across p d 15 644368969685 /\
      Across p d 17 734837700707 /\
      Across p d 19 825286952576 /\
      Across q d 9 156350375109 /\
      Across q d 11 377639585578 /\
      Across q d 13 598916371742).
  { unfold Across,swing,leftEnd,rightEnd,p,q,d,ClockAlgebra.val.
    cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd]. repeat split;lra. }
  destruct values as [hX2 [hX3 [hX4 [hX6 [hX8 [hX9 [hX10 [hY1 [hY2 hY3]]]]]]]]].
  apply (rival_law 942%N p q d ok (conj hY1 (conj hY2 hY3))).
  intros w [_ input]. destruct input as [[f _]|[[_ k]|[[_ k]|[[_ k]|[[f _]|[[_ k]|[[f _]|[[_ k]|[[_ k]|[[_ k]|[f _]]]]]]]]]]].
  - discriminate f.
  - subst w. exact (mimic_law _ _ _ _ _ sourceX2_law hX2).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX3_law hX3).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX4_law hX4).
  - discriminate f.
  - subst w. exact (mimic_law _ _ _ _ _ sourceX6_law hX6).
  - discriminate f.
  - subst w. exact (mimic_law _ _ _ _ _ sourceX8_law hX8).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX9_law hX9).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX10_law hX10).
  - discriminate f.
Qed.

Theorem escape16_law : Defeat 1934%N.
Proof.
  set (p:=mkQ 3836646410200908819972990067652 110347621981020431338657446975245 (-57579418196585049581229757434)).
  set (q:=mkQ 37934907867783808193132310272028 45121745224867415156194803779298 (-71538152722446610408803215966)).
  set (d:=mkQ 100000000000000000000000000000000 (-171124597167111204820397767627) 73214279434533598554477426).
  assert (ok:GoodOval p q d).
  { unfold GoodOval,Climb,z0,z1,z2,ImageForm.area,ImageForm.volume,ImageForm.inner3,ImageForm.perp,p,q,d.
    cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd]. repeat split;lra. }
  assert (values:
      Across p d 3 101147140894 /\
      Across p d 5 191732889530 /\
      Across p d 7 282299118225 /\
      Across p d 15 644368969685 /\
      Across p d 17 734837700707 /\
      Across p d 19 825286952576 /\
      Across p d 21 915716732076 /\
      Across q d 9 156350375109 /\
      Across q d 11 377639585578 /\
      Across q d 13 598916371742).
  { unfold Across,swing,leftEnd,rightEnd,p,q,d,ClockAlgebra.val.
    cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd]. repeat split;lra. }
  destruct values as [hX2 [hX3 [hX4 [hX8 [hX9 [hX10 [hX11 [hY1 [hY2 hY3]]]]]]]]].
  apply (rival_law 1934%N p q d ok (conj hY1 (conj hY2 hY3))).
  intros w [_ input]. destruct input as [[f _]|[[_ k]|[[_ k]|[[_ k]|[[f _]|[[f _]|[[f _]|[[_ k]|[[_ k]|[[_ k]|[_ k]]]]]]]]]]].
  - discriminate f.
  - subst w. exact (mimic_law _ _ _ _ _ sourceX2_law hX2).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX3_law hX3).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX4_law hX4).
  - discriminate f.
  - discriminate f.
  - discriminate f.
  - subst w. exact (mimic_law _ _ _ _ _ sourceX8_law hX8).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX9_law hX9).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX10_law hX10).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX11_law hX11).
Qed.
