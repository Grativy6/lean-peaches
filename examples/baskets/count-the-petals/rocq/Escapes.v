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



Theorem escape1_law : Defeat 903%N.
Proof.
  set (p:=mkQ 3836646410565224333016946544318 110346894110159000225580608456059 (-78514316436126803667989915300)).
  set (q:=mkQ 37934908190007574567134024238412 45114544976447042510543755662876 (-80091828362880413610585245978)).
  set (d:=mkQ 100000000000000000000000000000000 (-190096032317353068165043411621) 95783396585513618200378306).
  assert (ok:GoodOval p q d).
  { unfold GoodOval,Climb,z0,z1,z2,ImageForm.area,ImageForm.volume,ImageForm.inner3,ImageForm.perp,p,q,d.
    cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd]. repeat split;lra. }
  assert (values:
      Across p d 1 10541865509 /\
      Across p d 3 101147140894 /\
      Across p d 5 191732889530 /\
      Across p d 15 644368969685 /\
      Across p d 17 734837700707 /\
      Across p d 19 825286952576 /\
      Across q d 9 156350375109 /\
      Across q d 11 377639585578 /\
      Across q d 13 598916371742).
  { unfold Across,swing,leftEnd,rightEnd,p,q,d,ClockAlgebra.val.
    cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd]. repeat split;lra. }
  destruct values as [hX1 [hX2 [hX3 [hX8 [hX9 [hX10 [hY1 [hY2 hY3]]]]]]]].
  apply (rival_law 903%N p q d ok (conj hY1 (conj hY2 hY3))).
  intros w [_ input]. destruct input as [[_ k]|[[_ k]|[[_ k]|[[f _]|[[f _]|[[f _]|[[f _]|[[_ k]|[[_ k]|[[_ k]|[f _]]]]]]]]]]].
  - subst w. exact (mimic_law _ _ _ _ _ sourceX1_law hX1).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX2_law hX2).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX3_law hX3).
  - discriminate f.
  - discriminate f.
  - discriminate f.
  - discriminate f.
  - subst w. exact (mimic_law _ _ _ _ _ sourceX8_law hX8).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX9_law hX9).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX10_law hX10).
  - discriminate f.
Qed.

Theorem escape2_law : Defeat 1415%N.
Proof.
  set (p:=mkQ 3836646410503692990813949224801 110346894517782501063880561747394 (-78502631033708439629210753332)).
  set (q:=mkQ 37934908189766527929957688812794 45114548997753187039717314261880 (-80087055360153314453407591351)).
  set (d:=mkQ 100000000000000000000000000000000 (-190085438581890312420996945527) 95766969733459164643402651).
  assert (ok:GoodOval p q d).
  { unfold GoodOval,Climb,z0,z1,z2,ImageForm.area,ImageForm.volume,ImageForm.inner3,ImageForm.perp,p,q,d.
    cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd]. repeat split;lra. }
  assert (values:
      Across p d 1 10541865509 /\
      Across p d 3 101147140894 /\
      Across p d 5 191732889530 /\
      Across p d 15 644368969685 /\
      Across p d 17 734837700707 /\
      Across p d 21 915716732076 /\
      Across q d 9 156350375109 /\
      Across q d 11 377639585578 /\
      Across q d 13 598916371742).
  { unfold Across,swing,leftEnd,rightEnd,p,q,d,ClockAlgebra.val.
    cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd]. repeat split;lra. }
  destruct values as [hX1 [hX2 [hX3 [hX8 [hX9 [hX11 [hY1 [hY2 hY3]]]]]]]].
  apply (rival_law 1415%N p q d ok (conj hY1 (conj hY2 hY3))).
  intros w [_ input]. destruct input as [[_ k]|[[_ k]|[[_ k]|[[f _]|[[f _]|[[f _]|[[f _]|[[_ k]|[[_ k]|[[f _]|[_ k]]]]]]]]]]].
  - subst w. exact (mimic_law _ _ _ _ _ sourceX1_law hX1).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX2_law hX2).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX3_law hX3).
  - discriminate f.
  - discriminate f.
  - discriminate f.
  - discriminate f.
  - subst w. exact (mimic_law _ _ _ _ _ sourceX8_law hX8).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX9_law hX9).
  - discriminate f.
  - subst w. exact (mimic_law _ _ _ _ _ sourceX11_law hX11).
Qed.

Theorem escape3_law : Defeat 1799%N.
Proof.
  set (p:=mkQ 3836646410445327238495286002436 110347296314868392818540512847669 (-66946176462204342920824512555)).
  set (q:=mkQ 37934908011922849933171092242234 45118523668010203943596744503524 (-75365266211284398613397893885)).
  set (d:=mkQ 100000000000000000000000000000000 (-179612854765094882615954956514) 83310264257721499645991832).
  assert (ok:GoodOval p q d).
  { unfold GoodOval,Climb,z0,z1,z2,ImageForm.area,ImageForm.volume,ImageForm.inner3,ImageForm.perp,p,q,d.
    cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd]. repeat split;lra. }
  assert (values:
      Across p d 1 10541865509 /\
      Across p d 3 101147140894 /\
      Across p d 5 191732889530 /\
      Across p d 17 734837700707 /\
      Across p d 19 825286952576 /\
      Across p d 21 915716732076 /\
      Across q d 9 156350375109 /\
      Across q d 11 377639585578 /\
      Across q d 13 598916371742).
  { unfold Across,swing,leftEnd,rightEnd,p,q,d,ClockAlgebra.val.
    cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd]. repeat split;lra. }
  destruct values as [hX1 [hX2 [hX3 [hX9 [hX10 [hX11 [hY1 [hY2 hY3]]]]]]]].
  apply (rival_law 1799%N p q d ok (conj hY1 (conj hY2 hY3))).
  intros w [_ input]. destruct input as [[_ k]|[[_ k]|[[_ k]|[[f _]|[[f _]|[[f _]|[[f _]|[[f _]|[[_ k]|[[_ k]|[_ k]]]]]]]]]]].
  - subst w. exact (mimic_law _ _ _ _ _ sourceX1_law hX1).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX2_law hX2).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX3_law hX3).
  - discriminate f.
  - discriminate f.
  - discriminate f.
  - discriminate f.
  - discriminate f.
  - subst w. exact (mimic_law _ _ _ _ _ sourceX9_law hX9).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX10_law hX10).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX11_law hX11).
Qed.

Theorem escape4_law : Defeat 1419%N.
Proof.
  set (p:=mkQ 3836646410440054733771059825328 110347496165236168553229377363252 (-61198080901549139522743609970)).
  set (q:=mkQ 37934907923495034601422178831440 45120500638605794810634594587394 (-73016682316838316683182599654)).
  set (d:=mkQ 100000000000000000000000000000000 (-174403870792901318223431341994) 77116288183460096776923228).
  assert (ok:GoodOval p q d).
  { unfold GoodOval,Climb,z0,z1,z2,ImageForm.area,ImageForm.volume,ImageForm.inner3,ImageForm.perp,p,q,d.
    cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd]. repeat split;lra. }
  assert (values:
      Across p d 1 10541865509 /\
      Across p d 3 101147140894 /\
      Across p d 7 282299118225 /\
      Across p d 15 644368969685 /\
      Across p d 17 734837700707 /\
      Across p d 21 915716732076 /\
      Across q d 9 156350375109 /\
      Across q d 11 377639585578 /\
      Across q d 13 598916371742).
  { unfold Across,swing,leftEnd,rightEnd,p,q,d,ClockAlgebra.val.
    cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd]. repeat split;lra. }
  destruct values as [hX1 [hX2 [hX4 [hX8 [hX9 [hX11 [hY1 [hY2 hY3]]]]]]]].
  apply (rival_law 1419%N p q d ok (conj hY1 (conj hY2 hY3))).
  intros w [_ input]. destruct input as [[_ k]|[[_ k]|[[f _]|[[_ k]|[[f _]|[[f _]|[[f _]|[[_ k]|[[_ k]|[[f _]|[_ k]]]]]]]]]]].
  - subst w. exact (mimic_law _ _ _ _ _ sourceX1_law hX1).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX2_law hX2).
  - discriminate f.
  - subst w. exact (mimic_law _ _ _ _ _ sourceX4_law hX4).
  - discriminate f.
  - discriminate f.
  - discriminate f.
  - subst w. exact (mimic_law _ _ _ _ _ sourceX8_law hX8).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX9_law hX9).
  - discriminate f.
  - subst w. exact (mimic_law _ _ _ _ _ sourceX11_law hX11).
Qed.

Theorem escape5_law : Defeat 1929%N.
Proof.
  set (p:=mkQ 3836646410446904897985954767666 110347371940795318116189258126169 (-64771062413537768160597508919)).
  set (q:=mkQ 37934907978431434701908740517004 45119271767066034175446365254551 (-74476548205218002982477583611)).
  set (d:=mkQ 100000000000000000000000000000000 (-177641740809160239088020336500) 80964561521462826564552812).
  assert (ok:GoodOval p q d).
  { unfold GoodOval,Climb,z0,z1,z2,ImageForm.area,ImageForm.volume,ImageForm.inner3,ImageForm.perp,p,q,d.
    cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd]. repeat split;lra. }
  assert (values:
      Across p d 1 10541865509 /\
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
  destruct values as [hX1 [hX4 [hX8 [hX9 [hX10 [hX11 [hY1 [hY2 hY3]]]]]]]].
  apply (rival_law 1929%N p q d ok (conj hY1 (conj hY2 hY3))).
  intros w [_ input]. destruct input as [[_ k]|[[f _]|[[f _]|[[_ k]|[[f _]|[[f _]|[[f _]|[[_ k]|[[_ k]|[[_ k]|[_ k]]]]]]]]]]].
  - subst w. exact (mimic_law _ _ _ _ _ sourceX1_law hX1).
  - discriminate f.
  - discriminate f.
  - subst w. exact (mimic_law _ _ _ _ _ sourceX4_law hX4).
  - discriminate f.
  - discriminate f.
  - discriminate f.
  - subst w. exact (mimic_law _ _ _ _ _ sourceX8_law hX8).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX9_law hX9).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX10_law hX10).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX11_law hX11).
Qed.

Theorem escape6_law : Defeat 1087%N.
Proof.
  set (p:=mkQ 3836646410455768224443212976064 110347199281240505862504528019287 (-69737024814416712299820358389)).
  set (q:=mkQ 37934908054938667678311872817781 45117563794822146300959635916290 (-76505562200496776019063500931)).
  set (d:=mkQ 100000000000000000000000000000000 (-182141956362022666439817985890) 86322720586034825756775531).
  assert (ok:GoodOval p q d).
  { unfold GoodOval,Climb,z0,z1,z2,ImageForm.area,ImageForm.volume,ImageForm.inner3,ImageForm.perp,p,q,d.
    cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd]. repeat split;lra. }
  assert (values:
      Across p d 1 10541865509 /\
      Across p d 3 101147140894 /\
      Across p d 5 191732889530 /\
      Across p d 7 282299118225 /\
      Across p d 9 372845833787 /\
      Across p d 11 463373043019 /\
      Across p d 21 915716732076 /\
      Across q d 9 156350375109 /\
      Across q d 11 377639585578 /\
      Across q d 13 598916371742).
  { unfold Across,swing,leftEnd,rightEnd,p,q,d,ClockAlgebra.val.
    cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd]. repeat split;lra. }
  destruct values as [hX1 [hX2 [hX3 [hX4 [hX5 [hX6 [hX11 [hY1 [hY2 hY3]]]]]]]]].
  apply (rival_law 1087%N p q d ok (conj hY1 (conj hY2 hY3))).
  intros w [_ input]. destruct input as [[_ k]|[[_ k]|[[_ k]|[[_ k]|[[_ k]|[[_ k]|[[f _]|[[f _]|[[f _]|[[f _]|[_ k]]]]]]]]]]].
  - subst w. exact (mimic_law _ _ _ _ _ sourceX1_law hX1).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX2_law hX2).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX3_law hX3).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX4_law hX4).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX5_law hX5).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX6_law hX6).
  - discriminate f.
  - discriminate f.
  - discriminate f.
  - discriminate f.
  - subst w. exact (mimic_law _ _ _ _ _ sourceX11_law hX11).
Qed.

Theorem escape7_law : Defeat 1135%N.
Proof.
  set (p:=mkQ 3836646410453276773855670681439 110347435156793374820313405066697 (-62952775692855308567165074069)).
  set (q:=mkQ 37934907950541876619456484149063 45119897135755397399698155890672 (-73733622631943180807859629821)).
  set (d:=mkQ 100000000000000000000000000000000 (-175993997491920931780510810084) 79010404733350577123746395).
  assert (ok:GoodOval p q d).
  { unfold GoodOval,Climb,z0,z1,z2,ImageForm.area,ImageForm.volume,ImageForm.inner3,ImageForm.perp,p,q,d.
    cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd]. repeat split;lra. }
  assert (values:
      Across p d 1 10541865509 /\
      Across p d 3 101147140894 /\
      Across p d 5 191732889530 /\
      Across p d 7 282299118225 /\
      Across p d 11 463373043019 /\
      Across p d 13 553880752719 /\
      Across p d 21 915716732076 /\
      Across q d 9 156350375109 /\
      Across q d 11 377639585578 /\
      Across q d 13 598916371742).
  { unfold Across,swing,leftEnd,rightEnd,p,q,d,ClockAlgebra.val.
    cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd]. repeat split;lra. }
  destruct values as [hX1 [hX2 [hX3 [hX4 [hX6 [hX7 [hX11 [hY1 [hY2 hY3]]]]]]]]].
  apply (rival_law 1135%N p q d ok (conj hY1 (conj hY2 hY3))).
  intros w [_ input]. destruct input as [[_ k]|[[_ k]|[[_ k]|[[_ k]|[[f _]|[[_ k]|[[_ k]|[[f _]|[[f _]|[[f _]|[_ k]]]]]]]]]]].
  - subst w. exact (mimic_law _ _ _ _ _ sourceX1_law hX1).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX2_law hX2).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX3_law hX3).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX4_law hX4).
  - discriminate f.
  - subst w. exact (mimic_law _ _ _ _ _ sourceX6_law hX6).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX7_law hX7).
  - discriminate f.
  - discriminate f.
  - discriminate f.
  - subst w. exact (mimic_law _ _ _ _ _ sourceX11_law hX11).
Qed.

Theorem escape8_law : Defeat 1147%N.
Proof.
  set (p:=mkQ 3836646410446791081489221229238 110347014454063540312272869242871 (-75053048293446494615545186362)).
  set (q:=mkQ 37934908136706630350329379948454 45115735429620476138821927150137 (-78677608067932026116564820027)).
  set (d:=mkQ 100000000000000000000000000000000 (-186959390557416513458148678133) 92050299903542402262645113).
  assert (ok:GoodOval p q d).
  { unfold GoodOval,Climb,z0,z1,z2,ImageForm.area,ImageForm.volume,ImageForm.inner3,ImageForm.perp,p,q,d.
    cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd]. repeat split;lra. }
  assert (values:
      Across p d 1 10541865509 /\
      Across p d 3 101147140894 /\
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
  destruct values as [hX1 [hX2 [hX4 [hX5 [hX6 [hX7 [hX11 [hY1 [hY2 hY3]]]]]]]]].
  apply (rival_law 1147%N p q d ok (conj hY1 (conj hY2 hY3))).
  intros w [_ input]. destruct input as [[_ k]|[[_ k]|[[f _]|[[_ k]|[[_ k]|[[_ k]|[[_ k]|[[f _]|[[f _]|[[f _]|[_ k]]]]]]]]]]].
  - subst w. exact (mimic_law _ _ _ _ _ sourceX1_law hX1).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX2_law hX2).
  - discriminate f.
  - subst w. exact (mimic_law _ _ _ _ _ sourceX4_law hX4).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX5_law hX5).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX6_law hX6).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX7_law hX7).
  - discriminate f.
  - discriminate f.
  - discriminate f.
  - subst w. exact (mimic_law _ _ _ _ _ sourceX11_law hX11).
Qed.
