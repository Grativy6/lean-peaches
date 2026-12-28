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



Theorem escape25_law : Defeat 1017%N.
Proof.
  set (p:=mkQ 3836646410439555179640802509047 110347423701253899455225948592225 (-63282304865228874586928901020)).
  set (q:=mkQ 37934907955575324290135153763955 45119783801038176147510514804017 (-73868263458392291750344616273)).
  set (d:=mkQ 100000000000000000000000000000000 (-176292616364120953740089551029) 79363243775876430513750969).
  assert (ok:GoodOval p q d).
  { unfold GoodOval,Climb,z0,z1,z2,ImageForm.area,ImageForm.volume,ImageForm.inner3,ImageForm.perp,p,q,d.
    cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd]. repeat split;lra. }
  assert (values:
      Across p d 1 10541865509 /\
      Across p d 7 282299118225 /\
      Across p d 9 372845833787 /\
      Across p d 11 463373043019 /\
      Across p d 13 553880752719 /\
      Across p d 15 644368969685 /\
      Across p d 17 734837700707 /\
      Across p d 19 825286952576 /\
      Across q d 9 156350375109 /\
      Across q d 11 377639585578 /\
      Across q d 13 598916371742).
  { unfold Across,swing,leftEnd,rightEnd,p,q,d,ClockAlgebra.val.
    cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd]. repeat split;lra. }
  destruct values as [hX1 [hX4 [hX5 [hX6 [hX7 [hX8 [hX9 [hX10 [hY1 [hY2 hY3]]]]]]]]]].
  apply (rival_law 1017%N p q d ok (conj hY1 (conj hY2 hY3))).
  intros w [_ input]. destruct input as [[_ k]|[[f _]|[[f _]|[[_ k]|[[_ k]|[[_ k]|[[_ k]|[[_ k]|[[_ k]|[[_ k]|[f _]]]]]]]]]]].
  - subst w. exact (mimic_law _ _ _ _ _ sourceX1_law hX1).
  - discriminate f.
  - discriminate f.
  - subst w. exact (mimic_law _ _ _ _ _ sourceX4_law hX4).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX5_law hX5).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX6_law hX6).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX7_law hX7).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX8_law hX8).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX9_law hX9).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX10_law hX10).
  - discriminate f.
Qed.

Theorem escape26_law : Defeat 510%N.
Proof.
  set (p:=mkQ 3836646410273639524849617022617 110347398300644516657381427353536 (-64012875180819645200878032058)).
  set (q:=mkQ 37934907966848303433324426100399 45119532531357817720449604396245 (-74166762245324174824333104507)).
  set (d:=mkQ 100000000000000000000000000000000 (-176954668619747014224316191510) 80152612110725419136824150).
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
      Across p d 15 644368969685 /\
      Across p d 17 734837700707 /\
      Across q d 9 156350375109 /\
      Across q d 11 377639585578 /\
      Across q d 13 598916371742).
  { unfold Across,swing,leftEnd,rightEnd,p,q,d,ClockAlgebra.val.
    cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd]. repeat split;lra. }
  destruct values as [hX2 [hX3 [hX4 [hX5 [hX6 [hX7 [hX8 [hX9 [hY1 [hY2 hY3]]]]]]]]]].
  apply (rival_law 510%N p q d ok (conj hY1 (conj hY2 hY3))).
  intros w [_ input]. destruct input as [[f _]|[[_ k]|[[_ k]|[[_ k]|[[_ k]|[[_ k]|[[_ k]|[[_ k]|[[_ k]|[[f _]|[f _]]]]]]]]]]].
  - discriminate f.
  - subst w. exact (mimic_law _ _ _ _ _ sourceX2_law hX2).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX3_law hX3).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX4_law hX4).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX5_law hX5).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX6_law hX6).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX7_law hX7).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX8_law hX8).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX9_law hX9).
  - discriminate f.
  - discriminate f.
Qed.

Theorem escape27_law : Defeat 894%N.
Proof.
  set (p:=mkQ 3836646410279198590766733295742 110347568579402027395276943469872 (-59115315562818364581627521064)).
  set (q:=mkQ 37934907891483974675380606317849 45121216973518924880037296262263 (-72165695110616021762506964448)).
  set (d:=mkQ 100000000000000000000000000000000 (-172516448311249491192538155632) 74873832328767612061701330).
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
      Across p d 17 734837700707 /\
      Across p d 19 825286952576 /\
      Across q d 9 156350375109 /\
      Across q d 11 377639585578 /\
      Across q d 13 598916371742).
  { unfold Across,swing,leftEnd,rightEnd,p,q,d,ClockAlgebra.val.
    cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd]. repeat split;lra. }
  destruct values as [hX2 [hX3 [hX4 [hX5 [hX6 [hX7 [hX9 [hX10 [hY1 [hY2 hY3]]]]]]]]]].
  apply (rival_law 894%N p q d ok (conj hY1 (conj hY2 hY3))).
  intros w [_ input]. destruct input as [[f _]|[[_ k]|[[_ k]|[[_ k]|[[_ k]|[[_ k]|[[_ k]|[[f _]|[[_ k]|[[_ k]|[f _]]]]]]]]]]].
  - discriminate f.
  - subst w. exact (mimic_law _ _ _ _ _ sourceX2_law hX2).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX3_law hX3).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX4_law hX4).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX5_law hX5).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX6_law hX6).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX7_law hX7).
  - discriminate f.
  - subst w. exact (mimic_law _ _ _ _ _ sourceX9_law hX9).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX10_law hX10).
  - discriminate f.
Qed.

Theorem escape28_law : Defeat 1018%N.
Proof.
  set (p:=mkQ 3836646410173041422447777668535 110347282454714373464818970253450 (-67344889268882246797598931381)).
  set (q:=mkQ 37934908018057126447286113022873 45118386537588819408266299235722 (-75528173146594617040089921771)).
  set (d:=mkQ 100000000000000000000000000000000 (-179974170273008614350194585013) 83739938793343298680129540).
  assert (ok:GoodOval p q d).
  { unfold GoodOval,Climb,z0,z1,z2,ImageForm.area,ImageForm.volume,ImageForm.inner3,ImageForm.perp,p,q,d.
    cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd]. repeat split;lra. }
  assert (values:
      Across p d 3 101147140894 /\
      Across p d 7 282299118225 /\
      Across p d 9 372845833787 /\
      Across p d 11 463373043019 /\
      Across p d 13 553880752719 /\
      Across p d 15 644368969685 /\
      Across p d 17 734837700707 /\
      Across p d 19 825286952576 /\
      Across q d 9 156350375109 /\
      Across q d 11 377639585578 /\
      Across q d 13 598916371742).
  { unfold Across,swing,leftEnd,rightEnd,p,q,d,ClockAlgebra.val.
    cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd]. repeat split;lra. }
  destruct values as [hX2 [hX4 [hX5 [hX6 [hX7 [hX8 [hX9 [hX10 [hY1 [hY2 hY3]]]]]]]]]].
  apply (rival_law 1018%N p q d ok (conj hY1 (conj hY2 hY3))).
  intros w [_ input]. destruct input as [[f _]|[[_ k]|[[f _]|[[_ k]|[[_ k]|[[_ k]|[[_ k]|[[_ k]|[[_ k]|[[_ k]|[f _]]]]]]]]]]].
  - discriminate f.
  - subst w. exact (mimic_law _ _ _ _ _ sourceX2_law hX2).
  - discriminate f.
  - subst w. exact (mimic_law _ _ _ _ _ sourceX4_law hX4).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX5_law hX5).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX6_law hX6).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX7_law hX7).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX8_law hX8).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX9_law hX9).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX10_law hX10).
  - discriminate f.
Qed.

Theorem escape29_law : Defeat 1978%N.
Proof.
  set (p:=mkQ 3836646410088545711168518633988 110347492181217515484068375974044 (-61312769080128101852476990185)).
  set (q:=mkQ 37934907925198726580432724775336 45120461196423113500331231039837 (-73063542636490167084704466417)).
  set (d:=mkQ 100000000000000000000000000000000 (-174507795998785610844914225388) 77236076688886642571612133).
  assert (ok:GoodOval p q d).
  { unfold GoodOval,Climb,z0,z1,z2,ImageForm.area,ImageForm.volume,ImageForm.inner3,ImageForm.perp,p,q,d.
    cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd]. repeat split;lra. }
  assert (values:
      Across p d 3 101147140894 /\
      Across p d 7 282299118225 /\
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
  destruct values as [hX2 [hX4 [hX5 [hX6 [hX8 [hX9 [hX10 [hX11 [hY1 [hY2 hY3]]]]]]]]]].
  apply (rival_law 1978%N p q d ok (conj hY1 (conj hY2 hY3))).
  intros w [_ input]. destruct input as [[f _]|[[_ k]|[[f _]|[[_ k]|[[_ k]|[[_ k]|[[f _]|[[_ k]|[[_ k]|[[_ k]|[_ k]]]]]]]]]]].
  - discriminate f.
  - subst w. exact (mimic_law _ _ _ _ _ sourceX2_law hX2).
  - discriminate f.
  - subst w. exact (mimic_law _ _ _ _ _ sourceX4_law hX4).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX5_law hX5).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX6_law hX6).
  - discriminate f.
  - subst w. exact (mimic_law _ _ _ _ _ sourceX8_law hX8).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX9_law hX9).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX10_law hX10).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX11_law hX11).
Qed.

Theorem escape30_law : Defeat 2034%N.
Proof.
  set (p:=mkQ 3836646409994982398411735355963 110347595498411387067573718343965 (-58341191997294275764173323649)).
  set (q:=mkQ 37934907879462607235853856840363 45121483226522649216957411353540 (-71849401928087972090231735880)).
  set (d:=mkQ 100000000000000000000000000000000 (-171814919734988675598091560228) 74032627375843399364394189).
  assert (ok:GoodOval p q d).
  { unfold GoodOval,Climb,z0,z1,z2,ImageForm.area,ImageForm.volume,ImageForm.inner3,ImageForm.perp,p,q,d.
    cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd]. repeat split;lra. }
  assert (values:
      Across p d 3 101147140894 /\
      Across p d 9 372845833787 /\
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
  destruct values as [hX2 [hX5 [hX6 [hX7 [hX8 [hX9 [hX10 [hX11 [hY1 [hY2 hY3]]]]]]]]]].
  apply (rival_law 2034%N p q d ok (conj hY1 (conj hY2 hY3))).
  intros w [_ input]. destruct input as [[f _]|[[_ k]|[[f _]|[[f _]|[[_ k]|[[_ k]|[[_ k]|[[_ k]|[[_ k]|[[_ k]|[_ k]]]]]]]]]]].
  - discriminate f.
  - subst w. exact (mimic_law _ _ _ _ _ sourceX2_law hX2).
  - discriminate f.
  - discriminate f.
  - subst w. exact (mimic_law _ _ _ _ _ sourceX5_law hX5).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX6_law hX6).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX7_law hX7).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX8_law hX8).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX9_law hX9).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX10_law hX10).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX11_law hX11).
Qed.

Theorem escape31_law : Defeat 2044%N.
Proof.
  set (p:=mkQ 3836646409194914493521243076073 110346930828336838776191725448308 (-77458568795772827505289700553)).
  set (q:=mkQ 37934908173555969810465160194273 45114908095293726684867260081478 (-79660468044223603559860942258)).
  set (d:=mkQ 100000000000000000000000000000000 (-189139281342158151197386235484) 94632602349249314217803836).
  assert (ok:GoodOval p q d).
  { unfold GoodOval,Climb,z0,z1,z2,ImageForm.area,ImageForm.volume,ImageForm.inner3,ImageForm.perp,p,q,d.
    cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd]. repeat split;lra. }
  assert (values:
      Across p d 5 191732889530 /\
      Across p d 7 282299118225 /\
      Across p d 9 372845833787 /\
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
  destruct values as [hX3 [hX4 [hX5 [hX6 [hX7 [hX8 [hX9 [hX10 [hX11 [hY1 [hY2 hY3]]]]]]]]]]].
  apply (rival_law 2044%N p q d ok (conj hY1 (conj hY2 hY3))).
  intros w [_ input]. destruct input as [[f _]|[[f _]|[[_ k]|[[_ k]|[[_ k]|[[_ k]|[[_ k]|[[_ k]|[[_ k]|[[_ k]|[_ k]]]]]]]]]]].
  - discriminate f.
  - discriminate f.
  - subst w. exact (mimic_law _ _ _ _ _ sourceX3_law hX3).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX4_law hX4).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX5_law hX5).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX6_law hX6).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX7_law hX7).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX8_law hX8).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX9_law hX9).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX10_law hX10).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX11_law hX11).
Qed.
