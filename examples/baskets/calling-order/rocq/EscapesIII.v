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



Theorem escape17_law : Defeat 1402%N.
Proof.
  set (p:=mkQ 3836646410092372655150523768344 110347482919105114038840259618629 (-61579157506047157160593621521)).
  set (q:=mkQ 37934907929312993186527555332625 45120369575522049362269353849168 (-73172384509826384825517438518)).
  set (d:=mkQ 100000000000000000000000000000000 (-174749201158760728094023547260) 77524141987462046865374084).
  assert (ok:GoodOval p q d).
  { unfold GoodOval,Climb,z0,z1,z2,ImageForm.area,ImageForm.volume,ImageForm.inner3,ImageForm.perp,p,q,d.
    cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd]. repeat split;lra. }
  assert (values:
      Across p d 3 101147140894 /\
      Across p d 7 282299118225 /\
      Across p d 9 372845833787 /\
      Across p d 11 463373043019 /\
      Across p d 13 553880752719 /\
      Across p d 17 734837700707 /\
      Across p d 21 915716732076 /\
      Across q d 9 156350375109 /\
      Across q d 11 377639585578 /\
      Across q d 13 598916371742).
  { unfold Across,swing,leftEnd,rightEnd,p,q,d,ClockAlgebra.val.
    cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd]. repeat split;lra. }
  destruct values as [hX2 [hX4 [hX5 [hX6 [hX7 [hX9 [hX11 [hY1 [hY2 hY3]]]]]]]]].
  apply (rival_law 1402%N p q d ok (conj hY1 (conj hY2 hY3))).
  intros w [_ input]. destruct input as [[f _]|[[_ k]|[[f _]|[[_ k]|[[_ k]|[[_ k]|[[_ k]|[[f _]|[[_ k]|[[f _]|[_ k]]]]]]]]]]].
  - discriminate f.
  - subst w. exact (mimic_law _ _ _ _ _ sourceX2_law hX2).
  - discriminate f.
  - subst w. exact (mimic_law _ _ _ _ _ sourceX4_law hX4).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX5_law hX5).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX6_law hX6).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX7_law hX7).
  - discriminate f.
  - subst w. exact (mimic_law _ _ _ _ _ sourceX9_law hX9).
  - discriminate f.
  - subst w. exact (mimic_law _ _ _ _ _ sourceX11_law hX11).
Qed.

Theorem escape18_law : Defeat 255%N.
Proof.
  set (p:=mkQ 3836646410517225116239204364674 110346893877856813464716991426992 (-78520986076809578054630950562)).
  set (q:=mkQ 37934908190228703058840793070671 45114542679258815416319269457736 (-80094549243327420256401053475)).
  set (d:=mkQ 100000000000000000000000000000000 (-190102081677567878385797854062) 95798000606119166890701820).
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
      Across p d 13 553880752719 /\
      Across p d 15 644368969685 /\
      Across q d 9 156350375109 /\
      Across q d 11 377639585578 /\
      Across q d 13 598916371742).
  { unfold Across,swing,leftEnd,rightEnd,p,q,d,ClockAlgebra.val.
    cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd]. repeat split;lra. }
  destruct values as [hX1 [hX2 [hX3 [hX4 [hX5 [hX6 [hX7 [hX8 [hY1 [hY2 hY3]]]]]]]]]].
  apply (rival_law 255%N p q d ok (conj hY1 (conj hY2 hY3))).
  intros w [_ input]. destruct input as [[_ k]|[[_ k]|[[_ k]|[[_ k]|[[_ k]|[[_ k]|[[_ k]|[[_ k]|[[f _]|[[f _]|[f _]]]]]]]]]]].
  - subst w. exact (mimic_law _ _ _ _ _ sourceX1_law hX1).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX2_law hX2).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX3_law hX3).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX4_law hX4).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX5_law hX5).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX6_law hX6).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX7_law hX7).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX8_law hX8).
  - discriminate f.
  - discriminate f.
  - discriminate f.
Qed.

Theorem escape19_law : Defeat 383%N.
Proof.
  set (p:=mkQ 3836646410466183201434577045849 110346894169446785499953959508370 (-78512636278534327364792620486)).
  set (q:=mkQ 37934908190019127020041453845220 45114545553622533073198274591746 (-80091140134100077136531190150)).
  set (d:=mkQ 100000000000000000000000000000000 (-190094510501951808970555110856) 95783926395494901536440817).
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
      Across p d 13 553880752719 /\
      Across p d 17 734837700707 /\
      Across q d 9 156350375109 /\
      Across q d 11 377639585578 /\
      Across q d 13 598916371742).
  { unfold Across,swing,leftEnd,rightEnd,p,q,d,ClockAlgebra.val.
    cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd]. repeat split;lra. }
  destruct values as [hX1 [hX2 [hX3 [hX4 [hX5 [hX6 [hX7 [hX9 [hY1 [hY2 hY3]]]]]]]]]].
  apply (rival_law 383%N p q d ok (conj hY1 (conj hY2 hY3))).
  intros w [_ input]. destruct input as [[_ k]|[[_ k]|[[_ k]|[[_ k]|[[_ k]|[[_ k]|[[_ k]|[[f _]|[[_ k]|[[f _]|[f _]]]]]]]]]]].
  - subst w. exact (mimic_law _ _ _ _ _ sourceX1_law hX1).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX2_law hX2).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX3_law hX3).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX4_law hX4).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX5_law hX5).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX6_law hX6).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX7_law hX7).
  - discriminate f.
  - subst w. exact (mimic_law _ _ _ _ _ sourceX9_law hX9).
  - discriminate f.
  - discriminate f.
Qed.

Theorem escape20_law : Defeat 639%N.
Proof.
  set (p:=mkQ 3836646410454517978055534025779 110347455516177030429484041778928 (-62367190567903860608165639525)).
  set (q:=mkQ 37934907941562089430722059865892 45120098538065784748354110118436 (-73494360542978905437549634811)).
  set (d:=mkQ 100000000000000000000000000000000 (-175463335572624474160791482729) 78381195715809628754729072).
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
      Across p d 13 553880752719 /\
      Across p d 19 825286952576 /\
      Across q d 9 156350375109 /\
      Across q d 11 377639585578 /\
      Across q d 13 598916371742).
  { unfold Across,swing,leftEnd,rightEnd,p,q,d,ClockAlgebra.val.
    cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd]. repeat split;lra. }
  destruct values as [hX1 [hX2 [hX3 [hX4 [hX5 [hX6 [hX7 [hX10 [hY1 [hY2 hY3]]]]]]]]]].
  apply (rival_law 639%N p q d ok (conj hY1 (conj hY2 hY3))).
  intros w [_ input]. destruct input as [[_ k]|[[_ k]|[[_ k]|[[_ k]|[[_ k]|[[_ k]|[[_ k]|[[f _]|[[f _]|[[_ k]|[f _]]]]]]]]]]].
  - subst w. exact (mimic_law _ _ _ _ _ sourceX1_law hX1).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX2_law hX2).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX3_law hX3).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX4_law hX4).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX5_law hX5).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX6_law hX6).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX7_law hX7).
  - discriminate f.
  - discriminate f.
  - subst w. exact (mimic_law _ _ _ _ _ sourceX10_law hX10).
  - discriminate f.
Qed.

Theorem escape21_law : Defeat 495%N.
Proof.
  set (p:=mkQ 3836646410452501945047131730186 110347537504166227468318101453961 (-60009056975973736390868938281)).
  set (q:=mkQ 37934907905271361657130705721200 45120909583058994758444781662564 (-72530863473923220540690880261)).
  set (d:=mkQ 100000000000000000000000000000000 (-173326369234381382932676298193) 75839292490686437123299864).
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
      Across p d 15 644368969685 /\
      Across p d 17 734837700707 /\
      Across q d 9 156350375109 /\
      Across q d 11 377639585578 /\
      Across q d 13 598916371742).
  { unfold Across,swing,leftEnd,rightEnd,p,q,d,ClockAlgebra.val.
    cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd]. repeat split;lra. }
  destruct values as [hX1 [hX2 [hX3 [hX4 [hX6 [hX7 [hX8 [hX9 [hY1 [hY2 hY3]]]]]]]]]].
  apply (rival_law 495%N p q d ok (conj hY1 (conj hY2 hY3))).
  intros w [_ input]. destruct input as [[_ k]|[[_ k]|[[_ k]|[[_ k]|[[f _]|[[_ k]|[[_ k]|[[_ k]|[[_ k]|[[f _]|[f _]]]]]]]]]]].
  - subst w. exact (mimic_law _ _ _ _ _ sourceX1_law hX1).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX2_law hX2).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX3_law hX3).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX4_law hX4).
  - discriminate f.
  - subst w. exact (mimic_law _ _ _ _ _ sourceX6_law hX6).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX7_law hX7).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX8_law hX8).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX9_law hX9).
  - discriminate f.
  - discriminate f.
Qed.

Theorem escape22_law : Defeat 879%N.
Proof.
  set (p:=mkQ 3836646410448245242014503629196 110347492521736032323804373428539 (-61302846149610695759627254177)).
  set (q:=mkQ 37934907925164951136200811853869 45120464604095831176426168759669 (-73059486288716268455270528797)).
  set (d:=mkQ 100000000000000000000000000000000 (-174498814005331326498937611785) 77232823812501864123975370).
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
      Across p d 17 734837700707 /\
      Across p d 19 825286952576 /\
      Across q d 9 156350375109 /\
      Across q d 11 377639585578 /\
      Across q d 13 598916371742).
  { unfold Across,swing,leftEnd,rightEnd,p,q,d,ClockAlgebra.val.
    cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd]. repeat split;lra. }
  destruct values as [hX1 [hX2 [hX3 [hX4 [hX6 [hX7 [hX9 [hX10 [hY1 [hY2 hY3]]]]]]]]]].
  apply (rival_law 879%N p q d ok (conj hY1 (conj hY2 hY3))).
  intros w [_ input]. destruct input as [[_ k]|[[_ k]|[[_ k]|[[_ k]|[[f _]|[[_ k]|[[_ k]|[[f _]|[[_ k]|[[_ k]|[f _]]]]]]]]]]].
  - subst w. exact (mimic_law _ _ _ _ _ sourceX1_law hX1).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX2_law hX2).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX3_law hX3).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX4_law hX4).
  - discriminate f.
  - subst w. exact (mimic_law _ _ _ _ _ sourceX6_law hX6).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX7_law hX7).
  - discriminate f.
  - subst w. exact (mimic_law _ _ _ _ _ sourceX9_law hX9).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX10_law hX10).
  - discriminate f.
Qed.

Theorem escape23_law : Defeat 507%N.
Proof.
  set (p:=mkQ 3836646410446085053666328700217 110347272338028588107045540358285 (-67635786548115494399355679483)).
  set (q:=mkQ 37934908022602826758344679031719 45118286484852422853326407199161 (-75647028076058985797323252234)).
  set (d:=mkQ 100000000000000000000000000000000 (-180237790363349562339359766506) 84057818235681407681140242).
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
      Across p d 15 644368969685 /\
      Across p d 17 734837700707 /\
      Across q d 9 156350375109 /\
      Across q d 11 377639585578 /\
      Across q d 13 598916371742).
  { unfold Across,swing,leftEnd,rightEnd,p,q,d,ClockAlgebra.val.
    cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd]. repeat split;lra. }
  destruct values as [hX1 [hX2 [hX4 [hX5 [hX6 [hX7 [hX8 [hX9 [hY1 [hY2 hY3]]]]]]]]]].
  apply (rival_law 507%N p q d ok (conj hY1 (conj hY2 hY3))).
  intros w [_ input]. destruct input as [[_ k]|[[_ k]|[[f _]|[[_ k]|[[_ k]|[[_ k]|[[_ k]|[[_ k]|[[_ k]|[[f _]|[f _]]]]]]]]]]].
  - subst w. exact (mimic_law _ _ _ _ _ sourceX1_law hX1).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX2_law hX2).
  - discriminate f.
  - subst w. exact (mimic_law _ _ _ _ _ sourceX4_law hX4).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX5_law hX5).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX6_law hX6).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX7_law hX7).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX8_law hX8).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX9_law hX9).
  - discriminate f.
  - discriminate f.
Qed.

Theorem escape24_law : Defeat 891%N.
Proof.
  set (p:=mkQ 3836646410445845893274993322442 110347420439826919967174056613866 (-63376083754150291386271506917)).
  set (q:=mkQ 37934907957050191019914479719257 45119751545866602013174743105866 (-73906579467680926198801257453)).
  set (d:=mkQ 100000000000000000000000000000000 (-176377602391927883337293918171) 79466311449928120809823493).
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
      Across p d 17 734837700707 /\
      Across p d 19 825286952576 /\
      Across q d 9 156350375109 /\
      Across q d 11 377639585578 /\
      Across q d 13 598916371742).
  { unfold Across,swing,leftEnd,rightEnd,p,q,d,ClockAlgebra.val.
    cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd]. repeat split;lra. }
  destruct values as [hX1 [hX2 [hX4 [hX5 [hX6 [hX7 [hX9 [hX10 [hY1 [hY2 hY3]]]]]]]]]].
  apply (rival_law 891%N p q d ok (conj hY1 (conj hY2 hY3))).
  intros w [_ input]. destruct input as [[_ k]|[[_ k]|[[f _]|[[_ k]|[[_ k]|[[_ k]|[[_ k]|[[f _]|[[_ k]|[[_ k]|[f _]]]]]]]]]]].
  - subst w. exact (mimic_law _ _ _ _ _ sourceX1_law hX1).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX2_law hX2).
  - discriminate f.
  - subst w. exact (mimic_law _ _ _ _ _ sourceX4_law hX4).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX5_law hX5).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX6_law hX6).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX7_law hX7).
  - discriminate f.
  - subst w. exact (mimic_law _ _ _ _ _ sourceX9_law hX9).
  - subst w. exact (mimic_law _ _ _ _ _ sourceX10_law hX10).
  - discriminate f.
Qed.
