From Stdlib Require Import Arith Bool ZArith Lia List.
Import ListNotations.
Require Import SunflowerGaps OneBend BentTrial GentleTurn Clearance ThreeCorners FiveCorners SevenGate PivotBound MovingJoint TwoMidpoints OptimalJoint Hyperbola.

Definition chordA : Zed := 74065550719%Z.
Definition chordB : Zed := 181074119525%Z.
Definition chordC : Zed := 78198924542211%Z.
Definition bowK : Zed := 333987753288%Z.
Definition lowerPrice : Zed := 8997%Z.
Definition upperPrice : Zed := 8998%Z.
Definition middleE : Zed := 2295%Z.
Definition laterD : Zed := 1396000000%Z.
Definition laterE : Zed := 1147470677%Z.
Definition lastN : Zed := 661926281058%Z.
Definition detCoef : Zed := 3689228722819248%Z.

Definition Chord : Zed -> Zed -> Zed -> Zed :=
fun t x y => subZ (addZ (mulZ chordB y) (mulZ chordC t)) (mulZ chordA x)
.

Definition Bow : Zed -> Zed -> Zed :=
fun d e => Chord (double (Rise d e)) (HX d e) (HY d e)
.

Definition Tail : Zed -> Zed -> Zed :=
fun d e => subZ (mulZ normQ e) (mulZ minQ d)
.

Definition Interior : Zed -> Zed -> Prop :=
fun d e => both (ltZ e d) (ltZ zz (Tail d e))
.

Definition SquaredNorm : Zed -> Zed :=
fun n => mulZ (Sq n) (addZ (Sq chordA) (Sq chordB))
.

Definition Further : Zed -> Zed -> Zed -> Zed -> Prop :=
fun d e a b => ltZ (mulZ (Bow d e) (Rise a b)) (mulZ (Bow a b) (Rise d e))
.

Definition TripleArea : Zed -> Zed -> Zed -> Zed -> Zed -> Zed -> Zed :=
fun d e a b j k => addZ
  (subZ (mulZ (HX d e) (subZ (mulZ (HY a b) (double (Rise j k))) (mulZ (HY j k) (double (Rise a b)))))
        (mulZ (HY d e) (subZ (mulZ (HX a b) (double (Rise j k))) (mulZ (HX j k) (double (Rise a b))))))
  (mulZ (double (Rise d e)) (subZ (mulZ (HX a b) (HY j k)) (mulZ (HX j k) (HY a b))))
.

Definition BendLaw : Prop :=
allZ (fun d => allZ (fun e =>
  eqZ (Bow d e) (mulZ bowK (mulZ (subZ d e) (Tail d e)))))
.

Definition EndsLaw : Prop :=
both (eqZ (Bow whole whole) zz) (eqZ (Bow normQ minQ) zz)
.

Definition StrictLaw : Prop :=
allZ (fun d => allZ (fun e =>
  imp (Domain d e) (iffP (Interior d e) (ltZ zz (Bow d e)))))
.

Definition DepthLaw : Prop :=
allZ (fun d => allZ (fun e =>
  imp (Domain d e)
    (both (leZ zz (Bow d e)) (ltZ (Sq (mulZ lowerPrice (Bow d e))) (SquaredNorm (double (Rise d e)))))))
.

Definition MiddleLaw : Prop :=
both (Domain base middleE)
   (ltZ (SquaredNorm (double (Rise base middleE))) (Sq (mulZ upperPrice (Bow base middleE))))
.

Definition LaterLaw : Prop :=
both (Domain laterD laterE) (both (ltZ zz (Diff laterD laterE base middleE))
     (Further base middleE laterD laterE))
.

Definition CompareLaw : Prop :=
allZ (fun d => allZ (fun e => allZ (fun a => allZ (fun b =>
  eqZ (mulZ (Sq gain) (subZ (mulZ (Bow d e) (Rise a b)) (mulZ (Bow a b) (Rise d e))))
     (mulZ bowK (mulZ
       (subZ (mulZ (subZ d e) (Tail a b)) (mulZ (subZ a b) (Tail d e)))
       (subZ (mulZ kappa (mulZ (Tail d e) (Tail a b)))
             (mulZ lastN (mulZ (subZ d e) (subZ a b))))))))))
.

Definition DeterminantLaw : Prop :=
allZ (fun d => allZ (fun e => allZ (fun a => allZ (fun b => allZ (fun j => allZ (fun k =>
  eqZ (TripleArea d e a b j k)
    (mulZ detCoef (mulZ (Diff d e a b) (mulZ (Diff d e j k) (Diff a b j k))))))))))
.

Definition NoThreeLaw : Prop :=
allZ (fun d => allZ (fun e => allZ (fun a => allZ (fun b => allZ (fun j => allZ (fun k =>
  imp (ltZ zz (Diff d e a b)) (imp (ltZ zz (Diff d e j k))
   (imp (ltZ zz (Diff a b j k)) (ltZ zz (TripleArea d e a b j k))))))))))
.

Theorem bend_law : BendLaw.
Proof.
  intros d e. unfold Bow,Chord,Tail,HX,HY,Rise,LevelA,LevelB,XA,YA,XB,YB,
    chordA,chordB,chordC,bowK,minQ,normQ,c308,m379,c874,c1078,xA0,yA0,xB0,yB0,
    eqZ,double,addZ,subZ,mulZ. unfold Zed in *;ring.
Qed.

Theorem ends_law : EndsLaw.
Proof. split;vm_compute;reflexivity. Qed.

Lemma nn (d e:Z) (dom:Domain d e) : (0<=Bow d e)%Z.
Proof.
  unfold Domain,both,ltZ,leZ,zz,mulZ,minQ,normQ in dom.
  pose proof (bend_law d e) as h. unfold eqZ,subZ,mulZ in h. rewrite h.
  apply Z.mul_nonneg_nonneg. unfold bowK. lia.
  apply Z.mul_nonneg_nonneg. lia. unfold Tail,minQ,normQ,mulZ,subZ. lia.
Qed.

Theorem strict_law : StrictLaw.
Proof.
  intros d e dom. unfold Domain,both,ltZ,leZ,zz,mulZ,minQ,normQ in dom.
  pose proof (bend_law d e) as h. unfold eqZ,subZ,mulZ in h.
  unfold Interior,both,ltZ,iffP,zz. rewrite h.
  assert (a:(0<=Tail d e)%Z) by (unfold Tail,normQ,minQ,subZ,mulZ;lia).
  split.
  - intros [k g]. apply Z.mul_pos_pos. unfold bowK. lia. apply Z.mul_pos_pos;lia.
  - intro p. assert (ne:e<>d) by (intro eq;rewrite eq,Z.sub_diag,!Z.mul_0_r in p;lia).
    assert (nz:Tail d e<>0%Z) by (intro eq;rewrite eq,!Z.mul_0_r in p;lia).
    lia.
Qed.

Lemma gap (d e:Z) (hd:(0<d)%Z) :
    (8997 * Bow d e < 195636250641 * (Rise d e + Rise d e))%Z.
Proof.
  assert (eq:(16779290436218637168 *
      (195636250641*(Rise d e + Rise d e) - 8997*Bow d e) =
      (8389645218109318584*e-6896041074584173938*d)*(8389645218109318584*e-6896041074584173938*d)
      + 125565744434974726649627588240124*(d*d))%Z).
  { pose proof (bend_law d e) as h. unfold eqZ in h. rewrite h.
    unfold Tail,Rise,XA,YA,XB,YB,bowK,minQ,normQ,xA0,yA0,xB0,yB0,addZ,subZ,mulZ. ring. }
  pose proof (Z.square_nonneg (8389645218109318584*e-6896041074584173938*d)).
  pose proof (Z.mul_pos_pos _ _ hd hd). nia.
Qed.

Theorem depth_law : DepthLaw.
Proof.
  intros d e dom. pose proof (nn _ _ dom) as a.
  destruct (domain_info _ _ dom) as [pos [_ [_ [r _]]]].
  pose proof (gap d e pos) as g.
  assert (gt:(0<Rise d e+Rise d e)%Z) by lia.
  pose proof (Z.mul_le_mono_nonneg_l _ _ (8997*Bow d e)%Z ltac:(lia) (Z.lt_le_incl _ _ g)) as l.
  pose proof (proj1 (Z.mul_lt_mono_pos_r _ _ _ (Z.mul_pos_pos 195636250641 _ ltac:(lia) gt)) g) as f.
  pose proof (Z.mul_pos_pos _ _ gt gt) as p.
  split. exact a. unfold ltZ,SquaredNorm,Sq,chordA,chordB,lowerPrice,double,mulZ,addZ. nia.
Qed.

Theorem middle_law : MiddleLaw.
Proof. split. unfold Domain,both,ltZ,leZ,minQ,normQ,base,middleE,laterD,laterE,zz,mulZ;lia. vm_compute. reflexivity. Qed.

Theorem later_law : LaterLaw.
Proof. split. unfold Domain,both,ltZ,leZ,minQ,normQ,base,middleE,laterD,laterE,zz,mulZ;lia. split;vm_compute;reflexivity. Qed.

Theorem compare_law : CompareLaw.
Proof.
  intros d e a b.
  pose proof (bend_law d e) as h. pose proof (bend_law a b) as k.
  unfold eqZ in h,k |- *. rewrite h,k.
  unfold Sq,Tail,Rise,XA,YA,XB,YB,kappa,lastN,gain,bowK,minQ,normQ,xA0,yA0,xB0,yB0,addZ,subZ,mulZ.
  nia.
Qed.

Theorem determinant_law : DeterminantLaw.
Proof.
  intros d e a b j k.
  unfold eqZ,TripleArea,Diff,HX,HY,Rise,LevelA,LevelB,XA,YA,XB,YB,
    detCoef,c308,m379,c874,c1078,xA0,yA0,xB0,yB0,double,addZ,subZ,mulZ.
  unfold Zed in *;ring.
Qed.

Theorem no_three_law : NoThreeLaw.
Proof.
  intros d e a b j k u v w.
  pose proof (determinant_law d e a b j k) as eq. unfold eqZ in eq.
  unfold ltZ,zz. rewrite eq.
  exact (Z.mul_pos_pos detCoef _ ltac:(unfold detCoef;lia) (Z.mul_pos_pos _ _ u (Z.mul_pos_pos _ _ v w))).
Qed.
