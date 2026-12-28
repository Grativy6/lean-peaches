From Stdlib Require Import Arith Bool List ZArith Lia.
Import ListNotations.
Require Import SunflowerGaps OneBend Frames Shelter ThreeOnOne Threshold TwoEdges BoxTurn FlatFour DecideFour Receipts Fifth.
Local Open Scope Z_scope.

Definition Pixel : nat -> nat -> Spot -> Spot -> Spot -> Spot -> Prop :=
fun n d0 a b c p => Quad n (Stretch (castZ d0) a)
 (Stretch (castZ d0) b) (Stretch (castZ d0) c) (Stretch (castZ d0) p)
.

Definition Rate : nat -> nat -> Spot -> Spot -> Spot -> Prop :=
fun n d0 a b p => leZ (mulZ (castZ d0) (Area a b p)) (mulZ (castZ n) (Length1 a b))
.

Definition Cheaper : nat -> nat -> Spot -> Spot -> Spot -> Prop :=
fun n d0 a b p => ltZ (mulZ (castZ d0) (Area a b p)) (mulZ (castZ n) (Length1 a b))
.

Definition Slack : nat -> nat -> Spot -> Spot -> Spot -> Spot -> Prop :=
fun n d0 a b c p => someN (fun k => someN (fun q0 => both (positive q0)
  (both (ltZ (mulZ (castZ k) (castZ d0)) (mulZ (castZ n) (castZ q0))) (Pixel k q0 a b c p))))
.

Definition BoxLaw : Prop :=
allN (fun d0 => allP (fun a => allP (fun b => allP (fun p => eqZ (Area (Stretch (castZ d0) a) (Stretch (castZ d0) b) (Stretch (castZ d0) p))
 (mulZ (castZ d0) (mulZ (castZ d0) (Area a b p)))))))
.

Definition ScaleLaw : Prop :=
allN (fun d0 => allP (fun a => allP (fun b => eqZ (Length1 (Stretch (castZ d0) a) (Stretch (castZ d0) b))
 (mulZ (castZ d0) (Length1 a b)))))
.

Definition PriceLaw : Prop :=
allN (fun n => allN (fun d0 => allP (fun a => allP (fun b => allP (fun c => allP (fun p => imp (positive d0) (imp (Strict a b c p)
  (iffP (Pixel n d0 a b c p)
    (either (Rate n d0 a b p) (either (Rate n d0 b c p) (Rate n d0 c a p)))))))))))
.

Definition MarginLaw : Prop :=
allN (fun n => allN (fun d0 => allP (fun a => allP (fun b => allP (fun c => allP (fun p => imp (positive d0) (imp (Strict a b c p)
  (iffP (Slack n d0 a b c p)
    (either (Cheaper n d0 a b p) (either (Cheaper n d0 b c p) (Cheaper n d0 c a p)))))))))))
.

Theorem box_law : BoxLaw.
Proof.
 intros d a b p. unfold eqZ,Area,Xdiff,Ydiff,Stretch,pt,xx,yy,mulZ,subZ,castZ,Zed.
 cbn [fst snd]. ring.
Qed.

Theorem scale_law : ScaleLaw.
Proof.
 intros d a b. unfold eqZ,Length1,Norm,addZ,Xdiff,Ydiff,Stretch,pt,xx,yy,mulZ,subZ,castZ,mag.
 cbn [fst snd]. rewrite <- !Z.mul_sub_distr_l,!Z.abs_mul.
 rewrite (Z.abs_eq (Z.of_nat d)) by lia. unfold Zed. ring.
Qed.

Lemma resized (n d:nat) a b p (hd:positive d):
    Across n (Stretch (Z.of_nat d) a) (Stretch (Z.of_nat d) b) (Stretch (Z.of_nat d) p) <-> Rate n d a b p.
Proof.
 pose proof (FineGrid.box_law d a b p)as u. pose proof (FineGrid.scale_law d a b)as v.
 unfold eqZ,mulZ,castZ in u,v. unfold Across,Rate,leZ,mulZ,castZ. rewrite u,v.
 replace (Z.of_nat n*(Z.of_nat d*Length1 a b))with (Z.of_nat d*(Z.of_nat n*Length1 a b))by (unfold Zed;ring).
 unfold positive in hd. split;intro h;nia.
Qed.

Theorem price_law : PriceLaw.
Proof.
 intros n d a b c p hd h.
 assert (pos:forall x y,0<Area x y p->0<Area (Stretch (Z.of_nat d) x) (Stretch (Z.of_nat d) y) (Stretch (Z.of_nat d) p)).
 { intros x y e. pose proof (FineGrid.box_law d x y p)as v. unfold eqZ,castZ,mulZ in v.
   rewrite v. unfold positive in hd. apply Z.mul_pos_pos;[lia|apply Z.mul_pos_pos;lia]. }
 destruct h as [x [y z]].
 assert (s:Strict (Stretch (Z.of_nat d) a) (Stretch (Z.of_nat d) b) (Stretch (Z.of_nat d) c) (Stretch (Z.of_nat d) p)).
 { split;[apply pos;exact x|]. split;apply pos;assumption. }
 pose proof (Threshold.threshold_law n _ _ _ _ s)as g.
 unfold iffP,ExistsEdge,either in g. rewrite !(resized n d _ _ _ hd) in g. exact g.
Qed.

Lemma span_pos a b p (h:0<Area a b p) : 0<Length1 a b.
Proof.
  unfold Length1,Norm,addZ,mag. unfold Area,subZ,mulZ in h.
  destruct (Z.eq_dec (Xdiff a b) 0)as [x|x];[|lia].
  destruct (Z.eq_dec (Ydiff a b) 0)as [y|y];[rewrite x,y in h;lia|lia].
Qed.

Lemma below_price (n d k q:nat) a b p
 (h:0<Area a b p) (u:positive d) (v:positive q)
 (l:Z.of_nat k*Z.of_nat d<Z.of_nat n*Z.of_nat q) (f:Rate k q a b p) : Cheaper n d a b p.
Proof.
  unfold positive in u,v. unfold Rate,Cheaper,leZ,ltZ,mulZ,castZ in *.
  pose proof (span_pos _ _ _ h)as sp.
  apply Z.mul_lt_mono_pos_l with (Z.of_nat q);[lia|].
  assert (x:Z.of_nat k*Z.of_nat d*Length1 a b<Z.of_nat n*Z.of_nat q*Length1 a b)
    by (apply Z.mul_lt_mono_pos_r;assumption).
  assert (y:Z.of_nat d*(Z.of_nat q*Area a b p)<=Z.of_nat d*(Z.of_nat k*Length1 a b))by nia.
  nia.
Qed.

Lemma less n d a b c p (s:Strict a b c p) (f:Cheaper n d a b p) : Slack n d a b c p.
Proof.
  assert (h:0<Area a b p)by exact (proj1 s).
  pose proof (span_pos _ _ _ h)as i.
  pose proof (Z2Nat.id _ (Z.lt_le_incl _ _ h))as e. pose proof (Z2Nat.id _ (Z.lt_le_incl _ _ i))as g.
  assert (pos:positive (Z.to_nat (Length1 a b)))by (unfold positive;lia).
  exists (Z.to_nat (Area a b p)),(Z.to_nat (Length1 a b)). split;[exact pos|]. split.
  - unfold ltZ,mulZ,castZ. rewrite e,g,Z.mul_comm. exact f.
  - apply (proj2 (price_law _ _ _ _ _ _ pos s)). left.
    unfold Rate,leZ,mulZ,castZ. rewrite e,g,Z.mul_comm. lia.
Qed.

Theorem margin_law : MarginLaw.
Proof.
 intros n d a b c p hd s. split.
 - intros [k [q [hq [l fit]]]].
   destruct (proj1 (price_law _ _ _ _ _ _ hq s) fit)as [h|[h|h]].
   + left. exact (below_price _ _ _ _ _ _ _ (proj1 s) hd hq l h).
   + right. left. exact (below_price _ _ _ _ _ _ _ (proj1 (proj2 s)) hd hq l h).
   + right. right. exact (below_price _ _ _ _ _ _ _ (proj2 (proj2 s)) hd hq l h).
 - intros [f|[f|f]].
   + exact (less _ _ _ _ _ _ s f).
   + assert (t:Strict b c a p)by(unfold Strict,both in *;tauto).
     destruct (less _ _ _ _ _ _ t f)as [k [q [h [u l]]]].
     exists k,q. split;[exact h|]. split;[exact u|]. exact (proj2 (rotate_law _ _ _ _ _) l).
   + assert (t:Strict c a b p)by(unfold Strict,both in *;tauto).
     destruct (less _ _ _ _ _ _ t f)as [k [q [h [u l]]]].
     exists k,q. split;[exact h|]. split;[exact u|]. exact (proj1 (rotate_law _ _ _ _ _) l).
Qed.
