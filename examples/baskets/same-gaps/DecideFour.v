From Stdlib Require Import Arith Bool List ZArith Lia.
Import ListNotations.
Require Import SunflowerGaps OneBend Frames Shelter ThreeOnOne Threshold TwoEdges BoxTurn FlatFour.
Local Open Scope Z_scope.

Definition Barrier : nat -> Spot -> Spot -> Spot -> Spot -> Prop :=
fun w a b c p => either (Deep w a b c p)
  (both (same w noneN) (both (Pos a b c) (Diamond a b c p)))
.

Definition Free : nat -> Mask -> Prop :=
fun w m => allP (fun a => allP (fun b => allP (fun c => allP (fun p => imp (Seen m a b c p) (deny (Barrier w a b c p))))))
.

Definition Consistent : nat -> Field -> Prop :=
fun w l => Free w (inMask l)
.

Definition BlockLaw : Prop :=
allN (fun w => allP (fun a => allP (fun b => allP (fun c => allP (fun p => imp (Barrier w a b c p) (deny (Quad w a b c p)))))))
.

Definition LocalLaw : Prop :=
allN (fun w => allM (fun m => imp (Bend w m) (Free w m)))
.

Definition InnerLaw : Prop :=
allN (fun w => allM (fun m => allP (fun a => allP (fun b => allP (fun c => allP (fun p => imp (Free w m) (imp (Seen m a b c p) (imp (Strict a b c p) (Quad w a b c p)))))))))
.

Definition OuterLaw : Prop :=
allN (fun w => allM (fun m => allP (fun a => allP (fun b => allP (fun c => allP (fun p => imp (Free w m) (imp (Seen m a b c p) (imp (Around a b c p) (Quad w a b c p)))))))))
.

Definition PassLaw : Prop :=
allN (fun w => allM (fun m => allP (fun a => allP (fun b => allP (fun c => allP (fun p => imp (Free w m) (imp (Seen m a b c p) (Quad w a b c p))))))))
.

Definition CompleteLaw : Prop :=
allN (fun w => allP (fun a => allP (fun b => allP (fun c => allP (fun p => iffP (Quad w a b c p) (Consistent w (four a b c p)))))))
.

Definition ScreenLaw : Prop :=
allN (fun w => allS (fun xs => imp (FitsAll w xs) (Consistent w xs)))
.

Theorem block_law : BlockLaw.
Proof.
 intros w a b c p [g|[h [u v]]].
 - exact (no_law _ _ _ _ _ g).
 - unfold same in h. subst w. apply flat_law;[exact v|]. unfold Pos,ltZ,zz in u. unfold deny,eqZ,zz. lia.
Qed.

Theorem local_law : LocalLaw.
Proof.
 intros w m h a b c p e g. apply (block_law _ _ _ _ _ g).
 exists m. split;[exact h|exact (proj2 (seeing_law _ _ _ _ _) e)].
Qed.

Theorem inner_law : InnerLaw.
Proof.
 intros w m a b c p h e f. apply (proj2 (threshold_law _ _ _ _ _ f)).
 pose proof (h _ _ _ _ e)as ne.
 unfold deny,Barrier,Deep,Lost,ExistsEdge,Across,leZ,ltZ,either,both in *. lia.
Qed.

Theorem outer_law : OuterLaw.
Proof.
 intros w m a b c p h e f.
 destruct (round_law w _ _ _ _ f)as [g|[z d]];[exact g|].
 exfalso. apply (h _ _ _ _ e). right. split;[exact z|split;[exact (proj1 f)|exact d]].
Qed.

Lemma inside_first w a b c p (q:Quad w p b c a) : Quad w a b c p.
Proof. apply (proj2 (rotate_law _ _ _ _ _)). exact (proj1 (cycle_law _ _ _ _ _) q). Qed.

Lemma opposite_first w a b c p (q:Quad w a p b c) : Quad w a b c p.
Proof. apply inside_first. exact (proj1 (cycle_law _ _ _ _ _) q). Qed.

Lemma mixed w m a b c p (h:Free w m) (e:Seen m a b c p)
    (tr:0<Area a b c) (x:Area a b p<0) (y:0<Area b c p) : Quad w a b c p.
Proof.
 assert (n:0<Area p b a)by(pose proof (rotate_area a b p);pose proof (flip_area p b a);lia).
 assert (f:0<Area b c a)by(now rewrite <-(rotate_area a b c)).
 assert (k:Area c p a= -Area c a p)by
   (pose proof (rotate_area c p a);pose proof (rotate_area c a p);pose proof (flip_area p a c);lia).
 destruct e as [r [s [t j]]].
 destruct (Z.lt_trichotomy (Area c a p) 0)as [z|[q|z]].
 - apply inside_first. apply (inner_law w m p b c a h);[unfold Seen,both;tauto|].
   unfold Strict,both,ltZ,zz. lia.
 - apply (proj1 (rotate_law w c a b p)). apply repeat_law. apply collinear_law. exact q.
 - apply opposite_first. apply (outer_law w m a p b c h);[unfold Seen,both;tauto|].
   pose proof (rotate_area a p b). pose proof (rotate_area c a p).
   unfold Around,both,Pos,ltZ,zz. lia.
Qed.

Lemma oriented w m a b c p (h:Free w m) (e:Seen m a b c p)
    (tr:0<Area a b c) : Quad w a b c p.
Proof.
 pose proof (sum_area a b c p). pose proof (rotate_area a b c).
 pose proof (rotate_area b c a).
 assert (choice:
    Area a b p=0 \/ Area b c p=0 \/ Area c a p=0 \/
    (0<Area a b p /\ 0<Area b c p /\ 0<Area c a p) \/
    (Area a b p<0 /\ 0<Area b c p) \/ (Area b c p<0 /\ 0<Area c a p) \/
    (Area c a p<0 /\ 0<Area a b p))by lia.
 destruct choice as [d|[d|[d|[d|[d|[d|d]]]]]].
 - apply repeat_law. apply collinear_law. exact d.
 - apply (proj2 (rotate_law _ _ _ _ _)). apply repeat_law. apply collinear_law. exact d.
 - apply (proj1 (rotate_law w c a b p)). apply repeat_law. apply collinear_law. exact d.
 - exact (inner_law _ _ _ _ _ _ h e d).
 - exact (mixed _ _ _ _ _ _ h e tr (proj1 d) (proj2 d)).
 - apply (proj2 (rotate_law _ _ _ _ _)). apply (mixed _ m _ _ _ _ h);try lia;unfold Seen,both in *;tauto.
 - apply (proj1 (rotate_law w c a b p)). apply (mixed _ m _ _ _ _ h);try lia;unfold Seen,both in *;tauto.
Qed.

Theorem pass_law : PassLaw.
Proof.
  intros w m a b c p h e. destruct (Z.lt_trichotomy (Area a b c) 0)as [l|[q|t]].
  - apply (proj2 (swap_law _ _ _ _ _)). apply (oriented _ m _ _ _ _ h).
    + unfold Seen,both in *. tauto.
    + pose proof (flip_area a b c). lia.
  - apply collinear_law. exact q.
  - exact (oriented _ _ _ _ _ _ h e t).
Qed.

Theorem screen_law : ScreenLaw.
Proof.
 intros w xs [m [h k]] a b c p [i [j [l s]]].
 assert (good:forall t,yes (inMask xs t)->yes (m t)).
 { intros t mem. apply (proj1 (SunflowerGaps.support_law _ _ ) k).
   unfold yes,inMask in mem. destruct (in_dec spotEq t xs);[assumption|discriminate]. }
 apply (local_law _ _ h). unfold Seen,both. repeat split;apply good;assumption.
Qed.

Theorem complete_law : CompleteLaw.
Proof.
 intros w a b c p. split;[apply screen_law|]. intro h.
 apply (pass_law _ _ _ _ _ _ h). unfold Seen,both,yes,inMask.
 repeat split;destruct (in_dec spotEq _ (four a b c p));try reflexivity;
  exfalso;unfold four in *;cbn in *;tauto.
Qed.
