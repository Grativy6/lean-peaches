From Stdlib Require Import Arith Bool List ZArith Lia.
Import ListNotations.
Require Import SunflowerGaps OneBend Frames Shelter ThreeOnOne Threshold TwoEdges BoxTurn FlatFour DecideFour.
Local Open Scope Z_scope.


Definition someField (p:Field -> Prop) := exists xs,p xs.

Definition Live : Zed -> bool :=
fun x => notB (smaller x zz)
.

Definition SameZ : Zed -> Zed -> bool :=
fun x y => andB (smaller x y) (smaller y x)
.

Definition Large : nat -> Spot -> Spot -> Spot -> bool :=
fun w a b p => notB (smaller (Area a b p) (mulZ (castZ w) (Length1 a b)))
.

Definition Refuse : nat -> Spot -> Spot -> Spot -> Spot -> bool :=
fun w a b c p => orB
  (andB (Large w a b p) (andB (Large w b c p) (Large w c a p)))
  (andB (eqb w noneN) (andB (Live (Area a b c))
    (andB (SameZ (addZ (xx a) (xx c)) (addZ (xx b) (xx p)))
          (SameZ (addZ (yy a) (yy c)) (addZ (yy b) (yy p))))))
.

Definition Pass : nat -> Field -> bool :=
fun w xs => every xs (fun a => every xs (fun b => every xs (fun c =>
 every xs (fun p => notB (Refuse w a b c p)))))
.

Definition AllOf : nat -> Field -> Prop :=
fun w xs => allP (fun a => allP (fun b => allP (fun c => allP (fun p => imp (Seen (inMask xs) a b c p) (Quad w a b c p)))))
.

Definition Miss : nat -> nat -> Prop :=
fun w k => someField (fun xs =>
 both (below (lengthOf xs) k) (both (yes (Pass w xs)) (deny (FitsAll w xs))))
.

Definition RefusalLaw : Prop :=
allN (fun w => allP (fun a => allP (fun b => allP (fun c => allP (fun p => iffP (yes (Refuse w a b c p)) (Barrier w a b c p))))))
.

Definition AlgorithmLaw : Prop :=
allN (fun w => allS (fun xs => iffP (yes (Pass w xs)) (Consistent w xs)))
.

Definition EachLaw : Prop :=
allN (fun w => allS (fun xs => iffP (yes (Pass w xs)) (AllOf w xs)))
.

Definition ExactlyLaw : Prop :=
allN (fun w => allP (fun a => allP (fun b => allP (fun c => allP (fun p => iffP (yes (Pass w (four a b c p))) (Quad w a b c p))))))
.

Definition LittleLaw : Prop :=
allN (fun w => allS (fun xs => imp (below (lengthOf xs) (plus two two)) (iffP (yes (Pass w xs)) (FitsAll w xs))))
.

Definition TwoArmsLaw : Prop :=
allN (fun w => allS (fun xs => imp (yes (Scan w noneN xs)) (imp (FitsAll w xs) (below (lengthOf xs) (plus two two)))))
.

Theorem refusal_law : RefusalLaw.
Proof.
 intros w a b c p.
 unfold yes,Refuse,Large,Live,eqb,SameZ,smaller,orB,andB,notB,Barrier,Deep,Lost,
   Pos,Diamond,ltZ,both,either,eqZ,same,iffP.
 rewrite !orb_true_iff,!andb_true_iff,!negb_true_iff,!Z.leb_gt,!Z.leb_le,Nat.eqb_eq.
 unfold zz. lia.
Qed.

Lemma active xs a : yes (inMask xs a) <-> In a xs.
Proof.
 unfold yes,inMask. destruct (in_dec spotEq a xs);[tauto|]. split;[discriminate|contradiction].
Qed.

Theorem algorithm_law : AlgorithmLaw.
Proof.
 intros w xs. split.
 - intros h a b c p [i [j [k l]]] e.
   unfold Pass,yes,every in h.
   specialize (proj1 (forallb_forall _ _) h a (proj1 (active _ _) i)) as ha.
   specialize (proj1 (forallb_forall _ _) ha b (proj1 (active _ _) j)) as hb.
   specialize (proj1 (forallb_forall _ _) hb c (proj1 (active _ _) k)) as hc.
   specialize (proj1 (forallb_forall _ _) hc p (proj1 (active _ _) l)) as f.
   pose proof (proj2 (refusal_law _ _ _ _ _) e)as g. unfold yes in g. change (notB (Refuse w a b c p)=true) in f. rewrite g in f. discriminate.
 - intro h. unfold Pass,every,yes.
   apply forallb_forall. intros a i. apply forallb_forall. intros b j.
   apply forallb_forall. intros c k. apply forallb_forall. intros p l.
   assert (e:Seen (inMask xs) a b c p) by
     (unfold Seen,both;repeat split;apply active;assumption).
   unfold notB. apply negb_true_iff.
   destruct (Refuse w a b c p)eqn:g;[|reflexivity].
   exfalso. apply (h _ _ _ _ e). exact (proj1 (refusal_law _ _ _ _ _) g).
Qed.

Theorem each_law : EachLaw.
Proof.
 intros w xs. split.
 - intros h a b c p. exact (pass_law _ _ _ _ _ _ (proj1 (algorithm_law _ _) h)).
 - intro h. apply (proj2 (algorithm_law _ _)). intros a b c p e z.
   exact (block_law _ _ _ _ _ z (h a b c p e)).
Qed.

Theorem exactly_law : ExactlyLaw.
Proof.
 intros w a b c p. unfold iffP.
 rewrite (algorithm_law _ _). symmetry. apply DecideFour.complete_law.
Qed.

Theorem little_law : LittleLaw.
Proof.
 intros w xs le. split;[|intro h;apply (proj2 (algorithm_law _ _));exact (screen_law _ _ h)].
 intro h. change (length xs<=4)%nat in le.
 destruct xs as [|a [|b [|c [|p [|d t]]]]].
 - destruct (triple_law w origin origin origin)as [m [f _]]. exists m. split;[exact f|reflexivity].
 - destruct (triple_law w a a a)as [m [f g]]. exists m. split;[exact f|].
   unfold Admits,yes,every,triple in *. cbn [forallb] in *. destruct (m a);[reflexivity|discriminate].
 - destruct (triple_law w a b b)as [m [f g]]. exists m. split;[exact f|].
   unfold Admits,yes,every,triple in *. cbn [forallb]in *. destruct (m a),(m b);try reflexivity;discriminate.
 - apply triple_law.
 - exact (proj1 (exactly_law w a b c p) h).
 - cbn [length]in le. lia.
Qed.

Theorem two_arms_law : TwoArmsLaw.
Proof.
 intros w xs scan [m [bend h]].
 pose proof (OneBend.double_law _ _ _ (bound_law _ _ _ scan) _ (extension_law _ _ bend))as u.
 assert (e:hits xs m=lengthOf xs).
 { unfold hits,lengthOf. f_equal.
   pose proof (proj1 (SunflowerGaps.support_law _ _) h)as all.
   clear h u scan. induction xs as [|a t ih];[reflexivity|].
   cbn [filter]. rewrite (all a (or_introl eq_refl)). f_equal.
   apply ih. intros b g. apply all. right. exact g. }
 rewrite e in u. exact u.
Qed.
