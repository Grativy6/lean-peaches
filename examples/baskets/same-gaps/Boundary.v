From Stdlib Require Import Arith Bool List ZArith Lia.
Import ListNotations.
Require Import SunflowerGaps OneBend Frames Shelter ThreeOnOne Threshold TwoEdges BoxTurn FlatFour DecideFour Receipts Fifth FineGrid Sites.
Local Open Scope Z_scope.

Definition Recorded : Spot -> Spot -> Spot -> Spot -> Prop :=
fun a b c p => both (member Field62 a)
  (both (member Field62 b) (both (member Field62 c) (member Field62 p)))
.

Definition Anchored : Spot -> Spot -> Spot -> Spot -> Prop :=
fun a b c p => both (yes (Needle c a p)) (yes (Options c a p b))
.

Definition Letter : Spot -> Spot -> Spot -> Spot -> Prop :=
fun a b c p => both (yes (SameThree c a p East West Inner)) (member Peaks b)
.

Definition OnlyTouch : Spot -> Spot -> Spot -> Spot -> Prop :=
fun a b c p => both (Strict a b c p)
  (both (Pixel yesN yesN a b c p) (deny (Slack yesN yesN a b c p)))
.

Definition OnListLaw : Prop :=
allP (fun a => allP (fun b => allP (fun c => allP (fun p => imp (Recorded a b c p) (iffP (Anchored a b c p) (Letter a b c p))))))
.

Definition JustLaw : Prop :=
allP (fun a => allP (fun b => allP (fun c => allP (fun p => iffP (OnlyTouch a b c p)
  (either (Anchored a b c p) (either (Anchored b c a p) (Anchored c a b p)))))))
.

Definition PreciseLaw : Prop :=
allP (fun a => allP (fun b => allP (fun c => allP (fun p => imp (Recorded a b c p) (iffP (OnlyTouch a b c p)
  (either (Letter a b c p) (either (Letter b c a p) (Letter c a b p))))))))
.

Definition NamedLaw : Prop :=
allP (fun b => allN (fun n => allN (fun d0 => imp (member Peaks b) (imp (positive d0)
 (both (iffP (Pixel n d0 West b East Inner) (below d0 n))
       (iffP (Slack n d0 West b East Inner) (deny (below n d0))))))))
.

Definition CountLaw : Prop :=
same (hits Field62 (Options East West Inner)) twentyThree
.

Definition BoundaryLaw : Prop :=
both (member Field62 West) (both (member Field62 East) (member Field62 Inner))
.

Lemma pair_id a b : yes (SamePoint a b) <-> a=b.
Proof.
  destruct a as [i j],b as [r s]. unfold yes,SamePoint,SameZ,smaller,andB,xx,yy.
  cbn [fst snd]. rewrite !andb_true_iff,!Z.leb_le. split;[intro h;f_equal;lia|intro h;injection h;lia].
Qed.

Lemma triple_id c a p i j k :
 yes (SameThree c a p i j k) <-> c=i /\ a=j /\ p=k.
Proof.
  unfold yes,SameThree,andB. rewrite !andb_true_iff.
  change (yes (SamePoint c i) /\ yes (SamePoint a j) /\ yes (SamePoint p k) <-> c=i /\ a=j /\ p=k).
  now rewrite !pair_id.
Qed.

Local Opaque Field62.

Lemma needle_list (c a p:Spot) (i:member Field62 c) (j:member Field62 a)
  (k:member Field62 p) (e:yes (Needle c a p)):
    yes (SameThree c a p East West Inner) \/ yes (SameThree c a p DecoyC DecoyA DecoyP).
Proof.
 pose proof needles_law as h. unfold NeedlesLaw,yes,AllNeedles,every in h.
 pose proof (proj1 (forallb_forall _ _) h c i) as f.
 pose proof (proj1 (forallb_forall _ _) f a j) as g.
 pose proof (proj1 (forallb_forall _ _) g p k) as t.
 change (orB (notB (Needle c a p)) (orB (SameThree c a p East West Inner)
   (SameThree c a p DecoyC DecoyA DecoyP))=true)in t.
 unfold yes in *. rewrite e in t. apply orb_true_iff. exact t.
Qed.

Lemma option_list b (h:member Field62 b) :
    yes (Options East West Inner b)<->member Peaks b.
Proof.
  pose proof (proj1 (SunflowerGaps.support_law _ _) (proj1 list_law) b h)as f.
  assert (e:yes (Options East West Inner b)<->yes (inMask Peaks b)).
  { change (orB (andB (Options East West Inner b) (inMask Peaks b))
      (andB (notB (Options East West Inner b)) (notB (inMask Peaks b)))=true)in f.
    unfold yes. destruct (Options East West Inner b),(inMask Peaks b);try discriminate;tauto. }
  rewrite e. apply active.
Qed.

Theorem on_list_law : OnListLaw.
Proof.
 intros a b c p [i [j [k l]]]. split.
 - intros [x y]. destruct (needle_list _ _ _ k i l x)as [z|z].
   + split;[exact z|]. destruct (proj1 (triple_id _ _ _ _ _ _) z) as [-> [-> ->]].
     exact (proj1 (option_list _ j) y).
   + destruct (proj1 (triple_id _ _ _ _ _ _) z) as [-> [-> ->]].
     pose proof (proj1 (SunflowerGaps.support_law _ _) mask_law b j)as g.
     change (notB (Options DecoyC DecoyA DecoyP b)=true) in g.
     unfold yes in y. rewrite y in g. discriminate.
 - intros [z t]. destruct (proj1 (triple_id _ _ _ _ _ _) z)as [-> [-> ->]].
   split;[exact (proj1 enough_law)|exact (proj2 (option_list _ j) t)].
Qed.

Lemma anchored_iff a b c p :
    Anchored a b c p<->Strict a b c p /\
     Length1 a b<=Area a b p /\ Length1 b c<=Area b c p /\ Length1 c a=Area c a p.
Proof.
 unfold Anchored,Strict,both,ltZ,yes,Needle,Options,Keep,Live,SameZ,notB,andB,smaller,zz.
 rewrite !andb_true_iff,!negb_true_iff,!Z.leb_gt,!Z.leb_le. lia.
Qed.

Theorem just_law : JustLaw.
Proof.
 intros a b c p.
 pose proof (price_law 1%nat 1%nat a b c p (Nat.lt_0_succ 0)) as cost.
 pose proof (margin_law 1%nat 1%nat a b c p (Nat.lt_0_succ 0))as margin.
 unfold OnlyTouch,both,either,iffP,deny,yesN. rewrite !anchored_iff.
 split.
 - intros [s [h k]].
   pose proof (proj1 (cost s) h)as f.
   pose proof (fun l=>k (proj2 (margin s) l))as g.
   unfold Rate,Cheaper,leZ,ltZ,castZ,mulZ,either in f,g.
   unfold Strict,both,ltZ in *. rewrite !(eq_refl _ : Z.of_nat 1=1),!Z.mul_1_l in f,g. lia.
 - intro u. assert (s:Strict a b c p)by(unfold Strict,both in *;tauto).
   split;[exact s|]. split.
   + apply (proj2 (cost s)). unfold Rate,either,leZ,mulZ,castZ. rewrite !(eq_refl _ : Z.of_nat 1=1),!Z.mul_1_l. lia.
   + intro h. pose proof (proj1 (margin s) h) as l.
     unfold Cheaper,ltZ,castZ,mulZ,either in l. rewrite !(eq_refl _ : Z.of_nat 1=1),!Z.mul_1_l in l. lia.
Qed.

Theorem precise_law : PreciseLaw.
Proof.
 intros a b c p h.
 assert (g:Recorded b c a p) by (unfold Recorded,both in *;tauto).
 assert (k:Recorded c a b p) by (unfold Recorded,both in *;tauto).
 unfold iffP,either. rewrite (just_law a b c p).
 unfold either. rewrite (on_list_law _ _ _ _ h),(on_list_law _ _ _ _ g),(on_list_law _ _ _ _ k). tauto.
Qed.

Local Transparent Field62.

Theorem count_law : CountLaw.
Proof. vm_compute. reflexivity. Qed.

Theorem boundary_law : BoundaryLaw.
Proof. unfold BoundaryLaw,both. repeat split;apply active;vm_compute;reflexivity. Qed.

Theorem named_law : NamedLaw.
Proof.
 intros b n d hb hd.
 destruct boundary_law as [i [j k]].
 pose proof (proj1 (SunflowerGaps.support_law _ _) (proj1 (proj2 list_law)) b hb)as v.
 assert (t:Recorded West b East Inner).
 { split;[exact i|]. split;[exact (proj1 (active _ _) v)|]. now split. }
 assert (h:Anchored West b East Inner).
 { apply (proj2 (on_list_law _ _ _ _ t)). split;[reflexivity|assumption]. }
 destruct (proj1 (anchored_iff _ _ _ _) h) as [s [x [y z]]].
 pose proof (price_law n d _ _ _ _ hd s)as cost.
 pose proof (margin_law n d _ _ _ _ hd s)as less.
 destruct s as [g [f r]]. unfold ltZ,zz in g,f,r.
 unfold iffP,deny,below,both. rewrite cost,less.
 unfold either,Rate,Cheaper,ltZ,leZ,mulZ,castZ. rewrite z. split.
 - split;[intros [a|[a|a]];nia|intro e;right;right;nia].
 - split;[intros [a|[a|a]];nia|intro e;right;right;nia].
Qed.
