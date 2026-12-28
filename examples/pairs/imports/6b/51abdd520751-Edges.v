(* For the original periodic reader each greedy exit advances by 16..32.
   Complement an increment against 34 to obtain a gap of at least two. *)
From Stdlib Require Import Arith PeanoNat Lia.
Require Import Track.

Definition neighbor t := 1<=t<16.
Definition move t i := if i=?t then S t else if i=?S t then t else i.
Definition swap (s:Plan) t : Plan := fun i=>s (move t i).
Definition paired s v t := tag s t=tag v (S t) /\ tag s (S t)=tag v t /\
   forall i,i<=16 -> i<>t -> i<>S t -> tag s i=tag v i.
Definition same (s v:Plan) := forall i,i<=16->tag s i=tag v i.
Definition high s := 512<price s.

Lemma left t : move t t=S t.
Proof. unfold move;now rewrite Nat.eqb_refl. Qed.
Lemma right t : move t (S t)=t.
Proof. unfold move;rewrite Nat.eqb_refl,(proj2 (Nat.eqb_neq _ _) (Nat.neq_succ_diag_l t));reflexivity. Qed.
Lemma fixed t i : i<>t -> i<>S t -> move t i=i.
Proof. intros L R. unfold move. now rewrite (proj2 (Nat.eqb_neq _ _) L),(proj2 (Nat.eqb_neq _ _) R). Qed.
Lemma involution t i : move t (move t i)=i.
Proof.
  destruct (Nat.eq_dec i t) as [->|A];[rewrite left;apply right|].
  destruct (Nat.eq_dec i (S t)) as [->|B];[rewrite right;apply left|].
  now rewrite !(fixed t i A B).
Qed.
Lemma moved t i (T:neighbor t) (I:i<=16) : move t i<=16.
Proof. unfold move,neighbor in *. destruct (i=?t),(i=?S t);lia. Qed.
Lemma swapped s t i (T:neighbor t) : tag (swap s t) i=tag s (move t i).
Proof.
  unfold tag,swap. destruct (Nat.eqb_spec i 0) as [->|N].
  - rewrite fixed by (unfold neighbor in T;lia). reflexivity.
  - assert (A:move t i<>0).
    { intro E. apply (f_equal (move t)) in E. rewrite involution in E. rewrite fixed in E by (unfold neighbor in T;lia). lia. }
    now rewrite (proj2 (Nat.eqb_neq _ _) A).
Qed.
Lemma exchange s t (T:neighbor t) : paired s (swap s t) t.
Proof.
  unfold paired. rewrite !swapped by exact T. rewrite left,right. split;[reflexivity|split;[reflexivity|]].
  intros i I L R. now rewrite swapped,fixed by assumption.
Qed.
Lemma reverse s v t (H:paired s v t) : paired v s t.
Proof. destruct H as (A&B&C). split;[symmetry;exact B|split;[symmetry;exact A|intros;symmetry;now apply C]]. Qed.
Lemma preserved s t (T:neighbor t) (H:valid s) : valid (swap s t).
Proof.
  intros i j L J. rewrite !swapped by assumption.
  pose proof (moved t i T ltac:(lia)). pose proof (moved t j T J).
  assert (move t i<>move t j) by
    (intro E;apply (f_equal (move t)) in E;rewrite !involution in E;lia).
  destruct (lt_dec (move t i) (move t j));[apply H;lia|].
  intro E. apply (H (move t j) (move t i) ltac:(lia) ltac:(lia));now symmetry.
Qed.

Definition mark s i := 34*i-start s i.
Definition spaced (x:Plan) d := forall i j,i<=j<=d->x i+2*j<=x j+2*i.
Definition distinct (x:Plan) d := forall i j,i<j<=d->x i mod 17<>x j mod 17.
Definition track (x:Plan) := x 0=0 /\ spaced x 16 /\ distinct x 16 /\ x 16<=48.

Lemma ceiling s i : start s i<=32*i.
Proof. induction i;[now compute|]. pose proof (gap s i);lia. Qed.
Lemma exact s i : mark s i+start s i=34*i.
Proof. unfold mark. pose proof (ceiling s i);lia. Qed.
Lemma link s v i j :
    mark s i mod 17=mark v j mod 17 <-> tag s i=tag v j.
Proof.
  rewrite <- !label.
  pose proof (exact s i);pose proof (exact v j).
  pose proof (Nat.div_mod (mark s i) 17 ltac:(lia));pose proof (Nat.div_mod (mark v j) 17 ltac:(lia)).
  pose proof (Nat.mod_upper_bound (mark s i) 17 ltac:(lia));pose proof (Nat.mod_upper_bound (mark v j) 17 ltac:(lia)).
  pose proof (Nat.div_mod (start s i) 17 ltac:(lia));pose proof (Nat.div_mod (start v j) 17 ltac:(lia)).
  pose proof (Nat.mod_upper_bound (start s i) 17 ltac:(lia));pose proof (Nat.mod_upper_bound (start v j) 17 ltac:(lia)).
  lia.
Qed.

Lemma initial s : mark s 0=0.
Proof. reflexivity. Qed.

Local Opaque start mark.
Theorem path s (V:valid s) (H:high s) : track (mark s).
Proof.
  split;[apply initial|split;[|split]].
  - intros i j [I J]. assert (G: start s j+32*i<=start s i+32*j).
    { clear J. induction I;[lia|]. pose proof (gap s m);lia. }
    pose proof (exact s i). pose proof (exact s j). lia.
  - intros i j [I J] E. exact (V i j I J (proj1 (link s s i j) E)).
  - unfold high,price in H. pose proof (exact s 16). lia.
Qed.

Lemma bounds x i (X:track x) (I:i<=16) : 2*i<=x i<=2*i+16.
Proof.
  destruct X as (A&B&C&D).
  pose proof (B 0 i ltac:(lia));pose proof (B i 16 ltac:(lia));lia.
Qed.

Definition related (x y:Plan) t :=
  x t mod 17=y (S t) mod 17 /\ x (S t) mod 17=y t mod 17 /\
    forall i,i<=16 -> i<>t -> i<>S t -> x i=y i.
Lemma relation s v t (H:paired s v t) (X:track (mark s)) (Y:track (mark v)) :
    related (mark s) (mark v) t.
Proof.
  destruct H as (U&V&W). split;[now apply link|split;[now apply link|]].
  intros i I N N'. apply (identical (2*i));[now apply bounds|now apply bounds|].
  now apply link,W.
Qed.

Lemma rises x y t (X:track x) (Y:track y) (T:neighbor t) (R:related x y t) :
    y (S t)=x t+17 \/ x (S t)=y t+17.
Proof.
  unfold neighbor in T. destruct R as (A&B&_).
  pose proof (bounds _ t X ltac:(lia)). pose proof (bounds _ (S t) X ltac:(lia)).
  pose proof (bounds _ t Y ltac:(lia)). pose proof (bounds _ (S t) Y ltac:(lia)).
  pose proof (proj1 (proj2 X) t (S t) ltac:(lia)).
  pose proof (proj1 (proj2 Y) t (S t) ltac:(lia)).
  pose proof (Nat.div_mod (x t) 17 ltac:(lia));pose proof (Nat.div_mod (x (S t)) 17 ltac:(lia)).
  pose proof (Nat.div_mod (y t) 17 ltac:(lia));pose proof (Nat.div_mod (y (S t)) 17 ltac:(lia)).
  lia.
Qed.

Definition skip t i := if i<=?t then i else S i.
Definition trim (x:Plan) t i := if i<=?t then x i else x (S i)-17.

Lemma strip t x y (T:neighbor t) (X:track x) (Y:track y)
    (R:related x y t) (U:y (S t)=x t+17) :
    trim x t 0=0 /\ trim x t 15<=31 /\ spaced (trim x t) 15 /\
    (forall i,i<=15->trim x t i mod 17=x (skip t i) mod 17).
Proof.
  unfold neighbor in T. destruct X as (X0&F&J&X16),Y as (_&G&_&Y16),R as (_&_&A).
  assert (jump:forall j,t<j<=15 -> x (S j)+2*t>=x t+2*S j+15).
  { intros j L. pose proof (G (S t) (S j) ltac:(lia)) as S0.
    rewrite <- (A (S j) ltac:(lia) ltac:(lia) ltac:(lia)) in S0. lia. }
  unfold trim. split;[exact X0|split;[|split]].
  - destruct (Nat.leb_spec 15 t);[replace t with 15 in U by lia|];lia.
  - intros i j H. destruct (Nat.leb_spec i t),(Nat.leb_spec j t).
    + apply F;lia.
    + pose proof (jump j ltac:(lia)). pose proof (F i t ltac:(lia));lia.
    + lia.
    + pose proof (jump i ltac:(lia)). pose proof (F (S i) (S j) ltac:(lia));lia.
  - intros i I. unfold skip. destruct (Nat.leb_spec i t);[reflexivity|].
    pose proof (jump i ltac:(lia)).
    replace (x (S i)) with ((x (S i)-17)+1*17) at 2 by lia.
    now rewrite Nat.Div0.mod_add.
Qed.

Lemma flat g (A:g 0=0) (B:g 15<=31) (F:spaced g 15) (D:distinct g 15) :
  forall i,i<=15 -> g i=2*i.
Proof.
  assert (P:forall i,i<=15->2*i<=g i<=2*i+1).
  { intros i I. pose proof (F 0 i ltac:(lia));pose proof (F i 15 ltac:(lia));lia. }
  pose proof (P 8 ltac:(lia)). assert (H8:g 8=16).
  { destruct (Nat.eq_dec (g 8) 17) as [E|N];[|lia].
    exfalso. apply (D 0 8 ltac:(lia)). now rewrite A,E. }
  pose proof (F 7 8 ltac:(lia)). pose proof (P 7 ltac:(lia)).
  assert (G:g 7=14) by lia. assert (H15:g 15=30).
  { pose proof (P 15 ltac:(lia)). destruct (Nat.eq_dec (g 15) 31) as [E|N];[|lia].
    exfalso. apply (D 7 15 ltac:(lia)). now rewrite G,E. }
  intros i I. specialize (P i I). pose proof (F i 15 ltac:(lia));lia.
Qed.

Lemma absent a (L:a<=48) (D:forall i,i<=15->a mod 17<>(2*i) mod 17) :
   a=15 \/ a=32.
Proof.
  set (b:=a mod 17).
  pose proof (Nat.mod_upper_bound a 17 ltac:(lia));fold b in H.
  pose proof (Nat.div_mod a 17 ltac:(lia));fold b in H0.
  pose proof (Nat.div_mod b 2 ltac:(lia)).
  pose proof (Nat.mod_upper_bound b 2 ltac:(lia)).
  destruct (Nat.eq_dec (b mod 2) 0).
  - exfalso. apply (D (b/2) ltac:(lia)). fold b. rewrite Nat.mod_small by lia. lia.
  - destruct (Nat.eq_dec b 15);[lia|exfalso]. apply (D (b/2+9) ltac:(lia)).
    fold b. apply (Nat.mod_unique _ _ 1);lia.
Qed.

Definition middle t := t=7 \/ t=8.
Definition liftPoint t i :=
   if i<=?t then 2*i else if i=?S t then (if t<=?6 then 15 else 32) else 2*i+15.
Definition prototype t : Plan := fun i => (17-liftPoint t i mod 17) mod 17.

Theorem oriented t x y (T:neighbor t) (X:track x) (Y:track y)
   (R:related x y t) (U:y (S t)=x t+17) :
   ~middle t /\ forall i,i<=16->x i=liftPoint t i.
Proof.
  destruct (strip t x y T X Y R U) as (A&B&F&G).
  assert (H:distinct (trim x t) 15).
  { intros i j L. rewrite !G by lia.
    apply (proj1 (proj2 (proj2 X))). unfold skip.
    destruct (Nat.leb_spec i t),(Nat.leb_spec j t);lia. }
  pose proof (flat _ A B F H) as E.
  assert (lo:forall i,i<=t -> x i=2*i).
  { intros i I. specialize (E i ltac:(unfold neighbor in T;lia)).
    unfold trim in E. now rewrite (proj2 (Nat.leb_le _ _) I) in E. }
  assert (hi:forall i,S t<i<=16 -> x i=2*i+15).
  { intros [|i] I;[lia|]. specialize (E i ltac:(lia)). unfold trim in E.
    rewrite (proj2 (Nat.leb_gt i t) ltac:(lia)) in E. lia. }
  assert (L:forall i,i<=15 -> x (S t) mod 17<>(2*i) mod 17).
  { intros i I. rewrite <- (E i I),G by lia. pose proof (proj1 (proj2 (proj2 X))) as D.
    unfold skip. destruct (Nat.leb_spec i t).
    - intro EQ. apply (D i (S t));[unfold neighbor in T;lia|now symmetry].
    - apply D;lia. }
  unfold neighbor in T.
  pose proof (bounds _ (S t) X ltac:(lia)) as J.
  pose proof (absent (x (S t)) ltac:(lia) L) as Z.
  assert (C:~middle t).
  { intros [D|D];subst t.
    - pose proof (hi 9 ltac:(lia)).
      pose proof (proj1 (proj2 X) 8 9 ltac:(lia));lia.
    - pose proof (bounds _ 8 Y ltac:(lia)).
      pose proof (proj1 (proj2 Y) 8 9 ltac:(lia)).
      rewrite (lo 8 (Nat.le_refl 8)) in U.
      pose proof (proj1 (proj2 R)) as W.
      pose proof (Nat.div_mod (y 8) 17 ltac:(lia)).
      pose proof (Nat.div_mod (x 9) 17 ltac:(lia)). lia. }
  split;[exact C|]. intros i I. unfold liftPoint. unfold middle in C.
  destruct (Nat.leb_spec i t);[apply lo;lia|].
  destruct (Nat.eqb_spec i (S t)) as [->|N];[destruct (Nat.leb_spec t 6);lia|apply hi;lia].
Qed.

Lemma recover s i : (17-mark s i mod 17) mod 17=tag s i.
Proof.
  rewrite <-label.
  pose proof (exact s i).
  pose proof (Nat.div_mod (mark s i) 17 ltac:(lia)).
  pose proof (Nat.div_mod (start s i) 17 ltac:(lia)).
  pose proof (Nat.mod_upper_bound (mark s i) 17 ltac:(lia)).
  pose proof (Nat.mod_upper_bound (start s i) 17 ltac:(lia)).
  destruct (Nat.eq_dec (mark s i mod 17) 0) as [E|E].
  - rewrite E. replace ((17-0) mod 17) with 0 by reflexivity. lia.
  - rewrite (Nat.mod_small (17-mark s i mod 17) 17) by lia. lia.
Qed.

Lemma exact_tags s v t (T:neighbor t) (H:paired s v t)
    (X:track (mark s)) (Y:track (mark v))
    (U:mark v (S t)=mark s t+17) : ~middle t /\ same s (prototype t).
Proof.
  destruct (oriented _ _ _ T X Y (relation _ _ _ H X Y) U) as [N G].
  split;[assumption|]. intros i I. destruct i as [|i];[reflexivity|].
  rewrite <- (recover s (S i)),(G _ I).
  change (prototype t (S i)=prototype t (S i) mod 17). unfold prototype.
  now rewrite Nat.Div0.mod_mod.
Qed.

Theorem forced s v t (T:neighbor t) (H:paired s v t)
   (X:track (mark s)) (Y:track (mark v)) :
   ~middle t /\ (same s (prototype t) \/ same v (prototype t)).
Proof.
  destruct (rises _ _ _ X Y T (relation _ _ _ H X Y)) as [J|J].
  - destruct (exact_tags s v t T H X Y J);tauto.
  - destruct (exact_tags v s t T (reverse _ _ _ H) Y X J);tauto.
Qed.

Lemma same_price s v (H:same s v) : price s=price v.
Proof.
  assert (E:forall i,i<=16->start s i=start v i).
  { intros i I. induction i as [|i ih].
    - reflexivity.
    - change (align (start s i+16) (tag s (S i))=align (start v i+16) (tag v (S i))).
      rewrite ih,H by lia. reflexivity. }
  unfold price. now rewrite E.
Qed.
Lemma transfer s v w t (T:neighbor t) (H:paired s v t) (E:same s w) :
   same v (swap w t).
Proof.
  intros i I. rewrite swapped by assumption.
  destruct H as (J&K&G). destruct (Nat.eq_dec i t) as [->|N].
  - rewrite left,<-K. apply E;unfold neighbor in T;lia.
  - destruct (Nat.eq_dec i (S t)) as [->|M].
    + rewrite right,<-J. apply E;lia.
    + rewrite fixed,<-G by assumption. now apply E.
Qed.
