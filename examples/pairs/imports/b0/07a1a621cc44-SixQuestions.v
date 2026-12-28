From Stdlib Require Import List Arith PeanoNat Bool Lia.
Require Import FirstCatch PrimeWalk.
Import ListNotations.
Require Import PrimeClasses.
Require Import ColumnCover PanelMenus.
Require Import GrowingLists Panels820.
Require Import Fork820.

Definition core := [2;5;7;41;43].
Definition four := [269;271;809;811].
Definition outer := [2;5;7;43].
Definition hinge := [41].
Definition three := [3;163;409].
Definition six := [3;13;19;89;163;409].
Definition extra := [3;19;163;409].
Definition paired := [7;43].

Definition lesson I :=
  B.valid 820 3 I /\ B.value 820 I<>1 /\ forall p,In p core -> ~Nat.divide p (B.value 820 I).
Definition showsAll (W:family) :=
  forall p,D.prime p -> ((forall I,In I W -> Nat.divide p (B.value 820 I)) <-> In p four).
Definition uses (W:family) S := forall i, In i S <-> exists I,In I W /\ In i I.
Definition teaches W S := (forall I,In I W -> lesson I) /\ showsAll W /\ uses W S.
Definition feasible e u := exists W S, length W<=e /\ length S<=u /\ teaches W S.
Definition crosses i p := negb (tick 820 p i).
Definition strikes P i := filter (crosses i) P.
Definition rejects P I := filter (fun p=>existsb (fun i=>crosses i p) I) P.
Definition bill i := length (strikes outer i) + 2*length (strikes hinge i).
Definition localRule i :=
  negb (forallb (fun p=>tick 820 p i) four) ||
  ((bill i <=? 2) && (negb (bill i =? 2) ||
    ((length (strikes six i)<=?1) &&
      (length (strikes outer i)+2*length (strikes three i)<=?2) &&
      ((length (strikes six i)=?0) ||
       (length (strikes paired i)+length (strikes extra i)<=?1))))).
Lemma local_table : forallb localRule (seq 0 820)=true.
Proof. vm_compute;easy. Qed.

Lemma accounting {A:Type} (xs:list A) (f g:A->list nat) a b
    (h:forall x,In x xs -> length (f x)+a*length (g x)<=b) :
    length (flat_map f xs)+a*length (flat_map g xs)<=b*length xs /\
    (b*length xs<=length (flat_map f xs)+a*length (flat_map g xs) ->
     forall x,In x xs -> b<=length (f x)+a*length (g x)).
Proof.
  induction xs as [|x xs IH].
  - cbn [flat_map length In];split;[lia|tauto].
  - specialize (IH ltac:(intros;apply h;right;easy)).
    specialize (h x (or_introl eq_refl)).
    cbn [flat_map length In]. rewrite !length_app,Nat.mul_add_distr_l,Nat.mul_succ_r.
    split;[lia|intros eq i [<-|m];[lia|apply (proj2 IH);[lia|easy]]].
Qed.
Lemma cover {A:Type} (xs:list A) (f:A->list nat) P (d:NoDup P)
    (h:forall p,In p P -> exists x,In x xs /\ In p (f x)) :
    length P<=length (flat_map f xs).
Proof. apply NoDup_incl_length;[easy|intros p m;apply in_flat_map;auto]. Qed.
Lemma crosses_ok i p (pr:D.prime p) (cap:i<=820) :
    crosses i p=true <-> ~ Nat.divide p (B.bin 820 i).
Proof.
  unfold crosses. rewrite negb_true_iff,<-not_true_iff_false,
    (tested 820 p i (Nat.le_refl _) pr cap);easy.
Qed.
Lemma exc I p (valid:B.valid 820 3 I) (pr:D.prime p) (x:~Nat.divide p (B.value 820 I)) :
    exists i,In i I /\ crosses i p=true.
Proof.
  apply (proj1 (existsb_exists (fun i=>crosses i p) I)). destruct (existsb (fun i=>crosses i p) I) eqn:E;[easy|].
  exfalso;apply x,B.common. intros i h. destruct (tick 820 p i) eqn:T.
  - apply tested;[lia|easy|apply Nat.lt_le_incl;apply (proj2 valid);easy|easy].
  - exfalso;apply not_true_iff_false in E;apply E,existsb_exists;exists i;split;[easy|].
    unfold crosses;rewrite T;easy.
Qed.
Lemma assemble P I (d:NoDup P) : length (rejects P I)<=length (flat_map (strikes P) I).
Proof.
  apply cover;[apply NoDup_filter;easy|].
  intros p h;apply filter_In in h. destruct h as [m t].
  apply existsb_exists in t. destruct t as [i [a b]]. exists i;split;[easy|apply filter_In;easy].
Qed.

Lemma designated L (cert:unique L && forallb primeb L=true) :
    NoDup L /\ forall p,In p L -> D.prime p.
Proof.
  rewrite andb_true_iff,forallb_forall in cert.
  split;[apply unique_list;easy|intros p m;apply primal;apply (proj2 cert);easy].
Qed.
Lemma used W S I i (z:teaches W S) (h:In I W) (x:In i I) : In i S.
Proof. apply (proj2 (proj2 z));exists I;easy. Qed.

Lemma active W S i (z:teaches W S) (hi:In i S) :
    bill i<=2 /\ (bill i=2 -> length (strikes six i)<=1 /\
    length (strikes outer i)+2*length (strikes three i)<=2 /\
    (length (strikes six i)=0 \/ length (strikes paired i)+length (strikes extra i)<=1)).
Proof.
  destruct (proj1 (proj2 (proj2 z) i) hi) as [I [h m]].
  pose proof (proj2 (proj1 (proj1 z I h)) i m) as u. unfold B.inside in u.
  assert (T:forallb (fun p=>tick 820 p i) four=true).
  { apply forallb_forall;intros p a.
    pose proof (proj2 (designated four ltac:(vm_compute;easy)) p a) as pr.
    apply tested;[lia|easy|lia|].
    exact (proj1 (B.common 820 I p) (proj2 (proj1 (proj2 z) p pr) a I h) i m). }
  pose proof (proj1 (forallb_forall _ _) local_table i ltac:(apply in_seq;lia)) as L.
  unfold localRule in L. rewrite T in L;cbn [negb orb] in L.
  rewrite !andb_true_iff,!orb_true_iff,!andb_true_iff,!orb_true_iff,negb_true_iff,
      !Nat.leb_le,Nat.eqb_neq,Nat.eqb_eq in L. tauto.
Qed.

Lemma paid W S I P (z:teaches W S) (h:In I W) (d:NoDup P) (a:incl P core) :
    length P<=length (flat_map (strikes P) I).
Proof.
  apply cover;[easy|]. intros p m.
  pose proof (proj2 (designated core ltac:(vm_compute;easy)) p (a p m)) as pr.
  destruct (proj1 z I h) as [v [_ missing]].
  destruct (exc I p v pr (missing p (a _ m))) as [i [b e]].
  exists i;split;[easy|apply filter_In;easy].
Qed.
Lemma outer_min W S I (z:teaches W S) (h:In I W) :
    4<=length (flat_map (strikes outer) I).
Proof.
  apply (paid W S I outer z h);[apply unique_list;easy|].
  intros p m;cbn [outer core In] in *;tauto.
Qed.
Lemma tight W S i (z:teaches W S) (hi:In i S) : bill i=2.
Proof.
  destruct (proj1 (proj2 (proj2 z) i) hi) as [I [h m]].
  assert (v:1<=length (flat_map (strikes hinge) I)).
  { apply (paid W S I hinge z h);[apply unique_list;easy|].
    intros p r;cbn [hinge core In] in *;tauto. }
  pose proof (outer_min _ _ _ z h).
  pose proof (proj1 (proj1 (proj1 z I h))).
  pose proof (accounting I (strikes outer) (strikes hinge) 2 2
    (fun j X=>proj1 (active _ _ j z (used _ _ _ j z h X)))) as C.
  apply Nat.le_antisymm;[exact (proj1 (active _ _ i z hi))|].
  exact (proj2 C ltac:(lia) _ m).
Qed.
Definition charged W S i (z:teaches W S) (hi:In i S) :=
  proj2 (active W S i z hi) (tight W S i z hi).
Definition extraTrue l := unique l && forallb primeb l &&
    forallb (fun p=>negb (occurs p four)) l.
Lemma required_test W S p (z:teaches W S) (pr:D.prime p) (out:~In p four) :
    exists I,In I W /\ exists i,In i I /\ crosses i p=true.
Proof.
  destruct (existsb (fun I=>existsb (fun i=>crosses i p) I) W) eqn:T.
  - apply existsb_exists in T;destruct T as [I [m e]];apply existsb_exists in e;exists I;easy.
  - exfalso;apply out. apply (proj1 (proj1 (proj2 z) p pr)).
    intros I m. destruct (B.divides p (B.value 820 I) pr) as [k|k];[easy|].
    exfalso;apply not_true_iff_false in T;apply T,existsb_exists;exists I;split;[easy|].
    apply existsb_exists;exact (exc _ _ (proj1 (proj1 z I m)) pr k).
Qed.
Lemma required_group W S P (z:teaches W S) (a:extraTrue P=true) :
    NoDup P /\ forall p,In p P -> exists I,In I W /\ exists i, In i I /\ crosses i p=true.
Proof.
  unfold extraTrue in a;apply andb_true_iff in a;destruct a as [e x].
  destruct (designated _ e) as [d f];split;[easy|].
  intros p m;apply (required_test _ _ p z (f _ m)).
  apply forallb_forall with (x:=p) in x;[|easy].
  rewrite <-membership;apply negb_true_iff in x;congruence.
Qed.
Lemma need W S P (z:teaches W S) (a:extraTrue P=true) :
    length P<=length (flat_map (rejects P) W).
Proof.
  destruct (required_group W S P z a) as [d h].
  apply cover;[easy|]. intros p m. destruct (h _ m) as [I [g b]].
  exists I;split;[easy|]. apply filter_In;split;[easy|apply existsb_exists;easy].
Qed.
Lemma need_stock W S (z:teaches W S) : 6<=length (flat_map (strikes six) S).
Proof.
  destruct (required_group W S six z ltac:(vm_compute;easy)) as [d h].
  apply (cover S (strikes six) six d). intros p m. destruct (h _ m) as [I [g [i [b e]]]].
  exists i;split;[exact (used _ _ _ _ z g b)|apply filter_In;easy].
Qed.

Lemma one W S I (z:teaches W S) (h:In I W) : length (rejects three I)<=1.
Proof.
  pose proof (proj1 (proj1 (proj1 z I h))).
  pose proof (outer_min _ _ _ z h).
  pose proof (proj1 (accounting I (strikes outer) (strikes three) 2 2
    (fun i m=>proj1 (proj2 (charged _ _ i z (used _ _ _ _ z h m)))))).
  apply (Nat.le_trans _ _ _ (assemble three I ltac:(apply unique_list;easy)));lia.
Qed.
Lemma all_live W S (z:teaches W S) (cap:length S<=6) :
    forall i,In i S -> 1<=length (strikes six i).
Proof.
  pose proof (need_stock W S z).
  assert (m:forall i,In i S->length (strikes six i)+0*length (@nil nat)<=1).
  { intros i v;pose proof (proj1 (charged _ _ i z v));lia. }
  pose proof (accounting S (strikes six) (fun _=>[]) 0 1 m) as C.
  intros i v;pose proof (proj2 C ltac:(lia) _ v) as X;lia.
Qed.
Lemma two W S I (z:teaches W S) (h:In I W) (cap:length S<=6) :
    length (rejects extra I)<=1.
Proof.
  pose proof (proj1 (proj1 (proj1 z I h))).
  assert (low:2<=length (flat_map (strikes paired) I)).
  { apply (paid W S I paired z h);[apply unique_list;easy|].
    intros p r;cbn [paired core In] in *;tauto. }
  assert (m:forall i,In i I->length (strikes paired i)+1*length (strikes extra i)<=1).
  { intros i v. pose proof (used _ _ _ _ z h v) as Hs.
    pose proof (all_live _ _ z cap i Hs).
    pose proof (proj2 (proj2 (charged _ _ i z Hs)));lia. }
  pose proof (proj1 (accounting I (strikes paired) (strikes extra) 1 1 m)).
  apply (Nat.le_trans _ _ _ (assemble extra I ltac:(apply unique_list;easy)));lia.
Qed.

Lemma combine_count {A:Type} (xs:list A) (f:A->list nat)
    (h:forall i,In i xs -> length (f i)<=1) : length (flat_map f xs)<=length xs.
Proof.
  pose proof (proj1 (accounting xs f (fun _=>[]) 0 1
      ltac:(intros i m;specialize (h i m);lia)));lia.
Qed.
Theorem prices W S (z:teaches W S) :
    3<=length W /\ 6<=length S /\ (4<=length W \/ 7<=length S).
Proof.
  split.
  - eapply Nat.le_trans;[exact (need W S three z ltac:(vm_compute;easy))|].
    exact (combine_count W (rejects three) (fun I h=>one _ _ I z h)).
  - split.
    + eapply Nat.le_trans;[exact (need_stock _ _ z)|].
      exact (combine_count S (strikes six) (fun i m=>proj1 (charged _ _ i z m))).
    + destruct (le_dec 7 (length S));[auto|]. left.
      eapply Nat.le_trans;[exact (need W S extra z ltac:(vm_compute;easy))|].
      exact (combine_count W (rejects extra) (fun I h=>two _ _ I z h ltac:(lia))).
Qed.
