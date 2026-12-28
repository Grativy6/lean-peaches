(* Finite boxes for the product argument. The second pigeonhole step
   runs only inside one selected fibre. No choice principle is needed. *)
From Stdlib Require Import Arith PeanoNat List Bool Lia ZArith.
Require WordRows ProductWords.
Import ListNotations.
Open Scope nat_scope.

Definition digit (xs:list nat) i := Z.of_nat (nth i xs 0).
Definition within n m (xs:list nat) := length xs=n /\ forall v,In v xs -> v<m.

Fixpoint box (n m:nat) : list (list nat) :=
  match n with
  | O=>[[]]
  | S r=>flat_map (fun a=>map (cons a) (box r m)) (seq O m)
  end.

Lemma times_length (data:list (list nat)) (xs:list nat) :
    length (flat_map (fun a=>map (cons a) data) xs)=length xs*length data.
Proof.
  induction xs as [|x xs ih];[reflexivity|].
  cbn [flat_map length]. rewrite length_app,length_map,ih. lia.
Qed.
Lemma volume n m : length (box n m)=m^n.
Proof.
  induction n as [|n ih];[reflexivity|].
  cbn [box]. rewrite times_length,length_seq,ih,Nat.pow_succ_r'. reflexivity.
Qed.
Lemma prefix_fresh (a:nat) (xs:list (list nat)) (h:NoDup xs) :
    NoDup (map (cons a) xs).
Proof.
  induction h as [|y ys fresh _ ih];cbn [map];constructor;[|assumption].
  intro p. apply in_map_iff in p. destruct p as [v [eq inc]].
  inversion eq;subst. contradiction.
Qed.
Lemma all_fresh (data:list (list nat)) xs (d:NoDup data) (s:NoDup xs) :
  NoDup (flat_map (fun a=>map (cons a) data) xs).
Proof.
  induction s as [|x xs fresh _ ih];cbn [flat_map];[constructor|].
  apply NoDup_app;[apply prefix_fresh,d|assumption|].
  intros a left right. apply in_map_iff in left. destruct left as [u [<- m]].
  apply in_flat_map in right. destruct right as [b [inc r]].
  apply in_map_iff in r. destruct r as [v [eq _]]. inversion eq;subst;contradiction.
Qed.
Lemma distinct n m : NoDup (box n m).
Proof.
  induction n;[cbn;constructor;[tauto|constructor]|].
  apply all_fresh;[assumption|apply seq_NoDup].
Qed.

Lemma member n m xs : In xs (box n m) <-> within n m xs.
Proof.
  unfold within. revert xs. induction n as [|n ih];intro xs.
  - destruct xs;cbn;intuition discriminate.
  - cbn [box]. rewrite in_flat_map. split.
    + intros [x [idx t]]. apply in_seq in idx. apply in_map_iff in t.
      destruct t as [s [<- h]]. apply ih in h. destruct h as [len ok].
      split;[cbn;lia|intros v [<-|m0];[lia|apply ok,m0]].
    + intros [len ok]. destruct xs as [|x xs];[discriminate|].
      exists x. split.
      * apply in_seq. pose proof (ok x (in_eq _ _));lia.
      * apply in_map. apply ih. split;[cbn in len;lia|intros i q;apply ok;now right].
Qed.
Lemma fit n m xs (a:In xs (box n m)) : ProductWords.fits n m (digit xs).
Proof.
  apply member in a. destruct a as [len b].
  intros i bound. unfold digit.
  pose proof (b _ (@nth_In nat i xs 0 ltac:(lia))). lia.
Qed.
Lemma injective n m xs ys (a:In xs (box n m)) (b:In ys (box n m))
    (same:WordRows.matches n (digit xs) (digit ys)) : xs=ys.
Proof.
  apply member in a,b. unfold within in a,b. apply nth_ext with (d:=0) (d':=0);[lia|].
  intros i h. specialize (same i ltac:(lia)). unfold digit in same. lia.
Qed.

Section Labels.
Variable T:Type.
Variable label:T->list nat.

Definition choose (v:list nat) (x:T) : bool :=
   if list_eq_dec Nat.eq_dec (label x) v then true else false.

Lemma take v (xs:list T) x : In x (filter (choose v) xs) <-> In x xs /\ label x=v.
Proof.
  rewrite filter_In. unfold choose. destruct (list_eq_dec Nat.eq_dec (label x) v);
    [tauto|intuition discriminate].
Qed.
Lemma partition v xs :
  length (filter (choose v) xs)+length (filter (fun x=>negb (choose v x)) xs)=length xs.
Proof.
  induction xs as [|x xs ih];[reflexivity|].
  cbn [filter]. destruct (choose v x);cbn [negb length];lia.
Qed.

Lemma many (codes:list (list nat)) xs k (all:forall x,In x xs->In (label x) codes)
    (large:length codes*k<length xs) :
    exists ys c, length ys>k /\ (NoDup xs->NoDup ys) /\ (forall y,In y ys->In y xs /\ label y=c).
Proof.
  revert xs all large. induction codes as [|v codes ih];intros xs all large.
  - destruct xs;[cbn in large;lia|]. specialize (all t (in_eq _ _)). contradiction.
  - destruct (lt_dec k (length (filter (choose v) xs))) as [big|small].
    + exists (filter (choose v) xs),v. repeat split;try assumption.
      * apply NoDup_filter.
      * apply take in H. tauto.
      * apply take in H. tauto.
    + set (s:=filter (fun x=>negb (choose v x)) xs).
      assert (sub:forall x,In x s->In x xs /\ In (label x) codes).
      { intros x p. apply filter_In in p. destruct p as [m d]. split;[assumption|].
        destruct (all x m) as [->|q];[|assumption]. unfold choose in d.
        destruct (list_eq_dec Nat.eq_dec (label x) (label x));[discriminate|congruence]. }
      assert (lots:length codes*k<length s).
      { unfold s. pose proof (partition v xs). cbn [length] in large. nia. }
      destruct (ih s (fun x m=>proj2 (sub x m)) lots) as [ys [c [t [d r]]]].
      exists ys,c. split;[exact t|]. split;[intro h;apply d;now apply NoDup_filter|].
      intros y p. destruct (r _ p) as [u a]. split;[apply (sub y u)|exact a].
Qed.

Lemma twice codes xs (all:forall x,In x xs->In (label x) codes)
  (fresh:NoDup xs) (large:length codes<length xs) :
  exists x y,In x xs /\ In y xs /\ x<>y /\ label x=label y.
Proof.
  destruct (many codes xs 1 all ltac:(lia)) as [ys [c [l [d u]]]].
  specialize (d fresh).
  destruct ys as [|x [|y ys]];cbn in l;try lia.
  destruct (u x (in_eq _ _)) as [a e]. destruct (u y (in_cons _ _ _ (in_eq _ _))) as [b f].
  exists x,y. split;[assumption|]. split;[assumption|]. split;[|congruence].
  inversion d. intro eq;subst;apply H1;now left.
Qed.
End Labels.

Lemma anchor (T:Type) (price:T->nat) (xs:list T) (big:0<length xs) :
    exists x, In x xs /\ forall y,In y xs -> price x<=price y.
Proof.
  induction xs as [|x xs ih];[cbn in big;lia|].
  destruct xs as [|y ys].
  - exists x;split;[now left|intros z [<-|[]];lia].
  - destruct (ih ltac:(cbn;lia)) as [z [m p]].
    destruct (le_dec (price x) (price z)).
    + exists x. split;[now left|intros a [<-|q];[lia|specialize (p a q);lia]].
    + exists z. split;[now right|]. intros a [<-|q];[lia|apply p,q].
Qed.
