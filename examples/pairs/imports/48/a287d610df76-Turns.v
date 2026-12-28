(* The analytic input gives one upper point for each turn. A turn has
   one reading at a given point. No root list is supplied. *)
From Stdlib Require Import List Arith PeanoNat ZArith Bool Lia.
Import ListNotations.
Open Scope nat_scope.

Record data (k:nat) (A:Type) := {
  test:A->Prop;
  side:A->Z;
  turn:A->nat->Prop;
  point:nat->A;
  mirror:A->A;
  middle:A;
  cases:forall a b:A,{a=b}+{a<>b};
  distinct:forall a i j,turn a i -> turn a j -> i=j;
  see:forall i,i<k/2 -> test (point i) /\ (0<side (point i))%Z /\ turn (point i) (S i);
  twice:forall x,mirror (mirror x)=x;
  reflection:forall x,test x->test (mirror x) /\ side (mirror x)=(-side x)%Z;
  center:side middle=0%Z;
  odd:k mod 2=1->test middle;
  degree:forall xs,NoDup xs->(forall x,In x xs->test x)->length xs<=k
}.
Arguments test {_ _} _ _.
Arguments side {_ _} _ _.
Arguments turn {_ _} _ _ _.
Arguments point {_ _} _ _.
Arguments mirror {_ _} _ _.
Arguments middle {_ _} _.
Arguments cases {_ _} _ _ _.
Arguments distinct {_ _} _ _ _ _ _ _.
Arguments see {_ _} _ _ _.
Arguments twice {_ _} _ _.
Arguments reflection {_ _} _ _ _.
Arguments center {_ _} _.
Arguments odd {_ _} _ _.
Arguments degree {_ _} _ _ _ _.

Lemma injective_list {A B:Type} (f:A->B) (xs:list A) (nd:NoDup xs)
 (h:forall a b,In a xs->In b xs->f a=f b->a=b) : NoDup (map f xs).
Proof.
  induction nd as [|x xs fresh nd ih];[constructor|]. simpl. constructor.
  - intro m. apply in_map_iff in m. destruct m as [y [eq mem]].
    assert (y=x) by (apply h;[right|left|];auto). subst y;tauto.
  - apply ih. intros a b m n. apply h;right;assumption.
Qed.

Section count.
Context {A:Type} {k:nat} (s:data k A).
Definition upper := map (point s) (seq 0 (k/2)).
Definition lower := map (mirror s) upper.
Definition spare := if k mod 2=?1 then [middle s] else [].
Definition roster := (upper++lower)++spare.

Lemma above x (p:In x upper) : test s x /\ (0<side s x)%Z.
Proof.
  apply in_map_iff in p. destruct p as [i [<- m]]. apply in_seq in m.
  destruct (see s i ltac:(lia)) as [a [b _]]. auto.
Qed.
Lemma below x (p:In x lower) : test s x /\ (side s x<0)%Z.
Proof.
  apply in_map_iff in p. destruct p as [i [<- m]].
  destruct (above i m) as [ok high]. destruct (reflection s i ok) as [yes eq]. split;auto;lia.
Qed.

Lemma unique : NoDup roster.
Proof.
  assert (up:NoDup upper).
  { apply injective_list;[apply seq_NoDup|].
    intros i j m n eq. apply in_seq in m,n.
    destruct (see s i ltac:(lia)) as [_ [_ a]], (see s j ltac:(lia)) as [_ [_ b]].
    rewrite eq in a. exact (Nat.succ_inj _ _ (distinct s _ _ _ a b)). }
  assert (lo:NoDup lower).
  { apply injective_list;[exact up|]. intros a b _ _ same.
    apply (f_equal (mirror s)) in same. rewrite !twice in same. assumption. }
  assert (dis:forall x,In x upper -> ~In x lower).
  { intros x a b. pose proof (above x a). pose proof (below x b). lia. }
  apply NoDup_app.
  - apply NoDup_app;assumption.
  - unfold spare. destruct (k mod 2=?1);[constructor;[auto|constructor]|constructor].
  - intros x h p. apply in_app_iff in h.
    unfold spare in p. destruct (k mod 2=?1);[|contradiction].
    destruct p as [<-|[]]. pose proof (center s).
    destruct h as [h|h]; [apply above in h|apply below in h];lia.
Qed.

Theorem price : length roster=k.
Proof.
  unfold roster,lower,upper,spare. rewrite !length_app,!length_map,length_seq.
  pose proof (Nat.div_mod k 2 ltac:(lia)). pose proof (Nat.mod_upper_bound k 2 ltac:(lia)).
  destruct (Nat.eqb_spec (k mod 2) 1);cbn [length];lia.
Qed.

Lemma sound x (h:In x roster) : test s x.
Proof.
  unfold roster in h. rewrite !in_app_iff in h.
  destruct h as [[u|l]|r];[apply above|apply below|];auto.
  unfold spare in r. destruct (Nat.eqb_spec (k mod 2) 1) as [yes|no];[|contradiction].
  destruct r as [<-|[]]. apply odd;assumption.
Qed.
Theorem every x : In x roster <-> test s x.
Proof.
  split;[apply sound|]. intro ok. destruct (in_dec (cases s) x roster) as [m|fresh];auto.
  assert (nd:NoDup (x::roster)) by (constructor;[assumption|apply unique]).
  assert (p:forall y,In y (x::roster)->test s y).
  { intros y [<-|m];[assumption|apply sound;auto]. }
  pose proof (degree s _ nd p). pose proof price. cbn [length] in *. lia.
Qed.

Theorem on_line x : test s x /\ side s x=0%Z <-> k mod 2=1 /\ x=middle s.
Proof.
  split.
  - intros [root real]. apply every in root. unfold roster in root.
    rewrite !in_app_iff in root. destruct root as [[u|l]|m].
    + pose proof (above _ u). lia.
    + pose proof (below _ l). lia.
    + unfold spare in m. destruct (Nat.eqb_spec (k mod 2) 1);[|contradiction].
      destruct m as [<-|[]];auto.
  - intros [r ->]. split;[apply odd|apply center];auto.
Qed.
End count.

Definition exact_count k :=
  forall (A:Type) (s:data k A),
  exists xs,NoDup xs /\ length xs=k /\ forall x,In x xs <-> test s x.
Definition real_count k :=
  forall (A:Type) (s:data k A) x,test s x /\ side s x=0%Z <-> k mod 2=1 /\ x=middle s.
Theorem all k : exact_count k.
Proof. intros A s. exists (roster s). split;[apply unique|split;[apply price|apply every]]. Qed.
Theorem axis k : real_count k.
Proof. intros A s. apply on_line. Qed.
