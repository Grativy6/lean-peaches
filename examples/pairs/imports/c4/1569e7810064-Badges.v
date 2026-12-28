(* The two local readings may use one shared codebook. The minimum
   alphabet is ten. Every challenge order below is independently checked. *)
From Stdlib Require Import Arith PeanoNat List Bool Lia.
Require Import Track Edges Orders Usage LocalRule.
Import ListNotations.

Definition encode x := if x<=?3 then x-1 else 1+x/2.
Definition decode y := if y<?3 then y+1 else (y-1)*2.
Definition reader a b := choose (decode a) (decode b).
Definition observe (f:nat->nat) (r:Rule) : Rule := fun x y=>r (f x) (f y).
Definition smallCode c (f:nat->nat) := forall a,a<17->f a<c.
Definition enough c := exists f r, smallCode c f /\ works 7 (observe f r).

Definition ok a b :=
 if a=?3 then b=?1 else if b=?3 then negb (a=?1) else (rank a+2<=?rank b).
Lemma use_table : forallb (fun a=>forallb (fun b=>
  negb (ok a b) || observe encode reader a b) (seq 1 16)) (seq 1 16)=true.
Proof. vm_compute;reflexivity. Qed.

Lemma advice s (V:valid s) (H:high s) : observe encode reader (tag s 7) (tag s 8)=true.
Proof.
  assert (E:ok (tag s 7) (tag s 8)=true).
  { destruct (shapes s V H) as [A [B C]]. unfold ok.
    destruct (Nat.eqb_spec (tag s 7) 3) as [L|L];[now apply Nat.eqb_eq,A|].
    destruct (Nat.eqb_spec (tag s 8) 3);[apply Bool.negb_true_iff,Nat.eqb_neq;now apply B|].
    now apply Nat.leb_le,C. }
  pose proof use_table as G.
  assert (live:forall i,1<=i<=16 -> 1<=tag s i<17).
  { intros i I. pose proof (V 0 i ltac:(lia) ltac:(lia)) as N.
    change (tag s 0) with 0 in N. pose proof (good s i). lia. }
  apply forallb_forall with (x:=tag s 7) in G;[|apply in_seq;apply live;lia].
  apply forallb_forall with (x:=tag s 8) in G;[|apply in_seq;apply live;lia].
  now rewrite E in G.
Qed.
Theorem ready : works 7 (observe encode reader).
Proof.
  intros s V. pose proof (preserved s 7 ltac:(unfold neighbor;lia) V) as U.
  unfold decision. destruct (observe encode reader (tag s 7) (tag s 8)) eqn:C.
  - apply (fits _ U). intro H. pose proof (advice _ U H) as D.
    destruct (exchange s 7 ltac:(unfold neighbor;lia)) as (Q&W&_).
    rewrite <-W,<-Q in D. unfold observe,reader in D,C. now rewrite (asymmetric _ _ C) in D.
  - apply (fits _ V). intro H. now rewrite (advice _ V H) in C.
Qed.
Lemma short : smallCode 10 encode.
Proof.
  intros a L. unfold encode. pose proof (Nat.div_mod a 2 ltac:(lia)).
  destruct (Nat.leb_spec a 3);lia.
Qed.

Definition labels := [1;2;3;4;6;8;10;12;14;16].
Definition tests : list (list nat) := [
  [15;13;11;9;7;5;1;4;2;16;14;12;10;8;6;3];
  [15;13;11;9;7;5;1;6;4;2;16;14;12;10;8;3];
  [15;13;11;9;7;5;1;8;6;4;2;16;14;12;10;3];
  [15;13;11;9;7;5;1;10;8;6;4;2;16;14;12;3];
  [15;13;11;9;7;5;1;12;10;8;6;4;2;16;14;3];
  [15;13;11;9;7;5;1;14;12;10;8;6;4;2;16;3];
  [15;13;11;9;7;5;1;16;14;12;10;8;6;4;2;3];
  [15;13;11;9;7;5;2;3;1;16;14;12;10;8;6;4];
  [15;13;11;9;7;5;2;4;1;16;14;12;10;8;6;3];
  [15;13;11;9;7;5;2;8;6;4;1;16;14;12;10;3];
  [15;13;11;9;7;5;2;16;14;12;10;8;6;4;1;3];
  [15;13;11;9;7;5;3;1;16;14;12;10;8;6;4;2];
  [14;12;10;8;2;16;6;4;1;15;13;11;9;7;5;3];
  [15;12;10;2;16;14;8;6;4;1;13;11;9;7;5;3];
  [14;12;8;6;2;16;10;4;1;15;13;11;9;7;5;3];
  [15;12;8;2;16;14;10;6;4;1;13;11;9;7;5;3];
  [15;13;2;16;14;12;10;8;6;4;1;11;9;7;5;3];
  [15;13;11;2;16;14;12;10;8;6;4;1;9;7;5;3];
  [15;13;11;9;2;16;14;10;8;6;4;1;12;7;5;3];
  [15;13;11;9;2;16;14;12;10;8;6;4;1;7;5;3];
  [15;13;11;9;7;2;16;10;8;6;4;1;14;12;5;3];
  [15;13;11;9;7;2;16;12;10;8;6;4;1;14;5;3];
  [15;13;11;9;7;2;16;14;12;10;8;6;4;1;5;3]].
Definition edge i j := existsb (fun xs=> (tag (plan xs) 7=?i) && (tag (plan xs) 8=?j)) tests.
Definition route i j := (edge i j || existsb (fun x=>edge i x && edge x j) labels)%bool.
Lemma test_ok : forallb (fun xs=>check (plan xs) && (512 <? price (plan xs))) tests=true.
Proof. vm_compute;reflexivity. Qed.
Lemma complete : forallb (fun a=>forallb
  (fun b=>(a=?b) || route a b || route b a) labels) labels=true.
Proof. vm_compute;reflexivity. Qed.

Lemma direct f r (W:works 7 (observe f r)) i j (E:edge i j=true) :
    r (f i) (f j)=true /\ r (f j) (f i)=false.
Proof.
  apply existsb_exists in E as [xs [I A]]. rewrite Bool.andb_true_iff,!Nat.eqb_eq in A.
  pose proof test_ok as T. apply forallb_forall with (x:=xs) in T;[|exact I].
  rewrite Bool.andb_true_iff,Nat.ltb_lt in T.
  destruct A as [<- <-].
  exact (forced _ _ _ W ltac:(unfold neighbor;lia) (checked _ (proj1 T)) (proj2 T)).
Qed.
Lemma separate f r (W:works 7 (observe f r)) i j (R:route i j=true) : f i<>f j.
Proof.
  intro H. apply Bool.orb_true_iff in R as [E|T].
  - destruct (direct _ _ W _ _ E) as [A B]. congruence.
  - apply existsb_exists in T as [x [_ K]]. apply Bool.andb_true_iff in K as [A B].
    pose proof (proj1 (direct _ _ W _ _ A)). pose proof (proj2 (direct _ _ W _ _ B)). congruence.
Qed.

Theorem injective f r (W:works 7 (observe f r)) :
   forall a b,In a labels -> In b labels -> f a=f b -> a=b.
Proof.
  intros a b A B E. pose proof complete as C.
  apply forallb_forall with (x:=a) in C;[|exact A].
  apply forallb_forall with (x:=b) in C;[|exact B].
  rewrite !Bool.orb_true_iff,Nat.eqb_eq in C.
  destruct C as [[C|C]|C];[exact C|exfalso;exact (separate _ _ W _ _ C E)|
    exfalso;exact (separate _ _ W _ _ C (eq_sym E))].
Qed.
Lemma mapping (f:nat->nat) xs : NoDup xs ->
   (forall a b,In a xs -> In b xs -> f a=f b -> a=b) -> NoDup (map f xs).
Proof.
  intros D. induction D as [|x xs N D ih];intro H;[constructor|].
  cbn [map]. constructor.
  - intro V. apply in_map_iff in V as [y [E I]]. apply N.
    rewrite (H x y ltac:(now left) ltac:(now right) (eq_sym E));assumption.
  - apply ih. intros;apply H;auto;now right.
Qed.
Theorem minimum c : enough c <-> 10<=c.
Proof.
  split.
  - intros (f&r&L&W).
    assert (D:NoDup labels).
    { unfold labels. repeat constructor;cbn [In];intuition discriminate. }
    assert (bound:forallb (fun x=>x<?17) labels=true) by reflexivity.
    assert (H:incl (map f labels) (seq 0 c)).
    { intros x X. apply in_map_iff in X as [a [<- A]].
      apply in_seq. apply forallb_forall with (x:=a) in bound;[|exact A].
      apply Nat.ltb_lt in bound. specialize (L _ bound);lia. }
    pose proof (NoDup_incl_length (mapping f _ D (injective _ _ W)) H) as Z.
    rewrite length_map,length_seq in Z. exact Z.
  - intro C. exists encode,reader. split;[|exact ready].
    intros a A. pose proof (short a A);lia.
Qed.
