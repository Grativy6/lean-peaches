(* Sort low bits first. A word occupies a half-open interval of keys,
   and the test never needs to expand its unconstrained high bits. *)
From Stdlib Require Import List Arith Lia ZArith.
Require Import PolynomialRows SplitRows StripeCell CleanList.
Import ListNotations.
Open Scope Z_scope.

Fixpoint key e (k:Z) :=
 match e with
 | O=>0
 | S j=>key j (Z.div2 k)+if Z.odd k then bits j else 0
 end.
Lemma low e x : 0<=key e x<bits e.
Proof.
  revert x. induction e;intro x;[change (0<=0<1);lia|].
  specialize (IHe (Z.div2 x)). cbn [key]. rewrite twice.
  destruct (Z.odd x);lia.
Qed.
Lemma same_key e x y : (bits e|x-y) -> key e x=key e y.
Proof.
  revert x y. induction e;intros x y [m M];[easy|].
  rewrite twice in M.
  pose proof (Z.div2_odd x) as X. pose proof (Z.div2_odd y) as Y.
  replace (m*(2*bits e)) with (2*(m*bits e)) in M by ring.
  cbn [key]. destruct (Z.odd x),(Z.odd y);cbn [Z.b2z] in X,Y;try lia;
   rewrite (IHe (Z.div2 x) (Z.div2 y));[easy|exists m;lia|easy|exists m;lia].
Qed.

Lemma extension e f x :
  bits f*key e x<=key (e+f) x<bits f*key e x+bits f.
Proof.
  revert x. induction e;intro x.
  - cbn [key]. rewrite Z.mul_0_r,Z.add_0_l. apply low.
  - specialize (IHe (Z.div2 x)). rewrite Nat.add_succ_l. cbn [key].
    rewrite concat. destruct (Z.odd x);nia.
Qed.
Definition size e u := bits (e-width (label u)).
Definition start e u := size e u*key (width (label u)) (word (label u)).
Definition finish e u := start e u+size e u.
Fixpoint in_order e (previous:Z) (us:list Fact) :=
  match us with
  | []=>true
  | u::rest=> let w:=start e u in
    (Nat.leb (width (label u)) e && (previous<=?w) &&
       in_order e (w+size e u) rest)%bool
  end.

Lemma place e u k : (width (label u)<=e)%nat -> fits (label u) k ->
   start e u<=key e (Z.of_nat k)<finish e u.
Proof.
  intros L F. unfold finish,start,size.
  assert (E:key (width (label u)) (word (label u))=
            key (width (label u)) (Z.of_nat k)).
  { apply same_key. unfold fits in F. rewrite <-F,Z.mod_eq by apply nonzero.
    exists (- (Z.of_nat k/bits (width (label u))));ring. }
  rewrite E. pose proof (extension (width (label u)) (e-width (label u)) (Z.of_nat k)).
  replace (width (label u)+(e-width (label u)))%nat with e in H by lia. exact H.
Qed.
Lemma later e us p k : in_order e p us=true ->
   forall u,In u us -> fits (label u) k -> p<=key e (Z.of_nat k).
Proof.
  revert p. induction us as [|u us I];intros p T v V F;[easy|].
  cbn [in_order] in T. rewrite !Bool.andb_true_iff,Nat.leb_le,Z.leb_le in T.
  destruct T as [[L P] H]. destruct V as [<-|V].
  - apply Z.le_trans with (start e u);[exact P|apply place;auto].
  - specialize (I _ H _ V F). unfold size in I. pose proof (positive (e-width (label u)));lia.
Qed.
