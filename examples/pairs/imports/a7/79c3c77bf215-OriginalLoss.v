From Stdlib Require Import Arith PeanoNat ZArith Lia Bool Ring List.
Require Import PolynomialRows SplitRows ThreeCorners Segment ScaledRows WordScale
               MixedTail SmallWeights RawPrefix ReadingLayer.
Require WordLifts FlatRoster.
Import ListNotations.
Open Scope Z_scope.
Require Import HeadDegree SplitBudget AllSplits.
Require DepthWords RowScale.

(* Any integer list that evaluates to the original cleared polynomial
   on the indicated progression is a valid coefficient representation. *)
Definition represents k a d p :=
  forall t:Z,0<=t -> evaluate t p=poly k (a+bits d*t).
Definition degree k a d j :=
  exists p,represents k a d p /\ rank j p.
Definition loss k (a:Z) d (n:nat) :=
  exists i j m,degree k a d i /\ degree k a (S d) j /\
    degree k (a+bits d) (S d) m /\ (i=j+m+n)%nat.

Lemma head_split x p : evaluate x p=atC p O+x*evaluate x (tl p).
Proof. destruct p;cbn [evaluate atC nth tl];ring. Qed.
Lemma same_head p q (h:forall x,0<x -> evaluate x p=evaluate x q) :
    atC p O=atC q O.
Proof.
  set (k:=atC p O-atC q O). set (m:=Z.abs k+1).
  assert (pos:0<m) by (unfold m;lia).
  specialize (h m pos). rewrite (head_split _ p),(head_split _ q) in h.
  assert (dv:(m|k)) by (exists (evaluate m (tl q)-evaluate m (tl p));unfold k;nia).
  apply Z.divide_abs_r in dv.
  destruct (Z.eq_dec k 0) as [z|nz];[unfold k in z;lia|].
  pose proof (Z.divide_pos_le m (Z.abs k) ltac:(lia) dv). unfold m in *;lia.
Qed.

Lemma same_coefficients p q (h:forall x,0<x->evaluate x p=evaluate x q) :
   forall j,atC p j=atC q j.
Proof.
  intro j;revert p q h. induction j as [|j ih];intros p q h;[apply same_head;auto|].
  rewrite <-!tail0. apply ih. intros x pos.
  pose proof (same_head _ _ h) as eq.
  specialize (h _ pos). rewrite (head_split _ p),(head_split _ q),eq in h.
  apply (Z.mul_reg_l _ _ x ltac:(lia));lia.
Qed.

Definition direct k a d := scaled (phase k) (headrow k a d k).
Lemma signs k : phase k*phase k=1.
Proof. unfold phase. rewrite <-Z.pow_mul_l. change (1^Z.of_nat k=1).
  apply Z.pow_1_l;lia.
Qed.
Lemma direct_ok k a d : represents k a d (direct k a d).
Proof.
  intros x _. unfold direct. rewrite scale_value,coeff_eval,RawPrefix.top,Z.mul_assoc,signs;ring.
Qed.

Theorem ordinary_count k a d p t u
    (h:represents k a d p) (pos:0<=t) (addr:a+bits d*t=Z.of_nat u) :
    evaluate t p=fact k*Z.of_nat (RowScale.ways u k).
Proof. rewrite h,addr by assumption. exact (poly_eq u k). Qed.

Lemma sign_div k x v : (bits v|phase k*x) <-> (bits v|x).
Proof.
  split;[intro p|apply Z.divide_mul_r].
  replace x with (phase k*(phase k*x)) by (rewrite Z.mul_assoc,signs;ring).
  apply Z.divide_mul_r;assumption.
Qed.

Lemma raw_degree k a d j : degree k a d j <-> rank j (headrow k a d k).
Proof.
  split.
  - intros [p [matchP [u [all [yes rest]]]]]. exists u.
    assert (eq:forall i,atC p i=phase k*atC (headrow k a d k) i).
    { intro i. rewrite <-(scale_at (phase k)).
      apply same_coefficients. intros x pos.
      exact (eq_trans (matchP x ltac:(lia)) (eq_sym (direct_ok k a d x ltac:(lia)))). }
    split.
    + intro i. specialize (all i). rewrite eq,sign_div in all. assumption.
    + rewrite eq,sign_div in yes. split;[assumption|].
      intros i gt. specialize (rest i gt). rewrite eq,sign_div in rest;assumption.
  - intros [u [all [yes rest]]].
    exists (direct k a d). split;[apply direct_ok|]. exists u. unfold direct.
    split.
    + intro i. rewrite scale_at,sign_div. auto.
    + split;[rewrite scale_at,sign_div;auto|intros i gt;rewrite scale_at,sign_div;auto].
Qed.

Lemma same_loss k a d n : loss k a d n <-> drops k a d n.
Proof.
  unfold loss,drops. split;intros [i [j [m [up [l [r h]]]]]];
    exists i,j,m;[rewrite raw_degree in up,l,r|rewrite !raw_degree];auto.
Qed.

Theorem universal k d n (a:(8<=d)%nat) :
    loss k 138 d n <-> n=DepthWords.tag (Z.of_nat k) d.
Proof. rewrite same_loss. now apply AllSplits.every_depth. Qed.
