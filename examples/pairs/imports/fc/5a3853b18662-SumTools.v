(* Elementary sums, all on 0,...,n-1. *)
From Stdlib Require Import Arith PeanoNat List Bool Lia.
Require Import PrefixRead ChangedNames.
Import ListNotations.

Definition tick (b:bool) := if b then 1 else 0.
Definition weight n (H:Plan) := sum n (fun i=>tick (H i)).

Lemma raise n (f g:Word) : (forall i,i<n -> f i<=g i) -> sum n f<=sum n g.
Proof.
  induction n;intro H;[easy|].
  specialize (IHn ltac:(intros;apply H;lia)). specialize (H n (Nat.lt_succ_diag_r n)).
  cbn [sum];lia.
Qed.
Lemma equal n (f g:Word) : (forall i,i<n -> f i=g i) -> sum n f=sum n g.
Proof. intro H. apply Nat.le_antisymm;apply raise;intros;rewrite H by easy;easy. Qed.
Lemma add n (f g:Word) : sum n (fun i=>f i+g i)=sum n f+sum n g.
Proof. induction n;cbn;lia. Qed.
Lemma constant n t : sum n (fun _=>t)=n*t.
Proof. induction n;cbn;lia. Qed.
Lemma scale n (f:Word) d : sum n (fun i=>d*f i)=d*sum n f.
Proof. induction n;cbn;nia. Qed.
Lemma change_order n m (f:nat->nat->nat) :
  sum n (fun i=>sum m (f i))=sum m (fun j=>sum n (fun i=>f i j)).
Proof.
  induction n.
  - cbn [sum]. rewrite constant;lia.
  - cbn [sum]. rewrite IHn,add. easy.
Qed.
Lemma selection n (f:Word) k : k<n ->
  sum n (fun i=> if k=?i then f i else 0)=f k.
Proof.
  induction n;intro H;[lia|]. cbn [sum]. destruct (Nat.eqb_spec k n) as [-> |N].
  - rewrite (equal n _ (fun _=>0)),constant;[lia|].
    intros i I. destruct (Nat.eqb_spec n i);easy || lia.
  - rewrite IHn by lia;lia.
Qed.
Lemma exists_cost n (h:Plan) :
   existsb h (seq 0 n)=true -> 1<=weight n h.
Proof.
  rewrite existsb_exists. intros [x [X H]]. apply in_seq in X.
  unfold weight. rewrite <-(selection n (fun _=>1) x ltac:(lia)).
  apply raise. intros i _. destruct (Nat.eqb_spec x i);[subst;rewrite H;easy|lia].
Qed.

Lemma hit n (H:Plan) :
  weight n H=length (filter H (seq 0 n)).
Proof.
  induction n;[easy|]. rewrite seq_S,filter_app,length_app. cbn [sum filter].
  unfold weight in *. cbn [sum]. rewrite IHn. replace (0+n) with n by lia.
  unfold tick. destruct (H n);easy.
Qed.
Lemma window_price n r (h:Plan) (f:Word) :
    (forall i,i<n -> h i=true -> f i<r) ->
    (forall i j,i<n -> j<n -> h i=true -> h j=true -> f i=f j -> i=j) ->
    weight n h<=r.
Proof.
  intros B D. rewrite hit.
  rewrite <-(length_map f (filter h (seq 0 n))),<-(length_seq r 0).
  apply NoDup_incl_length.
  - apply unique_on;[apply NoDup_filter,seq_NoDup|].
    intros i j I J E. rewrite filter_In,in_seq in I,J. apply D;easy || lia.
  - intros a M. apply in_map_iff in M as [i [<- I]]. rewrite filter_In,in_seq in I.
    apply in_seq. specialize (B i ltac:(lia) (proj2 I));lia.
Qed.

Lemma capacity n s r (f g:Word) (h:Plan) :
  small n s f -> small n r g -> complete n f g ->
  sum n (fun x=>tick (h (f x))) <= r*weight s h.
Proof.
  intros F G E.
  pose proof (proj1 (complete_iff _ _ _) E) as J.
  transitivity (sum n (fun x=> sum s (fun y=>if f x=?y then tick (h y) else 0))).
  - apply raise. intros x X. rewrite selection by auto. easy.
  - rewrite (change_order n s (fun x y=>if f x=?y then tick (h y) else 0)).
    unfold weight. rewrite <-scale. apply raise. intros y _.
    destruct (h y).
    + change (weight n (fun x=> f x=?y) <=r*1).
      rewrite Nat.mul_1_r. apply (window_price n _ _ g);[auto|].
      intros i j I K B C D. rewrite Nat.eqb_eq in B,C.
      apply (J _ _ I K);congruence.
    + unfold tick. rewrite (equal n _ (fun _=>0)),constant;[lia|].
      intros;destruct Nat.eqb;easy.
Qed.

Lemma splice n m f : sum (n+m) f = sum n f + sum m (fun x=>f (n+x)).
Proof.
  induction m;[rewrite Nat.add_0_r;cbn;lia|].
  rewrite Nat.add_succ_r. cbn. now rewrite IHm,Nat.add_assoc.
Qed.
Lemma blocks p q f :
  sum (p*q) f=sum p (fun i=>sum q (fun t=>f (i*q+t))).
Proof.
  induction p;[easy|]. rewrite Nat.mul_succ_l,splice. cbn [sum]. rewrite IHp;easy.
Qed.
Definition moved q (f:Word) x := negb (f x=?x/q).
Lemma change_count p q f : 0<q -> weight (p*q) (moved q f)=cost p q f.
Proof.
  intro Q. unfold weight,cost. rewrite blocks. apply equal. intros i _.
  unfold fee,keep. rewrite <-(hit q (fun t=> f (i*q+t)=?i)).
  assert (A : sum q (fun t=>tick (moved q f (i*q+t))) + weight q (fun t=>f (i*q+t)=?i)=q).
  { unfold weight. rewrite <-add. transitivity (sum q (fun _=>1));[|rewrite constant;lia].
    apply equal;intros t T. unfold moved.
    replace ((i*q+t)/q) with i by
      (rewrite Nat.add_comm,Nat.div_add,Nat.div_small by lia;easy).
    unfold tick;destruct Nat.eqb;easy. }
  lia.
Qed.
