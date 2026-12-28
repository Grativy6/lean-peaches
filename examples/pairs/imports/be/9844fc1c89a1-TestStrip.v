(* The Pascal family has constant kth difference at every stride.
   A strip of k+1 equal trailing counts therefore covers its whole class. *)
From Stdlib Require Import Arith ZArith List Lia.
Require Import PolynomialRows SplitRows Varying.
Require RowScale OddArithmetic ShortPrice.
Open Scope Z_scope.

Definition row k n := Z.of_nat (RowScale.ways n k).
Definition zeros k n := depth (row k n).
Definition powerFlag k n := row k n =? bits (zeros k n).
Lemma live k n : 0<row k n.
Proof. unfold row. pose proof (RowScale.larger n O k (Nat.le_0_l k)).
  change (1<=RowScale.ways n k)%nat in H. lia.
Qed.
Lemma fact_live k : 0<fact k.
Proof. induction k;[easy|]. cbn [fact];apply Z.mul_pos_pos;lia. Qed.
Lemma nozero k n : row k n<>0.
Proof. pose proof (live k n);lia. Qed.
Lemma height k n : depth (poly k (Z.of_nat n))=(depth (fact k)+zeros k n)%nat.
Proof.
  rewrite poly_eq. unfold zeros,row.
  apply product_depth;[pose proof (fact_live k);lia|apply nozero].
Qed.
Lemma flagged k n : powerFlag k n=true <->
   exists e,RowScale.ways n k=OddArithmetic.power e.
Proof.
  unfold powerFlag,OddArithmetic.power. rewrite Z.eqb_eq.
  split.
  - intro E. exists (zeros k n). apply Nat2Z.inj. rewrite Nat2Z.inj_pow. exact E.
  - intros [e E]. assert (T:row k n=bits e).
    { unfold row. rewrite E,Nat2Z.inj_pow. easy. }
    unfold zeros. rewrite T. change (bits e=bits (depth (bits e))).
    assert (D:depth (bits e)=e).
    { replace (bits e) with (bits e*(2*0+1)) by ring. apply exact_pow. }
    now rewrite D.
Qed.

Definition diff (f:nat->Z) q i := f (i+q)%nat - f i.
Fixpoint tower (k:nat) (f:nat->Z) : Prop :=
  match k with
  | O=>forall i j,f i=f j
  | S d=>forall q,tower d (diff f q)
  end.
Lemma transfer k (f g:nat->Z) : tower k f -> (forall t,f t=g t) -> tower k g.
Proof.
  revert f g. induction k;intros a b H E.
  - intros i l. rewrite <-!E. apply H.
  - intro r. apply (IHk _ _ (H r)). intro t. unfold diff. now rewrite !E.
Qed.
Lemma tower_sum k : forall f g, tower k f -> tower k g ->
   tower k (fun n=>f n+g n).
Proof.
  induction k;intros f g T K.
  - intros i j. rewrite (T i j),(K i j);easy.
  - intro q. specialize (T q);specialize (K q).
    apply (transfer k _ _ (IHk _ _ T K)). intro t. unfold diff;ring.
Qed.
Lemma tower_zero k : tower k (fun _=>0).
Proof.
  induction k;[easy|]. intro q. apply (transfer _ _ _ IHk). intro;unfold diff;ring.
Qed.
Lemma moved k : forall f a, tower k f -> tower k (fun t=>f (t+a)%nat).
Proof.
  induction k;intros f a H;[intros i j;apply H|]. intro q.
  apply (transfer _ _ _ (IHk _ a (H q))). intro t. unfold diff.
  replace (t+a+q)%nat with (t+q+a)%nat by lia;easy.
Qed.
Lemma rows k : tower k (row k).
Proof.
  induction k;[intros;easy|]. intro q. induction q.
  - apply (transfer _ _ _ (tower_zero k)). intro t. unfold diff. now rewrite Nat.add_0_r,Z.sub_diag.
  - apply (transfer _ _ _ (tower_sum _ _ _ (moved _ _ q IHk) IHq)). intro t.
    unfold diff,row. rewrite Nat.add_succ_r,RowScale.legal,Nat2Z.inj_add. ring.
Qed.

Lemma extend k (r q:nat) m :
   forall (f:nat->Z) z,tower k f ->
    (forall i,(i<=k)%nat -> (m|f (r+q*i)%nat-z)) ->
    forall i,(m|f (r+q*i)%nat-z).
Proof.
  induction k;intros f z T H i.
  - rewrite (T _ (r+q*0)%nat);now apply H.
  - assert (D:forall j,(j<=k)%nat -> (m|diff f q (r+q*j)%nat-0)).
    { intros j J. unfold diff. rewrite Z.sub_0_r.
      replace (r+q*j+q)%nat with (r+q*(S j))%nat by nia.
      replace (f (r+q*(S j))%nat-f (r+q*j)%nat)
         with ((f (r+q*(S j))%nat-z)-(f (r+q*j)%nat-z)) by ring.
      apply Z.divide_sub_r;apply H;lia. }
    pose proof (IHk _ _ (T q) D) as P.
    induction i;[apply H;lia|]. specialize (P i). unfold diff in P.
    replace (r+q*(S i))%nat with (r+q*i+q)%nat by nia.
    replace (f (r+q*i+q)%nat-z)
       with ((f (r+q*i+q)%nat-f (r+q*i)%nat-0)+(f (r+q*i)%nat-z)) by ring.
    now apply Z.divide_add_r.
Qed.

Lemma residue x j : x<>0 ->
    (depth x=j <-> (bits (S j)|x-bits j)).
Proof.
  intro T. rewrite twice. split.
  - intros <-. destruct (extract _ T) as [v V].
    exists v. rewrite V at 1;ring.
  - intros [v V]. replace x with (bits j*(2*v+1)) by nia. apply exact_pow.
Qed.
Lemma stable k r q : (forall i,(i<=k)%nat -> zeros k (r+q*i)=zeros k r) ->
   forall i,zeros k (r+q*i)=zeros k r.
Proof.
  unfold zeros. intro A. intro i. apply residue;[apply nozero|].
  apply (extend _ r q _ _ _ (rows k)).
  intros j J. now apply residue;[apply nozero|apply A].
Qed.

Lemma strict k n r : (0<k)%nat -> (r<n)%nat -> RowScale.hit n k ->
   (zeros k r<zeros k n)%nat.
Proof.
  intros K R H. destruct k;[lia|].
  pose proof (ShortPrice.grows (S r) n (S k) R) as E.
  rewrite RowScale.legal in E. pose proof (live k r) as P.
  assert (U:row (S k) r<row (S k) n) by (unfold row in *;lia).
  destruct H as [_ H]. apply flagged in H. unfold powerFlag in H. apply Z.eqb_eq in H.
  destruct (le_dec (zeros (S k) n) (zeros (S k) r)) as [J|J];[exfalso|lia].
  pose proof (proj2 (divides_depth _ _ (nozero (S k) r)) J) as D.
  pose proof (Z.divide_pos_le _ _ (live _ _) D). lia.
Qed.

Open Scope nat_scope.
Definition mixed k d r := exists x y,
  x mod 2^d=r /\ y mod 2^d=r /\ zeros k x<zeros k y.
Definition varies k d r :=
  existsb (fun j=>negb (Nat.eqb (zeros k (r+2^d*(S j))) (zeros k r))) (seq 0 k).
Lemma open_iff k d r : r<2^d -> (varies k d r=true <-> mixed k d r).
Proof.
  intro L. split.
  - unfold varies. rewrite existsb_exists. intros [j [_ H]].
    rewrite Bool.negb_true_iff,Nat.eqb_neq in H.
    pose proof (Nat.mod_small r _ L) as V.
    assert (B:(r+2^d*(S j)) mod 2^d=r).
    { rewrite Nat.mul_comm,Nat.Div0.mod_add;easy. }
    destruct (Nat.lt_trichotomy (zeros k (r+2^d*S j)) (zeros k r)) as [U|[U|U]].
    + exists (r+2^d*S j),r;auto.
    + contradiction.
    + exists r,(r+2^d*S j);auto.
  - intros [x [y [A [B X]]]]. destruct (varies k d r) eqn:E;[easy|exfalso].
    assert (F:forall j,j<=k -> zeros k (r+2^d*j)=zeros k r).
    { intros [|j] J;[now rewrite Nat.mul_0_r,Nat.add_0_r|].
      destruct (Nat.eq_dec (zeros k (r+2^d*S j)) (zeros k r));[easy|].
      assert (Y:varies k d r=true).
      { apply existsb_exists. exists j. split;[apply in_seq;lia|].
        now rewrite Bool.negb_true_iff,Nat.eqb_neq. }
      congruence. }
    pose proof (stable _ _ _ F (x/2^d)) as Z1. pose proof (stable _ _ _ F (y/2^d)) as Z2.
    pose proof (Nat.pow_nonzero 2 d ltac:(lia)) as W.
    replace (r+2^d*(x/2^d)) with x in Z1 by (pose proof (Nat.div_mod x _ W);lia).
    replace (r+2^d*(y/2^d)) with y in Z2 by (pose proof (Nat.div_mod y _ W);lia). lia.
Qed.

Lemma mixed_bound k d rs : NoDup rs -> (forall r,In r rs -> mixed k d r) -> length rs<=k.
Proof.
  intros N T. apply (bound k d _ _ _ _ (monic k) _ N).
  intros r R. destruct (T r R) as [x [y [A [B G]]]].
  exists (depth (poly k (Z.of_nat x))),x,y. split;[easy|]. split;[easy|].
  assert (non:forall i,poly k (Z.of_nat i)<>0%Z).
  { intro i. rewrite poly_eq. intro E. apply Z.mul_eq_0 in E.
    pose proof (fact_live k);pose proof (nozero k i). unfold row in *;lia. }
  rewrite !divides_depth by apply non. rewrite !height. lia.
Qed.

Lemma carries k d n : 0<k -> RowScale.hit n k -> 2^d<=n -> mixed k d (n mod 2^d).
Proof.
  intros K H L. pose proof (Nat.mod_upper_bound n (2^d) (Nat.pow_nonzero 2 d ltac:(lia))) as V.
  exists (n mod 2^d),n. split;[now apply Nat.mod_small|].
  split;[easy|]. apply strict;easy || lia.
Qed.
Lemma down k d r : mixed k (S d) r -> mixed k d (r mod 2^d).
Proof.
  intros [x [y [A [B X]]]]. exists x,y.
  assert (L:forall i,i mod 2^d=(i mod 2^S d) mod 2^d).
  { intro i. pose proof (Nat.div_mod i (2^S d) (Nat.pow_nonzero 2 _ ltac:(lia))) as H.
    rewrite Nat.pow_succ_r in H by lia.
    replace i with (i mod 2^S d+(2*(i/2^S d))*2^d) at 1 by (rewrite Nat.pow_succ_r by lia;nia).
    now rewrite Nat.Div0.mod_add. }
  split;[now rewrite <-A|split;[now rewrite <-B|easy]].
Qed.
