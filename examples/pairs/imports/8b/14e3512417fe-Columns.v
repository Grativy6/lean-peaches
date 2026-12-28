(* Room A. Pascal differences turn a horizontal interval into a
   vertical set of congruences. This also handles modulus zero. *)
From Stdlib Require Import PeanoNat Arith ZArith Lia.
Require RowScale FlatRoster.

Definition Sums := RowScale.ways.
Definition diff k d n := (Z.of_nat (Sums (n+d) k)-Z.of_nat (Sums n k))%Z.
Definition agrees m k d n := (Z.of_nat m | diff k d n)%Z.
Definition window m k d n w := forall i,i<w -> agrees m k d (n+i).
Definition tail m k d n := forall x,n<=x -> agrees m k d x.
Definition gone m k d := forall i,0<i<=k -> Nat.divide m (FlatRoster.bin d i).

Lemma modulo m a b : (Z.of_nat m | Z.of_nat a-Z.of_nat b)%Z <-> a mod m=b mod m.
Proof.
  destruct (Nat.eq_dec m 0) as [->|P].
  - change ((0|Z.of_nat a-Z.of_nat b)%Z <-> a=b).
    split;[intros [x E];lia|intros ->;rewrite Z.sub_diag;apply Z.divide_0_r].
  - split.
    + intros [q E]. apply Nat2Z.inj. rewrite !Nat2Z.inj_mod.
      replace (Z.of_nat a) with (Z.of_nat b+q*Z.of_nat m)%Z by lia. now rewrite Z_mod_plus_full.
    + intro E. apply (f_equal Z.of_nat) in E. rewrite !Nat2Z.inj_mod in E.
      exists (Z.of_nat a/Z.of_nat m-Z.of_nat b/Z.of_nat m)%Z.
      rewrite !Z.mod_eq in E by lia. nia.
Qed.
Lemma zero m d n : agrees m 0 d n.
Proof. exists 0%Z;reflexivity. Qed.
Lemma slope1 n : Sums n 1=n+1.
Proof. unfold Sums. destruct n;[reflexivity|]. pose proof (RowScale.middle n);lia. Qed.
Lemma one m d n : agrees m 1 d n <-> Nat.divide m d.
Proof.
  unfold agrees,diff. rewrite !slope1.
  replace (Z.of_nat (n+d+1)-Z.of_nat (n+1))%Z with (Z.of_nat d-Z.of_nat 0)%Z by lia.
  rewrite modulo,Nat.Div0.mod_0_l. apply Nat.Lcm0.mod_divide.
Qed.
Lemma shift k d n : diff (S k) d (S n)=(diff (S k) d n+diff k d n)%Z.
Proof.
  unfold diff,Sums. rewrite Nat.add_succ_l,!RowScale.legal,!Nat2Z.inj_add. ring.
Qed.
Lemma down m k d n (H:agrees m (S k) d n) :
    agrees m (S k) d (S n) <-> agrees m k d n.
Proof.
  unfold agrees in *. rewrite shift.
  split;[apply Z.divide_add_cancel_r;exact H|now apply Z.divide_add_r].
Qed.
Lemma across m k d n (H:agrees m k d n) :
    agrees m (S k) d (S n) <-> agrees m (S k) d n.
Proof.
  unfold agrees in *. rewrite shift,Z.add_comm.
  split;[apply Z.divide_add_cancel_r;exact H|now apply Z.divide_add_r].
Qed.
Lemma shorten m k d n w (H:window m (S k) d n (S w)) : window m k d n w.
Proof.
  intros i I. apply (proj1 (down m k d (n+i) (H i ltac:(lia)))).
  rewrite <-Nat.add_succ_r. apply H;lia.
Qed.
Lemma constant m k d (H:forall x,agrees m k d x) n :
    agrees m (S k) d n <-> agrees m (S k) d 0.
Proof. induction n;[tauto|]. rewrite (across _ _ _ _ (H n)). exact IHn. Qed.
Theorem full m k d n : window m k d n k -> forall x, agrees m k d x.
Proof.
  induction k as [|k ih];intros H x;[apply zero|].
  specialize (ih (shorten _ _ _ _ _ H)).
  rewrite (constant _ _ _ ih x),<-(constant _ _ _ ih n).
  specialize (H 0 ltac:(lia)). now rewrite Nat.add_0_r in H.
Qed.

Lemma cast_div m x : Nat.divide m x <-> (Z.of_nat m | Z.of_nat x-Z.of_nat 0)%Z.
Proof. rewrite modulo,Nat.Div0.mod_0_l. symmetry. apply Nat.Lcm0.mod_divide. Qed.

Lemma initial m k d (H:agrees m k d 0) :
  agrees m (S k) d 0 <-> Nat.divide m (FlatRoster.bin d (S k)).
Proof.
  unfold agrees,diff,Sums in *. cbn [RowScale.ways].
  rewrite (FlatRoster.out 0 (S k)) by lia. rewrite Nat.add_0_r,!Nat2Z.inj_add.
  replace (Z.of_nat (RowScale.ways (0+d) k) + Z.of_nat (FlatRoster.bin (0+d) (S k))
      - Z.of_nat (RowScale.ways 0 k))%Z with
    (Z.of_nat (RowScale.ways (0+d) k)-Z.of_nat (RowScale.ways 0 k)+
     (Z.of_nat (FlatRoster.bin d (S k))-Z.of_nat 0))%Z by (rewrite Nat.add_0_l;lia).
  rewrite cast_div. split;[apply Z.divide_add_cancel_r;exact H|now apply Z.divide_add_r].
Qed.
Theorem vertical m k d : (forall x,agrees m k d x) <-> gone m k d.
Proof.
  induction k as [|k ih].
  - split;[intros _ i I;lia|intros;apply zero].
  - split.
    + intro H. assert (G:forall x,agrees m k d x) by (intro x;apply (down _ _ _ _ (H x));apply H).
      intros i I. destruct (Nat.eq_dec i (S k)) as [->|J].
      * apply (initial m k d (G 0)). now apply H.
      * exact (proj1 ih G i ltac:(lia)).
    + intros H x. assert (G:forall x,agrees m k d x) by (apply ih;intros i I;apply H;lia).
      rewrite (constant _ _ _ G x),(initial _ _ _ (G 0)). apply H;lia.
Qed.

Theorem complete m k d n : window m k d n k <-> gone m k d.
Proof.
  rewrite <-vertical. split;[apply full|intros A i _;apply A].
Qed.
Theorem eventual m k d n : tail m k d n <-> gone m k d.
Proof.
  split.
  - intro H. apply (complete _ _ _ n). intros i _. apply H;lia.
  - intros H x _. exact (proj2 (vertical _ _ _) H x).
Qed.

Theorem last_columns m k d n : window m k d n (k-1) ->
   forall j,2<=j<=k -> agrees m j d n.
Proof.
  induction k as [|k ih];intros W j J;[lia|].
  destruct (Nat.eq_dec j (S k)) as [->|N].
  - specialize (W 0 ltac:(lia)). now rewrite Nat.add_0_r in W.
  - replace (S k-1) with (S (k-1)) in W by lia.
    apply (ih (shorten _ _ _ _ _ W));lia.
Qed.

Lemma climb m k d n (H:forall j,1<=j<=k -> agrees m j d n) :
   forall x, agrees m k d x.
Proof.
  induction k as [|k ih];intro x;[apply zero|].
  assert (G:forall x,agrees m k d x) by (apply ih;intros;apply H;lia).
  rewrite (constant _ _ _ G x),<-(constant _ _ _ G n). apply H;lia.
Qed.

Theorem last_test m k d n (K:0<k) (W:window m k d n (k-1)) :
  tail m k d n <-> Nat.divide m d.
Proof.
  split.
  - intro H. apply eventual in H. specialize (H 1 ltac:(lia)).
    now rewrite RowScale.one_count in H.
  - intros D x _. apply (climb m k d n). intros j J.
    destruct (Nat.eq_dec j 1) as [->|N];[now apply one|].
    apply (last_columns _ _ _ _ W);lia.
Qed.
