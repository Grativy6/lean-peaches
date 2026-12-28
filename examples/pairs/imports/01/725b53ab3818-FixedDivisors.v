From Stdlib Require Import ZArith Lia List Bool Arith MSets.MSetPositive.
Require FlatRoster DeeperRows RowScale.
Import ListNotations.
Require Import ResidueRow TurnsScreen LiftLabels LabelProgram.
Require Import AllExponents FiniteDivisors.
Local Open Scope nat_scope.
Local Open Scope bool_scope.

Definition asks b d := b mod d =? 0.
Lemma truthful b d : asks b d=true <-> Nat.divide d b.
Proof. unfold asks;rewrite Nat.eqb_eq,Nat.Lcm0.mod_divide;easy. Qed.
Lemma same_query b c d : asks b d=asks c d <-> (Nat.divide d b <-> Nat.divide d c).
Proof.
  rewrite <- !truthful;destruct (asks b d),(asks c d);intuition discriminate.
Qed.

Definition fixed m xs := forall b c, observed m b -> observed m c ->
   (forall d,In d xs -> (Nat.divide d b <-> Nat.divide d c)) -> b mod m=c mod m.
Definition tags := seq 0 17 ++ [32].
Lemma in_tags r : In r tags <-> original r.
Proof. unfold tags,original;rewrite in_app_iff,in_seq;cbn [In];lia. Qed.

Lemma read_mod m b d (div:Nat.divide d m) : asks b d=asks (b mod m) d.
Proof.
  unfold asks. destruct div as [k E];rewrite E.
  rewrite Nat.mul_comm, Nat.Div0.mod_mul_r.
  rewrite (Nat.mul_comm d),Nat.Div0.mod_add,Nat.Div0.mod_mod;easy.
Qed.
Lemma distinct : forallb (fun b=>forallb (fun c =>
    negb (forallb (fun d=>Bool.eqb (asks b d) (asks c d)) eleven) || (b=?c)) tags) tags=true.
Proof. vm_compute;reflexivity. Qed.

Theorem enough m (h:tight m) (paid:baseDiv m) : fixed m eleven.
Proof.
  intros b c x y same. apply all_tests in paid.
  pose proof (proj1 (forallb_forall _ _) distinct _ (proj2 (in_tags _) (h b x))) as K.
  apply forallb_forall with (x:=c mod m) in K;[|apply in_tags,h;easy].
  apply orb_true_iff in K;destruct K as [K|K];[|apply Nat.eqb_eq;easy].
  exfalso;apply negb_true_iff in K;apply not_true_iff_false in K;apply K.
  apply forallb_forall. intros d a. apply Bool.eqb_true_iff.
  rewrite <- (read_mod m b d (paid _ a)),<- (read_mod m c d (paid _ a)).
  apply same_query,same;easy.
Qed.

Definition below d :=
 if d=?9 then 3 else if existsb (Nat.eqb d) [4;8;16;32] then d/2 else 1.
Definition firstSix := [2;3;5;7;11;13].
Definition pairtest x y :=
   (0 <? x) && (0 <? y) && (x <? y) &&
   existsb (Nat.eqb x) tags && existsb (Nat.eqb y) tags &&
   forallb (fun q => (q =? y) || Bool.eqb (asks x q) (asks y q)) (seq 0 33).
Lemma test11 : forallb (fun d=>pairtest (below d) d) eleven=true.
Proof. vm_compute;easy. Qed.
Lemma test6 : forallb (pairtest 1) firstSix=true.
Proof. vm_compute;easy. Qed.
Lemma lookup n xs : existsb (Nat.eqb n) xs=true <-> In n xs.
Proof.
  rewrite existsb_exists. split.
  - intros [y [m t]];apply Nat.eqb_eq in t;subst;easy.
  - intro a;exists n;split;[easy|apply Nat.eqb_refl].
Qed.

Lemma pair m x y (large:32<m) (good:pairtest x y=true) :
    observed m x /\ observed m y /\ x mod m<>y mod m /\
    forall q,q<>y -> (Nat.divide q x <-> Nat.divide q y).
Proof.
  unfold pairtest in good.
  rewrite !andb_true_iff,!Nat.ltb_lt,!lookup,!in_tags,forallb_forall in good.
  destruct good as [[[[[a b] ne] l] r] ping].
  assert (u:x mod m=x) by (apply Nat.mod_small;unfold original in l;lia).
  assert (v:y mod m=y) by (apply Nat.mod_small;unfold original in r;lia).
  split;[apply visible;[easy|now rewrite u]|].
  split;[apply visible;[easy|now rewrite v]|split;[lia|]].
  intros q miss. destruct (le_dec q 32) as [small|big].
  - specialize (ping q ltac:(apply in_seq;lia)). apply orb_true_iff in ping.
    destruct ping as [w|w];[apply Nat.eqb_eq in w;easy|apply same_query,Bool.eqb_true_iff;easy].
  - unfold original in l,r. split;intro e.
    + pose proof (Nat.divide_pos_le _ _ a e);lia.
    + pose proof (Nat.divide_pos_le _ _ b e);lia.
Qed.

Theorem compulsory m xs (large:32<m) (ok:fixed m xs) : incl eleven xs.
Proof.
  intros d h. destruct (in_dec Nat.eq_dec d xs);[easy|].
  pose proof (proj1 (forallb_forall _ _) test11 d h) as T.
  destruct (pair _ _ _ large T) as [a [b [ne u]]]. exfalso.
  apply ne,ok;[exact a|exact b|]. intros q mem;apply u;congruence.
Qed.
Fixpoint list_sum l := match l with []=>0|d::tail=>d+list_sum tail end.
Lemma fixed_bound m xs (large:32<m) (ok:fixed m xs) :
    baseDiv m /\ 11<=length xs.
Proof.
  split.
  - apply (necessary m (list_sum xs) large).
    intros b c a v test. apply (ok b c a v).
    intros d h;apply test. clear -h;induction xs as [|x xs IH];[easy|].
    cbn [list_sum]. destruct h as [<-|h];[lia|specialize (IH h);lia].
  - refine (NoDup_incl_length _ (compulsory _ _ large ok)).
    assert (e:nodup Nat.eq_dec eleven=eleven) by (vm_compute;reflexivity).
    rewrite <-e;apply NoDup_nodup.
Qed.
Theorem price_fixed m k (large:32<m) (h:tight m) :
  (exists xs,fixed m xs /\ length xs<=k) <-> baseDiv m /\ 11<=k.
Proof.
  split.
  - intros [xs [ok le]]. destruct (fixed_bound m xs large ok);split;easy || lia.
  - intros [a b]. exists eleven;split;[exact (enough m h a)|exact b].
Qed.
