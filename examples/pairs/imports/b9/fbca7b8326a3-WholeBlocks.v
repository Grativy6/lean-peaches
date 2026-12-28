From Stdlib Require Import List Bool Arith PeanoNat Lia.
Require Import GoodPositions.
Import ListNotations.

Definition usable f B E :=
  forall s,NoDup s -> incl s E -> preserves f B (value s).
Definition thick (T:nat->Prop) :=
  forall k L,exists a,k<=a /\ forall i,a<=i -> i<a+L -> T i.
Definition unrestricted f B (T:nat->Prop) :=
  forall s,NoDup s -> (forall i,In i s->T i) -> preserves f B (value s).

Lemma fresh f (input:cover f) :
    exists g : nat->nat->nat->nat,forall B n L,
      n<=g B n L /\ block f B (g B n L) L.
Proof.
  destruct input as [cost [start [err h]]].
  set (beginAt:=fun B n L=>start B+n+3*((cost B+1)*L)).
  exists (fun B n L=>tile (beginAt B n L) L (err B (beginAt B n L))).
  intros B n L. set (m:=beginAt B n L).
  destruct (h B m ltac:(unfold m,beginAt;lia)) as [le test].
  assert (price:(length (err B m)+1)*L<=m/3).
  { assert (q:(length (err B m)+1)*L<=(cost B+1)*L) by nia.
    pose proof (Nat.div_mod m 3 ltac:(lia)). pose proof (Nat.mod_upper_bound m 3 ltac:(lia)).
    unfold m,beginAt in *;lia. }
  destruct (stretch _ _ _ _ _ L test price) as [t [_ u]].
  split;[eapply Nat.le_trans;[|exact t];unfold m,beginAt;lia|assumption].
Qed.

Lemma below a s (low:forall i,In i s->a<=i) :
   exists t,value s=2^a*t.
Proof.
  induction s as [|x s ih].
  - exists 0. rewrite Nat.mul_0_r;reflexivity.
  - destruct (ih ltac:(intros i h;apply low;right;assumption)) as [t eq].
    pose proof (low x (or_introl eq_refl)).
    exists (2^(x-a)+t). simpl. rewrite eq,Nat.mul_add_distr_l,<-Nat.pow_add_r.
    replace (a+(x-a)) with x by lia. reflexivity.
Qed.

Lemma chunk a r s (nd:NoDup s) (sub:incl s (seq a r)) :
   exists t,t<2^r /\ value s=2^a*t.
Proof.
  assert (size:forall i,In i s->a<=i<a+r).
  { intros i h. apply in_seq,sub;assumption. }
  destruct (below a s ltac:(intros i m;apply size;assumption)) as [t eq].
  exists t. split;[|assumption].
  pose proof (short (a+r) s nd ltac:(intros i m;apply size;assumption)) as top.
  rewrite eq,Nat.pow_add_r in top.
  pose proof (Nat.pow_nonzero 2 a ltac:(lia));nia.
Qed.

Lemma split_value s (p:nat->bool) :
    value s=value (filter p s)+value (filter (fun i=>negb (p i)) s).
Proof. induction s;[reflexivity|]. cbn. destruct (p a);cbn;lia. Qed.

Definition ceiling E := 2^S (list_max E).
Lemma bounded E s (nd:NoDup s) (sub:incl s E) : value s<=ceiling E.
Proof.
  apply Nat.lt_le_incl,short;[assumption|].
  intros i h. assert (p:Forall (fun i=>i<=list_max E) E) by (apply list_max_le;lia).
  rewrite Forall_forall in p. specialize (p i (sub i h)). lia.
Qed.

Lemma append f B a r E (orig:usable f B E) (test:block f (B+ceiling E) a r) :
    usable f B (E++seq a r).
Proof.
  intros s nd sub b lo. set (p:=skip E).
  assert (old:incl (filter (fun i=>negb (p i)) s) E).
  { intros i m. apply filter_In in m. unfold p,skip in m.
    destruct (in_dec Nat.eq_dec i E);[assumption|destruct m as [_ v];discriminate]. }
  assert (new:incl (filter p s) (seq a r)).
  { intros i m. apply filter_In in m. destruct m as [v w]. specialize (sub _ v).
    apply in_app_iff in sub. unfold p,skip in w.
    destruct (in_dec Nat.eq_dec i E);[discriminate|tauto]. }
  destruct (chunk _ _ _ (NoDup_filter p nd) new) as [t [small eq]].
  pose proof (bounded _ _ (NoDup_filter _ nd) old).
  pose proof (orig _ (NoDup_filter _ nd) old b lo) as first.
  rewrite (split_value s p),eq,Nat.add_comm with (n:=2^a*t),Nat.add_assoc.
  rewrite (test t small) by lia. exact first.
Qed.

Theorem infinite_choices f (input:cover f) B :
    exists T,thick T /\ unrestricted f B T.
Proof.
  destruct (fresh _ input) as [g cert].
  set (beginAt:=fun k E=>g (B+ceiling E) k k).
  set (stages:=fix go (j:nat) : list nat :=
    match j with
    | 0 => []
    | S k => let E:=go k in E++seq (beginAt k E) k
    end).
  assert (step:forall k,stages (S k)=stages k++seq (beginAt k (stages k)) k).
  { intro k. reflexivity. }
  assert (grow:forall k l,k<=l -> incl (stages k) (stages l)).
  { intros k l le. induction le;[apply incl_refl|].
    rewrite step. intros i hi. apply in_app_iff;left;auto. }
  assert (valid:forall k,usable f B (stages k)).
  { induction k as [|k ih].
    - intros s _ h. destruct s as [|i l];[apply zero_shift|].
      specialize (h i (or_introl eq_refl)). inversion h.
    - rewrite step. apply append;[assumption|unfold beginAt;apply cert]. }
  set (T:=fun i=>exists k,In i (stages k)). exists T. split.
  - intros k L. set (j:=k+L). exists (beginAt j (stages j)).
    split;[apply Nat.le_trans with (m:=j);[unfold j;lia|apply cert]|].
    intros i p q. exists (S j). rewrite step. apply in_app_iff;right. apply in_seq.
    assert (L<=j) by (unfold j;lia). lia.
  - assert (all:forall s,(forall i,In i s->T i)->exists k,incl s (stages k)).
    { intros s. induction s as [|x s ih];intro ok.
      - exists 0;intros i [].
      - destruct (ok x (or_introl eq_refl)) as [m p].
        destruct (ih ltac:(intros i z;apply ok;right;assumption)) as [n q].
        exists (m+n). intros i [<-|h].
        + exact (grow m (m+n) ltac:(lia) _ p).
        + exact (grow n (m+n) ltac:(lia) _ (q _ h)). }
    intros s nd allIn. destruct (all s allIn) as [k fits].
    apply (valid k s nd fits).
Qed.
