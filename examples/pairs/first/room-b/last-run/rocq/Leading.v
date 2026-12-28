(* Four selected high digits, and the floor logarithm modulo three.
   Compose with the actual periods from #143 and #145. *)
From Stdlib Require Import List ZArith Lia Arith.
Require Import FirstFour.
Require AllExponents ShortPrice RowScale.
Import ListNotations.
Open Scope bool_scope.
Open Scope Z_scope.
Local Abbreviation z := Z.of_nat.

Definition readAll n :=
  if n<=?16 then code n else if n=?33 then code 32 else read n.
Definition labels : list Z := map Z.of_nat (seq 0 17)++[32].
Definition equal (a b:Z*Z) := (fst a=?fst b)&&(snd a=?snd b).
Definition decode (key:Z*Z) := find (fun i=>equal (code i) key) labels.
Definition old r := 0<=r<=16 \/ r=32.

Lemma chart r (valid:old r) : decode (code r)=Some r.
Proof.
  assert (ok:forallb (fun i=>match decode (code i) with
    |Some y=>i=?y |None=>false end) labels=true) by (vm_compute;reflexivity).
  rewrite forallb_forall in ok.
  assert (inc:In r labels).
  { unfold labels. apply in_or_app. destruct valid as [h| ->];[left|right;left;reflexivity].
    apply in_map_iff;exists (Z.to_nat r);split;[lia|apply in_seq;lia]. }
  specialize (ok _ inc). destruct (decode (code r));[|discriminate].
  apply Z.eqb_eq in ok;congruence.
Qed.

Lemma project b m (pos:0<m) (mul:(48|m)) : code b=code (b mod m).
Proof.
  assert (low:(16|m)). { destruct mul as [u h]. exists (3*u);lia. }
  unfold code. rewrite Z.mod_mod_divide by exact low.
  assert (same:lift b mod 3=lift (b mod m) mod 3).
  { destruct mul as [u h]. set (q:=u*(b/m)). unfold lift.
    replace (b+44) with (b mod m+44+(3*q)*16) at 1 by
      (unfold q;pose proof (Z.div_mod b m ltac:(lia));nia).
    rewrite Z.div_add by lia. rewrite (Z.mul_comm 3 q),Z.mod_add by lia. reflexivity. }
  rewrite same. reflexivity.
Qed.

Lemma growth n j : (RowScale.ways n (S j)<RowScale.ways (S n) (S j))%nat.
Proof.
  rewrite RowScale.legal. apply Nat.lt_add_pos_l.
  change (RowScale.ways n 0<=RowScale.ways n j)%nat.
  apply RowScale.larger;lia.
Qed.

Lemma later n b (power:RowScale.ways n 16=(2^b)%nat) (live:(16<n)%nat) (ne:n<>33%nat) :
    (33<n /\ 32<b)%nat.
Proof.
  assert (hit:RowScale.hit n 16) by (split;[assumption|exists b;exact power]).
  pose proof (proj1 (ShortPrice.half_count n 16 hit)) as gt.
  change (33<=n)%nat in gt. split;[lia|].
  assert (high:(RowScale.ways 33 16<RowScale.ways n 16)%nat).
  { eapply Nat.lt_le_trans;[|exact (ShortPrice.grows 34 n 16 ltac:(lia))].
    change (RowScale.ways 33 16<RowScale.ways (S 33) (S 15))%nat.
    exact (growth 33 15). }
  change (RowScale.ways (2*16+1) 16<RowScale.ways n 16)%nat in high.
  rewrite power,AllExponents.half in high.
  apply (proj2 (Nat.pow_lt_mono_r_iff 2 32 b ltac:(lia)));exact high.
Qed.

Lemma at_price n b m (power:RowScale.ways n 16=(2^b)%nat)
    (tight:AllExponents.tight m) (paid:864<=z m) :
    readAll (z n)=code (z b).
Proof.
  unfold readAll. destruct (Z.leb_spec (z n) 16) as [early|high].
  - pose proof (AllExponents.saturated n 16 ltac:(lia)) as h. rewrite power in h.
    apply Nat.pow_inj_r in h;[subst;reflexivity|lia].
  - destruct (Z.eqb_spec (z n) 33) as [eq|other].
    + assert (n=33%nat) by lia. subst n.
      pose proof (AllExponents.half 16) as h. change (RowScale.ways 33 16=(2^32)%nat) in h.
      rewrite power in h. apply Nat.pow_inj_r in h;[subst;reflexivity|lia].
    + destruct (later n b power ltac:(lia) ltac:(lia)) as [oldN oldB].
      assert (big:864<=z b).
      { specialize (tight b (AllExponents.actual n b m power)).
        unfold AllExponents.original in tight.
        destruct (le_dec m b);[lia|]. rewrite Nat.mod_small in tight by lia;lia. }
      destruct (bracket n b ltac:(lia) power) as [lo hi].
      destruct (locate (z n) (z b) big ltac:(lia) lo hi) as [len pre].
      unfold read,code;rewrite len,pre;reflexivity.
Qed.

Theorem transfer n b m (power:RowScale.ways n 16=(2^b)%nat)
    (tight:AllExponents.tight m) (paid:864<=z m) (fits:(48|z m)) :
    decode (readAll (z n))=Some ((z b) mod (z m)).
Proof.
  rewrite (at_price _ _ _ power tight paid),(project _ (z m) ltac:(lia) fits).
  apply chart. rewrite <- Nat2Z.inj_mod.
  specialize (tight b (AllExponents.actual n b m power)).
  unfold AllExponents.original in tight. unfold old;lia.
Qed.

Theorem three n b (power:RowScale.ways n 16=(2^b)%nat) :
    decode (readAll (z n))=Some (z b mod 720720) /\
    decode (readAll (z n))=Some (z b mod 144403552893600) /\
    decode (readAll (z n))=Some (z b mod 69720375229712477164533808935312303556800).
Proof.
  destruct AllExponents.certified as [a [c d]].
  destruct AllExponents.exactPeriods as [e [f g]].
  unfold LabelProgram.base in e. unfold LabelProgram.middle in f. unfold LabelProgram.full in g.
  split;[|split].
  - rewrite <-e. apply transfer;[assumption|assumption|rewrite e;lia|rewrite e;exists 15015;reflexivity].
  - rewrite <-f. apply transfer;[assumption|assumption|rewrite f;lia|rewrite f;exists 3008407351950;reflexivity].
  - rewrite <-g. apply transfer;[assumption|assumption|rewrite g;lia|rewrite g;exists 1452507817285676607594454352819006324100;reflexivity].
Qed.

Definition enough (w:nat) :=
  exists f:Z->Z, (forall i,old i -> 0<=f i<2^z w) /\
     forall i j,old i -> old j -> lift i mod 3=lift j mod 3 -> f i=f j -> i=j.

Lemma stamp {A B:Type} (f:A->B) (u:list A) (inj:forall i j,In i u -> In j u -> f i=f j -> i=j) :
   NoDup u -> NoDup (map f u).
Proof.
  intros nd. induction nd as [|x xs avoid good ih];[constructor|].
  cbn [map]. constructor.
  - intro inc. apply in_map_iff in inc. destruct inc as [i [eq yes]].
    apply avoid. replace x with i by (apply inj;cbn [In];auto). exact yes.
  - apply ih. intros i j pi pj;apply inj;cbn [In];auto.
Qed.

Theorem cost w : enough w <-> (4<=w)%nat.
Proof.
  split.
  - intros [f [price inject]]. set (xs:=map Z.of_nat (seq 4 13)).
    assert (valid:forall i,In i xs -> old i /\ lift i mod 3=0).
    { intros i inc. apply in_map_iff in inc. destruct inc as [m [<- yes]].
      apply in_seq in yes. unfold old,lift.
      assert ((z m+44)/16=3) by (symmetry;apply Z.div_unique with (r:=z m+44-48);lia).
      rewrite H;split;[lia|reflexivity]. }
    assert (nd:NoDup (map f xs)).
    { apply stamp.
      - intros i j pi pj.
        destruct (valid i pi) as [p eq]. destruct (valid j pj) as [q es].
        apply inject;[exact p|exact q|congruence].
      - unfold xs. apply stamp;[intros;lia|apply seq_NoDup]. }
    set (ys:=map Z.of_nat (seq 0 (2^w))).
    assert (inc:incl (map f xs) ys).
    { intros item has. apply in_map_iff in has. destruct has as [i [<- hi]].
      pose proof (price _ (proj1 (valid _ hi))) as pay.
      apply in_map_iff. exists (Z.to_nat (f i));split;[lia|].
      apply in_seq. rewrite Nat.add_0_l. split;[lia|apply Nat2Z.inj_lt].
      rewrite Nat2Z.inj_pow;lia. }
    pose proof (NoDup_incl_length nd inc) as bound.
    unfold xs,ys in bound. rewrite !length_map,!length_seq in bound.
    destruct (le_dec 4 w);[assumption|].
    pose proof (Nat.pow_le_mono_r 2 w 3 ltac:(lia) ltac:(lia)) as small. change (2^w<=8)%nat in small;lia.
  - intro wide. exists (fun i=>taps (high (i mod 16))). split.
    + intros i _;unfold taps.
      set (x:=high (i mod 16)).
      pose proof (Z.mod_pos_bound (x/2^18) 2 ltac:(lia)).
      pose proof (Z.mod_pos_bound (x/2^14) 2 ltac:(lia)).
      pose proof (Z.mod_pos_bound (x/2^12) 2 ltac:(lia)).
      pose proof (Z.mod_pos_bound x 2 ltac:(lia)).
      pose proof (Z.pow_le_mono_r 2 4 (z w) ltac:(lia) ltac:(lia)). lia.
    + intros i j pi pj len eq.
      assert (key:code i=code j) by (unfold code;rewrite len,eq;reflexivity).
      pose proof (chart _ pi) as h. rewrite key,chart in h by assumption;congruence.
Qed.
