(* Two distinct coefficient pairs have identical small remainder rows.
   Their difference is the required auxiliary pair. *)
From Stdlib Require Import Arith ZArith List Lia Classical_Prop.
Require Import PolynomialRows SplitRows RowPolys TapeShift SlotHeight ShortTape
  ChargedSlot FiniteDraw.
Import ListNotations.
Open Scope Z_scope.

Definition sub (p a:tape) := add p (scale (-1) a).
Lemma sub_value p a z : read (sub p a) z=read p z-read a z.
Proof. unfold read,sub;rewrite add_at,scale_at;ring. Qed.
Lemma changed p a : length p=length a ->
    (exists x,read (sub p a) x<>0) \/ p=a.
Proof.
  intro H. destruct (list_eq_dec Z.eq_dec p a) as [Y|N];[now right|].
  left. apply Classical_Prop.NNPP;intro K. apply N,value_unique;[assumption|].
  intros x X. destruct (Z.eq_dec (val x p) (val x a));[assumption|].
  exfalso. apply K;exists x;rewrite sub_value. unfold read;lia.
Qed.
Lemma key_sub p q a b z r :
   pairKey (sub p a) (sub q b) z r z=pairKey p q z r z-pairKey a b z r z.
Proof. unfold pairKey,sub. rewrite !key_add,!key_scale;ring. Qed.
Lemma controls p d L : In p (words (alphabet L) (S d)) ->
    length p=S d /\ limited (bits L) p.
Proof.
  rewrite in_words. intros [D E]. split;[exact D|].
  intros x X;pose proof (proj1 (letters L x) (E x X));lia.
Qed.
Lemma delta L p q : incl p (alphabet L) -> incl q (alphabet L) -> length p=length q ->
   limited (bits L) (sub p q).
Proof.
  revert q;induction p as [|a p I];intros [|b q] P Q H;try discriminate.
  - intros x X;contradiction.
  - assert (A:(0<=a<bits L)) by (apply letters,P;now left).
    assert (B:(0<=b<bits L)) by (apply letters,Q;now left).
    intros x X. change (In x (a+ -1*b::sub p q)) in X.
    destruct X as [<-|Y];[lia|]. apply (I q);[| |cbn [length] in H;lia|exact Y].
    + intros c C;apply P;now right.
    + intros c C;apply Q;now right.
Qed.
Definition bounded d L p := (length p<=S d)%nat /\ limited (bits L) p.
Lemma subtract d L p q :
   In p (words (alphabet L) (S d)) -> In q (words (alphabet L) (S d)) ->
   bounded d L (sub p q).
Proof.
  rewrite !in_words. intros [D A] [E B]. split.
  - unfold sub,scale. rewrite len_add,length_map;lia.
  - now apply delta;auto;lia.
Qed.

Definition table k h m (pq:tape*tape) :=
  map (row k h (fst pq) (snd pq)) (seq 0 m).
Lemma fits k h d w L m p q :
  rule k h -> 1+mass h<=bits w ->
  In p (words (alphabet L) (S d)) -> In q (words (alphabet L) (S d)) ->
  In (table k h m (p,q)) (words (words (signed (bytes w d L)) k) m).
Proof.
  intros R H U V. destruct (controls _ _ _ U) as [A B].
  destruct (controls _ _ _ V) as [C D].
  rewrite in_words. unfold table. split;[now rewrite length_map,length_seq|].
  intros r T. apply in_map_iff in T;destruct T as [i [<- I]].
  cbn [fst snd]. apply (proj2 (in_words _ k (row k h p q i))). split;[now apply length_compact|].
  intros z Z0;apply signed_cover.
  exact (row_cost k h p q d L w i ltac:(lia) ltac:(lia) B D H z Z0).
Qed.

Lemma build k h d w L m :
   rule k h -> 1+mass h<=bits w ->
   ((bytes w d L+2)*k*m<2*(L*S d))%nat ->
   exists p q, bounded d L p /\ bounded d L q /\
      nontrivial p q /\ diagonal k m p q.
Proof.
  intros R W K.
  destruct (twin_capacity d L k m _ _ (fun p q=>fits _ _ d _ L m p q R W) K)
    as [p [q [a [b [P [Q [A [B [N E]]]]]]]]].
  exists (sub p a),(sub q b).
  split;[now apply subtract|]. split;[now apply subtract|]. split.
  - pose proof (proj1 (controls _ _ _ P)). pose proof (proj1 (controls _ _ _ Q)).
    pose proof (proj1 (controls _ _ _ A)). pose proof (proj1 (controls _ _ _ B)).
    destruct (changed p a ltac:(lia)) as [U|U];[now left|].
    destruct (changed q b ltac:(lia)) as [V|V];[now right|].
    exfalso;apply N;now subst.
  - unfold table in E. rewrite map_ext_in_iff in E. intros z i I.
    rewrite key_sub. apply (row_agreement _ _ _ _ _ _ i _ R).
    apply E. now apply in_seq;lia.
Qed.

Open Scope nat_scope.
Definition span k := 16*k+1.
Definition extra w k := (w+1)*(span k+2)+2.
Definition rate w k := span k*extra w k.

Lemma enough w k t : 0<t ->
  (bytes w (span k*t) (rate w k*t)+2)*k*(32*t)<
      2*(rate w k*t*S (span k*t)).
Proof.
  intro T.
  assert (A:bytes w (span k*t) (rate w k*t)+2<=(rate w k+extra w k)*t).
  { unfold bytes,extra. nia. }
  eapply Nat.le_lt_trans.
  - apply Nat.mul_le_mono_r,Nat.mul_le_mono_r;exact A.
  - assert (E:2*(rate w k*t*S (span k*t))=
          (rate w k+extra w k)*t*k*(32*t)+2*extra w k*t*t+2*rate w k*t)
      by (unfold rate,span;ring).
    rewrite E.
    assert (P:0<extra w k) by (unfold extra;lia).
    assert (U:0<2*extra w k*t*t) by (repeat apply Nat.mul_pos_pos;lia). lia.
Qed.

Theorem auxiliary k :
  exists H,forall t,0<t -> exists p q,
    bounded (span k*t) (H*t) p /\ bounded (span k*t) (H*t) q /\
    nontrivial p q /\ diagonal k (32*t) p q.
Proof.
  destruct (has_rule k) as [h R].
  set (w:=Z.to_nat (1+mass h)).
  assert (W:(1+mass h<=bits w)%Z).
  { pose proof (positive_mass h).
    unfold w,bits. rewrite Z2Nat.id by lia.
    pose proof (Z.pow_gt_lin_r 2 (1+mass h) ltac:(lia) ltac:(lia)). lia. }
  exists (rate w k);intros t T. exact (build _ _ _ _ _ _ R W (enough _ _ _ T)).
Qed.
