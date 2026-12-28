(* Keep r starts at each slot, pair the confronting ends. All classes
   have width at most r, so the very same residue works everywhere. *)
From Stdlib Require Import List Bool Arith Lia PeanoNat.
Require Import PrefixRead TightSlots ChangedNames.

Definition slot p q r i t :=
 if (if i mod 2=?0 then r<=?t else t<?q-r) then p+i/2 else i.
Definition front p q r x := slot p q r (x/q) (x mod q).

Lemma on_grid p q r i t : t<q -> front p q r (i*q+t)=slot p q r i t.
Proof.
  intro T. unfold front. rewrite Nat.add_comm.
  rewrite Nat.div_add,Nat.Div0.mod_add,Nat.div_small,Nat.mod_small by lia. easy.
Qed.
Lemma cuts x p q : x<p*q -> 0<q ->
   x/q<p /\ x mod q<q /\ x=x/q*q+x mod q.
Proof.
  intros X Q. split;[apply Nat.Div0.div_lt_upper_bound;nia|].
  split;[apply Nat.mod_upper_bound;lia|]. rewrite Nat.mul_comm. apply Nat.div_mod;lia.
Qed.

Lemma assignment p q r i t : i<p -> slot p q r i t<p+(p+1)/2.
Proof.
  intro I. unfold slot. destruct (if i mod 2=?0 then r<=?t else t<?q-r);[|lia].
  pose proof (Nat.div_mod i 2 ltac:(lia)).
  pose proof (Nat.div_mod (p+1) 2 ltac:(lia)).
  pose proof (Nat.mod_upper_bound (p+1) 2 ltac:(lia));lia.
Qed.

Lemma same_room p q r i j t u :
  r<q -> 2*(q-r)<=r -> i<p -> j<p -> t<q -> u<q ->
  i*q+t<j*q+u -> slot p q r i t=slot p q r j u ->
  j*q+u<i*q+t+r.
Proof.
  intros R D I J T U L E.
  assert (M:i<=j) by (destruct (le_dec i j);nia).
  assert (step : i=j \/ i+1=j) .
  { unfold slot in E.
    destruct (if i mod 2=?0 then r<=?t else t<?q-r),
      (if j mod 2=?0 then r<=?u else u<?q-r);
    pose proof (Nat.div_mod i 2 ltac:(lia));pose proof (Nat.div_mod j 2 ltac:(lia));
    pose proof (Nat.mod_upper_bound i 2 ltac:(lia));pose proof (Nat.mod_upper_bound j 2 ltac:(lia));lia. }
  unfold slot in E. destruct step as [-> | <-].
  - destruct (Nat.eqb_spec (j mod 2) 0).
    + destruct (Nat.leb_spec r t),(Nat.leb_spec r u);lia.
    + destruct (Nat.ltb_spec t (q-r)),(Nat.ltb_spec u (q-r));lia.
  - rewrite Nat.mul_add_distr_r,Nat.mul_1_l in *.
    assert (G : i/2=(i+1)/2 /\ r<=t /\ u<q-r).
    { pose proof (Nat.div_mod i 2 ltac:(lia)).
      pose proof (Nat.div_mod (i+1) 2 ltac:(lia)).
      pose proof (Nat.mod_upper_bound i 2 ltac:(lia)).
      pose proof (Nat.mod_upper_bound (i+1) 2 ltac:(lia)).
      destruct (Nat.eqb_spec (i mod 2) 0),(Nat.eqb_spec ((i+1) mod 2) 0);
       repeat match type of E with
       | context [if ?x <=? ?y then _ else _] => destruct (Nat.leb_spec x y)
       | context [if ?x <? ?y then _ else _] => destruct (Nat.ltb_spec x y)
       end;lia. }
    lia.
Qed.

Lemma add_tail n q r f :
  0<r -> r<=q -> narrow n r f ->
  early n q f /\ complete n f (tail r).
Proof.
  intros U Q H. split.
  - apply early_iff. intros i j I J L E. specialize (H _ _ I J L E);lia.
  - apply complete_iff. intros i j I J E M. unfold tail in M.
    pose proof (Nat.div_mod i r ltac:(lia)). pose proof (Nat.div_mod j r ltac:(lia)).
    destruct (Nat.lt_trichotomy i j) as [O|[O|O]];[|easy|].
    + specialize (H _ _ I J O E). assert (i/r<j/r) by nia. nia.
    + specialize (H _ _ J I O (eq_sym E)). assert (j/r<i/r) by nia. nia.
Qed.

Theorem ready p q r : r<q -> 2*(q-r)<=r ->
  works (p*q) q (p+(p+1)/2) r (front p q r) (tail r).
Proof.
  intros R D. split.
  - intros x X. apply assignment. apply Nat.Div0.div_lt_upper_bound;nia.
  - split;[intros x _;apply Nat.mod_upper_bound;lia|].
    apply add_tail;try lia. intros x y X Y L E.
    destruct (cuts _ _ _ X ltac:(lia)) as [I [T A]],(cuts _ _ _ Y ltac:(lia)) as [J [U B]].
    unfold front in E. pose proof (same_room p q r _ _ _ _ R D I J T U ltac:(lia) E);lia.
Qed.

Lemma charge p q r i : r<q -> 2*(q-r)<=r -> i<p ->
 fee q (front p q r) i=q-r.
Proof.
  intros R D I. pose proof (local_cap _ _ _ _ _ _ _ (ready p q r R D) I) as L.
  set (start:=if i mod 2=?0 then 0 else q-r).
  assert (K : incl (seq start r) (keep q (front p q r) i)).
  { intros t T. apply in_seq in T. apply member.
    assert (O : t<q) by (unfold start in T;destruct (i mod 2=?0);lia).
    split;[easy|]. rewrite on_grid by easy. unfold start in T;unfold slot.
    destruct (i mod 2=?0);[destruct (Nat.leb_spec r t)|destruct (Nat.ltb_spec t (q-r))];easy || lia. }
  pose proof (NoDup_incl_length (seq_NoDup r start) K) as M.
  rewrite length_seq in M. unfold fee. lia.
Qed.
Lemma flat n h d : (forall i,i<n -> h i=d) -> sum n h=n*d.
Proof.
  induction n;intro H;[easy|]. cbn. rewrite IHn,H by (intros;auto;try lia;apply H;lia);lia.
Qed.
Theorem attained p q r : r<q -> 2*(q-r)<=r ->
   cost p q (front p q r)=p*(q-r).
Proof. intros;apply flat;intros;apply charge;easy. Qed.

Definition limited p q s r := exists f g,
  works (p*q) q s r f g /\ cost p q f<=p*(q-r).
Theorem trade p q s r : r<q -> 2*(q-r)<=r ->
  (limited p q s r <-> p+(p+1)/2<=s).
Proof.
  intros R D. split.
  - intros [f [g [W K]]];exact (spares _ _ _ _ _ _ W R K).
  - intro S. exists (front p q r),(tail r).
    destruct (ready p q r R D) as [B W]. split;[split;[|easy]|rewrite attained by easy;lia].
    intros i I. specialize (B i I);lia.
Qed.
