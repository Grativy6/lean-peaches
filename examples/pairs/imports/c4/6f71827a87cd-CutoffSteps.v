From Stdlib Require Import List ZArith Arith Bool Lia.
Require Import ResidueRow TurnsScreen LiftLabels LabelProgram AllExponents.
Import ListNotations.
Local Open Scope nat_scope.
Definition fits Q n b := forall p,D.prime p -> 16<p -> p<=Q ->
   R.ways n 16 mod p=2^b mod p.
Definition forces Q m := forall n b,fits Q n b -> original (b mod m).
Definition reaches Q m a := exists n b,fits Q n b /\ b mod m=a.
Lemma down Q T n b (h:fits Q n b) (e:T<=Q) : fits T n b.
Proof. intros p pr l r;apply h;easy || lia. Qed.

Local Open Scope Z_scope.
Definition keepsLabel Q (s:band) := 0<fst s /\
  forall n b, fits Q n b -> In (Z.of_nat b mod fst s) (snd s).
Definition cheap Q (z:stage) := forallb (fun g => fst g <=? Z.of_nat Q) (snd z).

Lemma finite_cut Q m g xs (paid:fst g<=Z.of_nat Q) (h:keepsLabel Q (m,xs)) :
   keepsLabel Q (m,trim m g xs).
Proof.
  destruct g as [q d];cbn [fst] in paid;unfold trim.
  destruct (trial q && (0 <? d) && (m mod d =? 0)) eqn:valid;[|exact h].
  destruct (dial q d) as [last pass] eqn:E.
  destruct (last =? 1) eqn:K;[|exact h].
  rewrite !andb_true_iff,Z.ltb_lt,Z.eqb_eq in valid.
  destruct valid as [[H size] div]. destruct (prime_ok q H) as [lo pr].
  apply Z.eqb_eq in K.
  assert (loop:wraps q d) by (apply loop_test;[lia|lia|rewrite E;easy]).
  destruct h as [pos use];split;[exact pos|].
  intros n b ok. cbn [fst snd]. apply filter_In;split;[exact (use _ _ ok)|].
  rewrite Z.mod_mod_divide by (apply Z.mod_divide;[lia|easy]).
  specialize (ok (Z.to_nat q) pr ltac:(lia) ltac:(lia)).
  apply (f_equal Z.of_nat) in ok. rewrite !Nat2Z.inj_mod,Nat2Z.inj_pow,Z2Nat.id in ok by lia.
  pose proof (admitted_point q d (Z.of_nat b) lo size pr ltac:(lia) ltac:(exists n;exact ok) loop) as Y.
  rewrite E in Y;exact Y.
Qed.
Lemma cuts Q m gs xs (paid:forallb (fun g:gate=>fst g<=?Z.of_nat Q) gs=true)
    (h:keepsLabel Q (m,xs)) : keepsLabel Q (m,filters m gs xs).
Proof.
  unfold filters;revert xs h;induction gs;intros xs h;[easy|].
  cbn [forallb] in paid;apply andb_true_iff in paid;destruct paid as [p a0].
  apply IHgs;[easy|apply finite_cut;[apply Z.leb_le|];easy].
Qed.

Lemma copies_ok Q m f xs (h:keepsLabel Q (m,xs)) (live:0<f) :
    keepsLabel Q (m*f,copies m f xs).
Proof.
  unfold keepsLabel in *;cbn [fst snd] in *.
  destruct h as [lo ok];split;[nia|]. intros n b obs.
  set (v:=Z.of_nat b mod (m*f)).
  assert (ret:v mod m=Z.of_nat b mod m) by (unfold v;apply Z.mod_mod_divide,Z.divide_factor_l).
  assert (cap:0<=v<m*f) by (unfold v;apply Z.mod_pos_bound;nia).
  assert (L:0<=v/m<f) by (split;[apply Z.div_pos|apply Z.div_lt_upper_bound];lia).
  apply in_flat_map. exists (v mod m);split;[rewrite ret;exact (ok _ _ obs)|].
  apply in_map_iff;exists (Z.to_nat (v/m));split.
  - rewrite Z2Nat.id by lia;pose proof (Z.div_mod v m ltac:(lia));nia.
  - apply in_seq;lia.
Qed.
Lemma priced Q s zs (paid:forallb (cheap Q) zs=true) (h:keepsLabel Q s) :
    keepsLabel Q (run s zs).
Proof.
  unfold run;revert s h. induction zs as [|[f gs] zs IH];intros [m xs] h;[easy|].
  cbn [forallb] in paid;apply andb_true_iff in paid. destruct paid as [C K].
  apply IH;[exact K|]. cbn [push];destruct (0 <? f) eqn:E;[|easy].
  apply cuts;[exact C|]. apply copies_ok;[easy|apply Z.ltb_lt;easy].
Qed.
Lemma startAny Q : keepsLabel Q initial.
Proof.
  split;[cbn;lia|intros;cbn [initial fst snd];rewrite Z.mod_1_r;left;reflexivity].
Qed.
