From Stdlib Require Import ZArith Lia List Bool Arith MSets.MSetPositive.
Require FlatRoster DeeperRows RowScale.
Import ListNotations.
Require Import ResidueRow TurnsScreen.
Local Open Scope Z_scope.

Definition trial q := (16 <? q) && forallb
  (fun k=>negb (q mod Z.of_nat k =? 0)) (seq 2 (Z.to_nat (Z.sqrt q))).

Lemma prime_ok q (h:trial q=true) : 16<q /\ D.prime (Z.to_nat q).
Proof.
  unfold trial in h;rewrite andb_true_iff,Z.ltb_lt,forallb_forall in h.
  destruct h as [lo H]. split;[easy|]. split;[lia|].
  assert (nq:Z.of_nat (Z.to_nat q)=q) by (rewrite Z2Nat.id by lia;easy).
  assert (no:forall d,(2<=d<=Z.to_nat (Z.sqrt q))%nat -> ~Nat.divide d (Z.to_nat q)).
  { intros d u [t eq].
    specialize (H d ltac:(apply in_seq;lia)).
    rewrite negb_true_iff,Z.eqb_neq in H.
    rewrite eq,Nat2Z.inj_mul in nq. apply H. rewrite <-nq;apply Z.mod_mul;lia. }
  intros d [t eq].
  destruct (Nat.eq_dec d 1) as [E|E];[auto|].
  destruct (Nat.eq_dec d (Z.to_nat q)) as [F|F];[auto|].
  pose proof (Z.sqrt_spec q ltac:(lia)) as span;cbv zeta in span.
  assert (d0:(2<=d)%nat) by nia. assert (t0:(2<=t)%nat) by (destruct t as [|[|t]];lia).
  destruct (le_dec d (Z.to_nat (Z.sqrt q))) as [a|a].
  - exfalso;apply (no d ltac:(lia));exists t;easy.
  - exfalso;apply (no t ltac:(nia));exists d;nia.
Qed.

Definition gate := (Z*Z)%type.
Definition candidates := list Z.
(* An invalid table removes nothing. A table can be regenerated solely
   from its prime and proposed period. *)
Definition trim m (g:gate) (xs:candidates) :=
  let '(q,d):=g in
  if trial q && (0 <? d) && (m mod d =? 0) then
    let '(last,pass):=dial q d in
    if last =? 1 then filter (fun x=>P.mem (key (x mod d)) pass) xs else xs
  else xs.

Definition covers m xs := 0<m /\ forall b,0<=b -> seen m b -> In (b mod m) xs.
Lemma one_cut m g xs (h:covers m xs) : covers m (trim m g xs).
Proof.
  destruct g as [q d]. unfold trim.
  destruct (trial q && (0 <? d) && (m mod d =? 0)) eqn:valid;[|exact h].
  destruct (dial q d) as [last pass] eqn:E.
  destruct (last =? 1) eqn:K;[|exact h].
  rewrite !andb_true_iff,Z.ltb_lt,Z.eqb_eq in valid.
  destruct valid as [[H size] div]. destruct (prime_ok q H) as [lo pr].
  apply Z.eqb_eq in K.
  assert (loop:wraps q d) by (apply loop_test;[lia|lia|rewrite E;easy]).
  destruct h as [pos use]. split;[easy|].
  intros b hi obs. apply filter_In;split;[auto|].
  rewrite Z.mod_mod_divide by (apply Z.mod_divide;[lia|easy]).
  destruct obs as [n ok]. pose proof (cycle_more q d m ltac:(lia) size ltac:(lia) div loop) as bigger.
  specialize (ok (Z.to_nat q) pr ltac:(lia)). rewrite Z2Nat.id in ok by lia.
  specialize (ok bigger).
  pose proof (admitted_point q d b lo size pr hi ltac:(exists n;easy) loop) as Y.
  rewrite E in Y;exact Y.
Qed.
Definition filters m gs xs := fold_left (fun v g=>trim m g v) gs xs.
Lemma filter_covers m gs xs : covers m xs -> covers m (filters m gs xs).
Proof.
  unfold filters;revert xs;induction gs as [|g gs IH];intros xs h;[easy|].
  apply IH,one_cut;easy.
Qed.

Definition copies m f xs :=
  flat_map (fun r=>map (fun i=>r + Z.of_nat i*m) (seq 0 (Z.to_nat f))) xs.
Lemma copy_covers m f xs (h:covers m xs) (live:0<f) : covers (m*f) (copies m f xs).
Proof.
  destruct h as [lo ok];split;[nia|]. intros b high seenLarge.
  assert (prior:seen m b).
  { destruct seenLarge as [n H]. exists n. intros p pr l u;apply H;[easy|easy|].
    eapply cycle_more;[lia|exact lo|nia|rewrite Z.mul_comm;apply Z.mod_mul;lia|easy]. }
  set (v:=b mod (m*f)).
  assert (ret:v mod m=b mod m) by (unfold v;apply Z.mod_mod_divide,Z.divide_factor_l).
  assert (cap:0<=v<m*f) by (unfold v;apply Z.mod_pos_bound;nia).
  assert (L:0<=v/m<f) by (split;[apply Z.div_pos|apply Z.div_lt_upper_bound];lia).
  apply in_flat_map. exists (v mod m);split;[rewrite ret;auto|].
  apply in_map_iff;exists (Z.to_nat (v/m));split.
  - rewrite Z2Nat.id by lia;pose proof (Z.div_mod v m ltac:(lia));nia.
  - apply in_seq;lia.
Qed.
Definition stage := (Z * list gate)%type.
Definition band := (Z*candidates)%type.
Definition push (s:band) (z:stage) : band :=
  let '(m,xs):=s in let '(f,gs):=z in
  if 0 <? f then (m*f,filters (m*f) gs (copies m f xs)) else s.
Definition run (s:band) (zs:list stage) := fold_left push zs s.
Lemma walk s zs (h:covers (fst s) (snd s)) :
    covers (fst (run s zs)) (snd (run s zs)).
Proof.
  unfold run. revert s h. induction zs as [|[f gs] zs IH];intros [m xs] h;[easy|].
  apply IH. change (covers m xs) in h.
  cbn [push]. destruct (0 <? f) eqn:E;[|easy].
  apply filter_covers,copy_covers;[easy|apply Z.ltb_lt;easy].
Qed.
Definition initial : band := (1,[0]).
Lemma start_ok : covers (fst initial) (snd initial).
Proof.
  change (covers 1 [0]). split;[lia|]. intros b h t. rewrite Z.mod_1_r;left;easy.
Qed.
