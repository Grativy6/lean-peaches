(* Restrict the #118 ledger to the 26 entries with first address below
   6107. Six are enough to block every length 45. The other twenty
   control candidates for an earlier 44-run. *)
From Stdlib Require Import ZArith Arith Lia List Bool.
Require Import FourSites StripeCell PolynomialRows WordLifts.
Import ListNotations.
Open Scope bool_scope.
Open Scope Z_scope.

Definition fixed := [
  checkAt (cell 14 7) 10 6 8 10 10 12;
  checkAt (cell 27 7) 10 6 8 10 10 11;
  checkAt (cell 46 7) 10 6 8 10 10 11;
  checkAt (cell 91 7) 10 6 8 10 10 11;
  checkAt (cell 110 7) 10 6 8 10 10 11;
  checkAt (cell 123 7) 10 6 8 10 10 12
].
Definition options := [
  checkAt (cell 78 13) 138 9 16 19 20 21;
  checkAt (cell 187 9) 138 7 10 13 14 15;
  checkAt (cell 206 9) 138 7 10 13 14 15;
  checkAt (cell 315 9) 138 7 10 13 15 14;
  checkAt (cell 334 9) 138 7 10 13 15 14;
  checkAt (cell 443 11) 394 8 13 16 17 17;
  checkAt (cell 462 11) 394 8 13 16 18 17;
  checkAt (cell 571 11) 138 8 13 16 17 17;
  checkAt (cell 974 11) 394 8 13 16 17 18;
  checkAt (cell 1102 11) 138 8 13 16 18 17;
  checkAt (cell 1467 11) 394 8 13 16 17 17;
  checkAt (cell 1486 13) 394 9 16 19 20 20;
  checkAt (cell 1595 11) 138 8 13 16 17 17;
  checkAt (cell 1614 11) 138 8 13 16 17 18;
  checkAt (cell 1998 13) 906 9 16 19 21 20;
  checkAt (cell 2126 17) 2186 11 22 25 26 26;
  checkAt (cell 2638 13) 650 9 16 19 20 20;
  checkAt (cell 4046 15) 1930 10 19 22 23 23;
  checkAt (cell 4174 15) 1162 10 19 22 23 23;
  checkAt (cell 5582 13) 394 9 16 19 20 20
].
Lemma verified : forallb check (fixed++options)=true.
Proof. vm_compute;reflexivity. Qed.
Definition active b f := (b mod bits (width (label f))=?word (label f)).
Lemma passes k f : In f (fixed++options) -> active (Z.of_nat k) f=true -> shortage k.
Proof.
  intros I V. pose proof verified as B.
  rewrite forallb_forall in B;apply (reading _ f);[apply Z.eqb_eq,V|apply B,I].
Qed.

Definition gate (r:Z) := if r<=?14 then 14 else if r<=?27 then 27
   else if r<=?46 then 46 else if r<=?91 then 91
   else if r<=?110 then 110 else if r<=?123 then 123 else 142.
Lemma guide r : 0<=r<128 ->
    r<=gate r<r+45 /\ (gate r<r+44 \/ r=47) /\
    exists f, In f fixed /\ width (label f)=7%nat /\ active (gate r) f=true.
Proof.
  intro R. unfold gate.
  assert (M:forall z,(z=14 \/ z=27 \/ z=46 \/ z=91 \/ z=110 \/ z=123 \/ z=142) ->
    exists f, In f fixed /\ width (label f)=7%nat /\ active z f=true).
  { intros z H.
    assert (G:existsb (fun f=>(width (label f)=?7)%nat && active z f) fixed=true).
    { destruct H as [->|[->|[->|[->|[->|[->| ->]]]]]];vm_compute;reflexivity. }
    apply existsb_exists in G as [f [I E]];exists f.
    now rewrite Bool.andb_true_iff,Nat.eqb_eq in E;split. }
  repeat match goal with
  | |- context [if r<=? ?n then _ else _]=>destruct (Z.leb_spec r n)
  end.
  all: split;[lia|split;[lia|apply M;lia]].
Qed.

Lemma first_screen s :
    exists i,(i<45)%nat /\ ((i<44)%nat \/ Z.of_nat s mod 128=47) /\ shortage (s+i).
Proof.
  set (r:=Z.of_nat s mod 128).
  assert (R:0<=r<128) by (apply Z.mod_pos_bound;lia).
  destruct (guide r R) as [A [B [f [F [W U]]]]].
  exists (Z.to_nat (gate r-r));split;[lia|]. split;[unfold r in *;lia|].
  apply (passes _ f);[apply in_or_app;now left|].
  rewrite Nat2Z.inj_add,Z2Nat.id by lia. unfold active in *;rewrite W in *.
  replace (bits 7) with 128 in * by reflexivity.
  replace (Z.of_nat s+(gate r-r)) with (gate r+(Z.of_nat s/128)*128)
   by (pose proof (Z.div_mod (Z.of_nat s) 128 ltac:(lia));unfold r;lia).
  now rewrite Z.mod_add by lia.
Qed.
Theorem any_start s : exists i,(i<45)%nat /\ shortage (s+i).
Proof. destruct (first_screen s) as [i [X [_ G]]];exists i;auto. Qed.

Definition start i := 47+128*Z.of_nat i.
Definition both_at i f := active (start i+12) f || active (start i+31) f.
Definition useful i := filter (both_at i) options.
Definition names i := map (fun f=>Z.to_nat (word (label f))) (useful i).
Lemma offers i : (i<47)%nat -> exists f,In f (useful i).
Proof.
  intro I.
  assert (A:forallb (fun j=>existsb (both_at j) options) (seq 0 47)=true).
  { vm_compute;reflexivity. }
  rewrite forallb_forall in A.
  specialize (A i ltac:(rewrite in_seq;lia)).
  apply existsb_exists in A as [f [G V]].
  exists f;apply filter_In;auto.
Qed.

Theorem no_earlier s : Z.of_nat s<6063 -> exists i,(i<44)%nat /\ shortage (s+i).
Proof.
  intro B. destruct (first_screen s) as [i [X [Y G]]].
  destruct Y as [T|U];[now exists i|].
  set (a:=Z.of_nat s/128).
  assert (K:Z.of_nat s=47+128*a) by
     (unfold a;pose proof (Z.div_mod (Z.of_nat s) 128 ltac:(lia));lia).
  set (j:=Z.to_nat a).
  assert (J:(j<47)%nat) by (unfold j;lia).
  assert (L:start j=Z.of_nat s) by (unfold j,start;rewrite Z2Nat.id by lia;lia).
  destruct (offers j J) as [f M]. unfold useful in M;apply filter_In in M as [O A].
  unfold both_at in A;rewrite L in A.
  assert (I:In f (fixed++options)) by (apply in_or_app;now right).
  apply Bool.orb_true_iff in A as [P|P].
  - exists 12%nat. split;[lia|apply (passes _ f I);rewrite Nat2Z.inj_add;exact P].
  - exists 31%nat. split;[lia|apply (passes _ f I);rewrite Nat2Z.inj_add;exact P].
Qed.
