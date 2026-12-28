(* One color change identifies each mixed node. The sender knows the
   node test, rather than just a number of zeros at one row. *)
From Stdlib Require Import Arith PeanoNat List Bool Lia.
Require Import StripLedger TestStrip.
Import ListNotations.
Open Scope nat_scope.

Fixpoint paint k t n : bool :=
  match t with
  | O=>false
  | S j=> if n<?2^j then paint k j n
          else xorb (paint k j (n mod 2^j)) (varies k j (n mod 2^j))
  end.
Definition color k n := paint k n n.
Lemma room n : n<2^n.
Proof. induction n;[cbn;lia|]. rewrite Nat.pow_succ_r by lia. lia. Qed.
Lemma reserve k n i j : n<2^i -> i<=j -> paint k j n=paint k i n.
Proof.
  intros L T. induction T as [|j H A];[easy|]. cbn [paint].
  pose proof (Nat.pow_le_mono_r 2 i j ltac:(lia) H).
  now rewrite (proj2 (Nat.ltb_lt n (2^j)) ltac:(lia)).
Qed.
Lemma view k j n : n<2^j -> color k n=paint k j n.
Proof.
  unfold color. intro L. destruct (le_dec j n).
  - now apply reserve.
  - symmetry. apply reserve;[apply room|lia].
Qed.
Lemma pair k d r : r<2^d ->
  color k (r+2^d)=xorb (color k r) (varies k d r).
Proof.
  intro R. rewrite (view k (S d) (r+2^d) ltac:(rewrite Nat.pow_succ_r by lia;lia)).
  cbn [paint]. rewrite (proj2 (Nat.ltb_ge (r+2^d) (2^d)) ltac:(lia)).
  assert (E:(r+2^d) mod 2^d=r).
  { replace (r+2^d) with (r+2^d*1) by lia;now apply lift_mod. }
  now rewrite E, (view k d r R).
Qed.
Definition key k : sheet :=
  fun n => (if color k n then 1 else 0,powerFlag k n).
Lemma reading k d r : r<2^d -> check 1 (key k) d r=check k (sample k) d r.
Proof.
  intro R. change (negb (Nat.eqb (fst (key k (r+2^d*1))) (fst (key k r))) || false=varies k d r)%bool.
  unfold key. rewrite Nat.mul_1_r,pair by easy.
  destruct (color k r),(varies k d r);easy.
Qed.
Lemma path k d : walk 1 (key k) d=active k d.
Proof.
  unfold active. induction d;[easy|]. cbn [walk]. rewrite IHd.
  apply filter_ext_in. intros r I. apply reading.
  exact (proj1 (proj1 (split_iff d _ (proj2 (narrow_walk _ _ _)) r) I)).
Qed.
Lemma branches k d n : seen 1 (key k) d n <-> seen k (sample k) d n.
Proof.
  unfold seen. split;intros [j [r [J [I N]]]];exists j,r;
    [rewrite path in I|rewrite path];unfold active in *;auto.
Qed.
Theorem relay k d n : 0<k ->
  (k<n /\ read 1 (key k) d n <-> n<2^S d /\ RowScale.hit n k).
Proof.
  intro K. rewrite <-(original _ _ K). unfold read. rewrite branches.
  change (k<n /\ 1<n /\ seen k (sample k) d n /\ powerFlag k n=true <->
    k<n /\ seen k (sample k) d n /\ powerFlag k n=true).
  intuition lia.
Qed.

Definition slim k d := request 1 (key k) d.
Lemma balance k d : (k+1)*length (slim k d)=2*length (ledger k d).
Proof.
  unfold slim,ledger. induction d;[cbn [request];rewrite !length_seq;ring|].
  rewrite !expense,path. unfold active. nia.
Qed.
Lemma small k d : 0<k -> length (slim k d)<=2*(k*d+1).
Proof.
  intro K. apply (proj2 (Nat.mul_le_mono_pos_l _ _ (k+1) ltac:(lia))).
  rewrite balance. pose proof (bill k d K). nia.
Qed.
Lemma single k d n : In n (slim k d) -> n<2^(S d).
Proof.
  intro H. pose proof (proj2 (once 1 (key k) d) n H). rewrite Nat.pow_succ_r by lia. lia.
Qed.

(* If the two color readings are taken only from the trailing depths
   as opposed to the branch, this first pair misses a later change. *)
Lemma trap : zeros 3 7 = zeros 3 15 /\ zeros 3 7<>zeros 3 23 /\
    color 3 7<>color 3 15.
Proof.
  assert (X:zeros 3 7=6 /\ zeros 3 15=6 /\ zeros 3 23=11) by
    (vm_compute;repeat split;reflexivity).
  assert (A:varies 3 3 7=true).
  { apply (proj2 (open_iff 3 3 7 ltac:(cbn;lia))). exists 7,23.
    split;[reflexivity|]. split;[reflexivity|lia]. }
  split;[lia|split;[lia|]].
  pose proof (pair 3 3 7 ltac:(cbn;lia)) as E.
  change (color 3 15=xorb (color 3 7) (varies 3 3 7)) in E.
  rewrite E,A. destruct (color 3 7);discriminate.
Qed.
