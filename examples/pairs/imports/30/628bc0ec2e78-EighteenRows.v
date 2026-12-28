From Stdlib Require Import List ZArith Arith Bool Lia.
Require Import ResidueRow TurnsScreen LiftLabels LabelProgram AllExponents.
Import ListNotations.
Require Import CutoffSteps LastTurns JoinPrefix.
Local Open Scope nat_scope.

Local Open Scope Z_scope.
Lemma test_prime p (pr:D.prime p) (large:(16<p)%nat) : trial (Z.of_nat p)=true.
Proof.
  unfold trial;rewrite andb_true_iff,Z.ltb_lt,forallb_forall;split;[lia|].
  intros d m. apply in_seq in m.
  rewrite negb_true_iff,Z.eqb_neq.
  intro e. apply Z.mod_divide in e;[|lia]. apply cast_div in e.
  destruct (proj2 pr _ e) as [E|E];[lia|].
  pose proof (Z.sqrt_spec (Z.of_nat p) ltac:(lia)) as H;cbv beta zeta in H;nia.
Qed.
Definition relevant q := existsb (fun w:Z*Z*Z=>fst (fst w)=?q) special.
Lemma includes : forallb (fun j=> let q:=71*Z.of_nat j+1 in
    negb (trial q) || relevant q) (seq 0 162) =true.
Proof. vm_compute;reflexivity. Qed.

Lemma present p (pr:D.prime p) (lo:(16<p)%nat) (cap:(p<=prior)%nat)
    (div:Nat.divide 71 (p-1)) : exists x d,In (Z.of_nat p,x,d) special.
Proof.
  destruct div as [j E].
  assert (H:Z.of_nat p=71*Z.of_nat j+1) by lia.
  pose proof low_price.
  pose proof (proj1 (forallb_forall _ _) includes j ltac:(apply in_seq;lia)) as h.
  cbv beta zeta in h. rewrite <-H,(test_prime p pr lo) in h. cbn [negb orb] in h.
  unfold relevant in h. apply existsb_exists in h.
  destruct h as [[[q x] d] [mem eq]]. cbn [fst] in eq. apply Z.eqb_eq in eq;subst q.
  exists x,d;easy.
Qed.

Fixpoint move (k:nat) q xs := match k with
 | O=>xs | S j=>move j q (advance q xs) end.
Definition smallValue q x := hd 0 (move x q (state q 0 16)).
Lemma cursor q k n (pos:0<q) :
   move k q (state q n 16)=state q (n+k) 16.
Proof.
  revert n;induction k;intro n;[rewrite Nat.add_0_r;easy|].
  cbn [move];rewrite advances by lia. rewrite IHk. f_equal;lia.
Qed.
Lemma get q k (pos:0<q) : smallValue q k=val q k 16.
Proof. unfold smallValue;rewrite cursor by lia;rewrite Nat.add_0_l;apply lead. Qed.
Definition legal_entry (t:Z*Z*Z) :=
  let '(q,x,d):=t in
  (0 <? d) && (m71 mod d =? 0) && (2^d mod q =? 1) &&
   (smallValue q (Z.to_nat x) =? 2^(extra mod d) mod q).
Lemma entries : forallb legal_entry special=true.
Proof. vm_compute;reflexivity. Qed.
Lemma hit_special b p (pr:D.prime p) (lo:(16<p)%nat) (cap:(p<=prior)%nat)
    (div:Nat.divide 71 (p-1)) (chosen:Z.of_nat b mod m71=extra) :
    exists x,(R.ways x 16 mod p=2^b mod p)%nat.
Proof.
  destruct (present _ pr lo cap div) as [x [d m]].
  pose proof (proj1 (forallb_forall _ _) entries _ m) as h.
  cbn [legal_entry] in h;rewrite !andb_true_iff,Z.ltb_lt,!Z.eqb_eq in h.
  destruct h as [[[pos dv] cycle] v].
  exists (Z.to_nat x);apply Nat2Z.inj;rewrite !Nat2Z.inj_mod,Nat2Z.inj_pow.
  change (Z.of_nat 2) with 2. rewrite (shifted (Z.of_nat p) d (Z.of_nat b) ltac:(lia) pos ltac:(lia) cycle).
  rewrite get in v by lia.
  assert (D0:(d|m71)) by (apply Z.mod_divide;[lia|exact dv]).
  rewrite <-(Z.mod_mod_divide (Z.of_nat b) m71 d D0),chosen.
  exact v.
Qed.
