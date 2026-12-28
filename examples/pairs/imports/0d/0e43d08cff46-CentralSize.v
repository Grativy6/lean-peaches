From Stdlib Require Import List Arith PeanoNat Lia.
Require FlatRoster DeeperRows VoteOverlap.
Import ListNotations.
Require Import FirstCatch PrimeWalk.
From Stdlib Require Import Bool.

Definition middle n := B.bin (n+n) n.
Definition oddRow n := B.bin (S (n+n)) n.
Lemma middle_step n : middle (S n)=2*oddRow n.
Proof.
  pose proof (B.count (S (n+n)) n) as u.
  replace (S (S (n+n))) with (S n+S n) in u by lia.
  unfold middle,oddRow. nia.
Qed.
Lemma odd_step n : S n * oddRow n=S (n+n)*middle n.
Proof.
  pose proof (B.count (n+n) n) as u.
  pose proof (across (S (n+n)) n) as h.
  unfold oddRow,middle;nia.
Qed.
Lemma oddBound n : oddRow n<=4^n.
Proof.
  induction n as [|n IH];[easy|].
  pose proof (odd_step (S n)) as H.
  rewrite middle_step in H. rewrite Nat.pow_succ_r';nia.
Qed.
Lemma midBound n : middle n<=4^n.
Proof.
  destruct n as [|n];[easy|].
  rewrite middle_step,Nat.pow_succ_r'. pose proof (oddBound n);lia.
Qed.
Lemma middle_floor n : 4^n<=S (n+n)*middle n.
Proof.
  induction n as [|n IH];[easy|].
  rewrite middle_step,Nat.pow_succ_r'. pose proof (odd_step n);nia.
Qed.

Lemma primeRange a b : a<=b -> exists x,primes b=x++primes a /\
    (forall p, In p x -> a<p /\ p<=b /\ D.prime p).
Proof.
  intro u;induction u as [|b u IH];[exists [];split;[easy|intros p m;easy]|].
  destruct IH as [x [e k]]. cbn [primes].
  destruct (primeb (S b)) eqn:T.
  - apply primal in T. exists (S b::x);split;[cbn;rewrite e;easy|].
    intros p [<-|m];[intuition lia|]. specialize (k p m);intuition lia.
  - exists x;split;[easy|]. intros p m;specialize (k p m);intuition lia.
Qed.
Lemma over_cat l r : D.prodAll (l++r)=D.prodAll l*D.prodAll r.
Proof. induction l;cbn [D.prodAll app];[lia|rewrite IHl;nia]. Qed.
Lemma avoids p l (pr:D.prime p) (ok:forall q, In q l -> D.prime q)
    (miss:~In p l) : ~Nat.divide p (D.prodAll l).
Proof.
  induction l as [|q l IH];[apply B.noUnit;easy|].
  intro d. destruct (D.splitPrime _ _ _ pr d) as [a|b].
  - destruct (proj2 (ok q (or_introl eq_refl)) p a);[destruct pr;lia|subst;apply miss;left;easy].
  - apply IH;[intros;apply ok;right;easy|intro;apply miss;right;easy|exact b].
Qed.
Lemma combine l m (nd:NoDup l)
    (ok:forall q, In q l -> D.prime q /\ Nat.divide q m) : Nat.divide (D.prodAll l) m.
Proof.
  induction nd as [|p l outside nd IH].
  - exists m;cbn [D.prodAll];lia.
  - destruct (ok p (or_introl eq_refl)) as [pr dv].
    specialize (IH ltac:(intros;apply ok;right;easy)).
    pose proof (avoids p l pr ltac:(intros q x;apply (ok q (or_intror x))) outside) as miss.
    destruct IH as [k e]. rewrite e in dv.
    destruct (D.splitPrime _ _ _ pr dv) as [[r t]|x];[exists r;cbn [D.prodAll];nia|easy].
Qed.
Definition prod n := D.prodAll (primes n).

Lemma slice n i (h:i<=n) (lo:n-i<=i) (live:i<n) :
    prod n<=B.bin n i*prod i.
Proof.
  destruct (primeRange i n h) as [l [e use]].
  assert (nd:NoDup l).
  { pose proof (distinct n) as K. rewrite e in K;apply (NoDup_app_remove_r _ _ K). }
  assert (H:Nat.divide (D.prodAll l) (B.bin n i)).
  { apply combine;[exact nd|]. intros q u. destruct (use _ u) as [a [b p]].
    split;[easy|]. apply (band q n i p b ltac:(lia) h);lia. }
  unfold prod. rewrite e,over_cat. apply Nat.mul_le_mono_r.
  exact (Nat.divide_pos_le _ _ (positive _ _ h) H).
Qed.

Theorem primorial n : prod n<=4^n.
Proof.
  induction n using lt_wf_ind.
  destruct (le_dec n 1) as [u|u].
  - destruct n as [|[|k]];[vm_compute;lia|vm_compute;lia|lia].
  - set (k:=n/2).
    assert (cases:n=k+k \/ n=S (k+k)).
    { unfold k;pose proof (Nat.div_mod n 2 ltac:(lia));pose proof (Nat.mod_upper_bound n 2 ltac:(lia));lia. }
    destruct cases as [E|E].
    + pose proof (slice n k ltac:(lia) ltac:(lia) ltac:(lia)) as q.
      specialize (H k ltac:(lia)). rewrite E in q |- *;rewrite Nat.pow_add_r.
      eapply Nat.le_trans;[exact q|]. apply Nat.mul_le_mono;[apply midBound|easy].
    + pose proof (slice n (S k) ltac:(lia) ltac:(lia) ltac:(lia)) as q.
      specialize (H (S k) ltac:(lia)). rewrite E in q |- *.
      assert (eq:B.bin (S (k+k)) (S k)=oddRow k).
      { unfold oddRow;pose proof (across (S (k+k)) k);nia. }
      rewrite eq in q. replace (S (k+k)) with (k+S k) at 2 by lia. rewrite Nat.pow_add_r.
      eapply Nat.le_trans;[exact q|]. apply Nat.mul_le_mono;[apply oddBound|easy].
Qed.
