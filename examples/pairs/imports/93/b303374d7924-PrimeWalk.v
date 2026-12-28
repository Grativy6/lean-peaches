From Stdlib Require Import List Arith PeanoNat Lia.
Require FlatRoster DeeperRows VoteOverlap.
Import ListNotations.
Require Import FirstCatch.
From Stdlib Require Import Bool Logic.ConstructiveEpsilon.

(* Use a bounded test for the elementary prime predicate of Room B. *)
Definition primeb p :=
  (1 <? p) && negb (existsb (fun d => (1 <? d) && (p mod d =? 0)) (seq 0 p)).
Lemma primal p : primeb p=true <-> D.prime p.
Proof.
  unfold primeb. rewrite andb_true_iff, Nat.ltb_lt,negb_true_iff;split.
  - intros [hi h];split;[easy|]. intros d t.
    destruct (Nat.eq_dec d 1) as [->|a];[auto|].
    destruct (Nat.eq_dec d p) as [->|b];[auto|].
    assert (d<>0) by (destruct t as [k e];nia).
    pose proof (Nat.divide_pos_le d p ltac:(lia) t).
    apply Nat.Lcm0.mod_divide in t.
    apply Bool.not_true_iff_false in h. exfalso. apply h.
    apply existsb_exists. exists d. rewrite in_seq,andb_true_iff,Nat.ltb_lt,Nat.eqb_eq;lia.
  - intros [hi pr]. split;[easy|].
    apply Bool.not_true_iff_false. intro h. apply existsb_exists in h.
    destruct h as [d [a b]]. apply in_seq in a.
    rewrite andb_true_iff,Nat.ltb_lt,Nat.eqb_eq,Nat.Lcm0.mod_divide in b.
    specialize (pr d (proj2 b));lia.
Qed.

Fixpoint primes n :=
  match n with 0=>[] | S k=>if primeb n then n::primes k else primes k end.
Definition pi n := length (primes n).
Lemma prime_in n p : In p (primes n) <-> D.prime p /\ p<=n.
Proof.
  induction n as [|n IH].
  - cbn [primes In];unfold D.prime;intuition lia.
  - cbn [primes]. destruct (primeb (S n)) eqn:E.
    + rewrite primal in E. cbn [In];rewrite IH.
      split;[intros [<-|[a b]];auto;lia|intros [a b];destruct (Nat.eq_dec (S n) p);auto;right;split;easy || lia].
    + apply Bool.not_true_iff_false in E. rewrite primal in E. rewrite IH. split;[intuition lia|].
      intros [a b]. split;[exact a|]. destruct (Nat.eq_dec (S n) p);[subst;contradiction|lia].
Qed.
Lemma distinct n : NoDup (primes n).
Proof.
  induction n;[constructor|]. cbn [primes];destruct (primeb (S n));[|easy].
  constructor;[rewrite prime_in;lia|easy].
Qed.
Lemma pi_mono n m (h:n<=m) : pi n<=pi m.
Proof.
  apply NoDup_incl_length;[apply distinct|].
  intros p a;apply prime_in in a;apply prime_in;intuition lia.
Qed.

Definition nearest n q := n<q /\ D.prime q /\ (forall p,n<p -> D.prime p -> q<=p).

Lemma exists_nearest n : exists q, nearest n q.
Proof.
  destruct (D.absentPrime _ (D.posProd (primes n) ltac:(intros p h;apply prime_in in h;easy)))
     as [r [pr miss]].
  assert (a:n<r).
  { destruct (le_dec r n);[|lia]. exfalso;apply miss,D.hitProd,prime_in;easy. }
  clear miss. induction r using lt_wf_ind.
  destruct (existsb (fun p=>(n <? p) && primeb p) (seq 0 r)) eqn:e.
  - apply existsb_exists in e. destruct e as [p [l u]].
    rewrite andb_true_iff,Nat.ltb_lt,primal in u. apply in_seq in l.
    apply (H p);easy || lia.
  - exists r;split;[easy|split;[easy|]].
    intros p b d. destruct (le_dec r p);[easy|].
    exfalso;apply Bool.not_true_iff_false in e. apply e;apply existsb_exists;exists p.
    rewrite in_seq,andb_true_iff,Nat.ltb_lt,primal. intuition lia.
Qed.

Lemma nearest_dec n q : {nearest n q}+{~nearest n q}.
Proof.
  destruct (lt_dec n q) as [a|a];[|right;unfold nearest;tauto].
  destruct (primeb q) eqn:b;[apply primal in b|right;unfold nearest;rewrite <-primal,b;intuition discriminate].
  destruct (existsb (fun p=>(n <? p) && primeb p) (seq 0 q)) eqn:e.
  - right. apply existsb_exists in e. destruct e as [p [l u]].
    rewrite andb_true_iff,Nat.ltb_lt,primal in u. apply in_seq in l.
    intros [_ [_ h]]. specialize (h p (proj1 u) (proj2 u));lia.
  - left;split;[easy|split;[easy|]].
    intros p c d. destruct (le_dec q p);[easy|].
    exfalso;apply Bool.not_true_iff_false in e. apply e;apply existsb_exists;exists p.
    rewrite in_seq,andb_true_iff,Nat.ltb_lt,primal. intuition lia.
Defined.

Definition after n := proj1_sig (constructive_indefinite_ground_description_nat
  (nearest n) (nearest_dec n) (exists_nearest n)).
Lemma soon n : nearest n (after n).
Proof. unfold after;apply proj2_sig. Qed.
Lemma which n p : nearest n p -> after n=p.
Proof.
  intros [a [b c]]. destruct (soon n) as [h [k t]].
  specialize (t p a b). specialize (c _ h k);lia.
Qed.
Lemma after1 : after 1=2.
Proof. apply which;split;[lia|split;[exact D.prime2|intros;lia]]. Qed.
Lemma after2 : after 2=3.
Proof. apply which;split;[lia|split;[exact D.prime3|intros;lia]]. Qed.
Lemma after3 : after 3=5.
Proof.
  apply which;split;[lia|split;[apply primal;easy|]].
  intros p h u. assert (p<>4) by (intro;subst;apply primal in u;discriminate). lia.
Qed.
Lemma after5 : after 5=7.
Proof.
  apply which;split;[lia|split;[apply primal;easy|]].
  intros p h u. assert (p<>6) by (intro;subst;apply primal in u;discriminate). lia.
Qed.
Lemma before_after s : primes (after s - 1)=primes s.
Proof.
  destruct (soon s) as [l [p u]].
  assert (H:forall k,s<=k -> k<after s -> primes k=primes s).
  { intros k a. induction a as [|k a IH];[easy|]. intro b. cbn [primes].
    destruct (primeb (S k)) eqn:e;[apply primal in e;specialize (u _ ltac:(exact (le_n_S _ _ a)) e);lia|apply IH;lia]. }
  apply H;lia.
Qed.
Lemma primes_step q : D.prime q -> primes q=q::primes (q-1).
Proof.
  destruct q as [|q];[intros [h _];lia|].
  intro h;apply primal in h;cbn [primes];rewrite h. replace (S q-1) with q by lia;easy.
Qed.
