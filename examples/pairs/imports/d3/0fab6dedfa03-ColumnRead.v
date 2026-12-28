From Stdlib Require Import List Arith PeanoNat Lia.
Require FlatRoster DeeperRows VoteOverlap.
Import ListNotations.
Require Import FirstCatch PrimeWalk.
From Stdlib Require Import Bool.

Definition divides x p := x mod p =? 0.
Definition peak x := hd 0 (filter (divides x) (primes x)).
Lemma belongs x q : In q (filter (divides x) (primes x)) <->
   D.prime q /\ q<=x /\ Nat.divide q x.
Proof.
  unfold divides;rewrite filter_In,prime_in,Nat.eqb_eq,Nat.Lcm0.mod_divide;tauto.
Qed.
Lemma maximal x n q : In q (filter (divides x) (primes n)) ->
      q<=hd 0 (filter (divides x) (primes n)).
Proof.
  induction n;[easy|]. cbn [primes]. destruct (primeb (S n)) eqn:E;[|easy].
  cbn [filter];destruct (divides x (S n));[|easy].
  intros [<-|K];[easy|]. apply filter_In in K. destruct K as [K _];apply prime_in in K;cbn;lia.
Qed.
Lemma peak_bound x p : (forall q,D.prime q -> Nat.divide q x -> q<=p) -> peak x<=p.
Proof.
  intro H;unfold peak. destruct (filter (divides x) (primes x)) as [|q qs] eqn:E;[cbn;lia|].
  assert (K:In q (filter (divides x) (primes x))) by (rewrite E;left;easy).
  apply belongs in K. apply H;easy.
Qed.
Lemma top n p g i (h:eligible n p g) (pre:clear n p g) (hi:i<=n) :
    peak (reading n g i)<=p.
Proof.
  destruct h as [[pr [lo lt]] d]. unfold step in lt.
  apply peak_bound;intros q pq factor. unfold reading in factor.
  apply B.gcd_test in factor. destruct factor as [inG inB].
  destruct (le_dec q n) as [le|le];[|exfalso;exact (cannot q n i pq ltac:(lia) hi inB)].
  destruct (le_dec q p);[easy|].
  assert (H:Nat.divide q (reading n g (n-p))).
  { unfold reading;apply B.gcd_test;split;[easy|].
    apply (band q n (n-p) pq le ltac:(lia) ltac:(lia));lia. }
  unfold clear in pre;rewrite pre in H. exact (False_rect _ (B.noUnit q pq H)).
Qed.
Lemma hit n p g i (h:eligible n p g) (pre:clear n p g) (a:step n p<=i) (b:i<p) :
    reading n g i<>1 /\ peak (reading n g i)=p.
Proof.
  pose proof h as [[pr [lo _]] _]. assert (cap:i<=n) by lia.
  assert (D0:Nat.divide p (reading n g i)) by (apply (seen p n g i h cap);easy).
  split;[intro e;rewrite e in D0;exact (B.noUnit p pr D0)|].
  assert (pos:0<reading n g i).
  { unfold reading;pose proof (positive _ _ cap).
    destruct (Nat.eq_dec (Nat.gcd g (B.bin n i)) 0);[apply Nat.gcd_eq_0 in e;lia|lia]. }
  apply Nat.le_antisymm;[exact (top _ _ _ _ h pre cap)|].
  unfold peak;apply maximal;apply belongs;split;[exact pr|].
  split;[exact (Nat.divide_pos_le p _ pos D0)|easy].
Qed.

Definition plain q r := if r =? 1 then q else peak r.
Definition readAt q i r := if i <? peak r then peak r else q.
Definition works (d:nat->nat) n p g i :=
  0<i /\ i<n /\ d (reading n g i)=p.
Definition limit s := Nat.min (after s+s-2) (after (after s)-1).

Theorem serve s n p g i (h:eligible n p g) (pre:clear n p g)
    (a:s<=step n p) (b:step n p<=i) (l:i<=limit s) :
    works (readAt (after s) i) n p g i.
Proof.
  pose proof h as [[pr [lo hi]] _].
  destruct (soon s) as [k [pq least]].
  assert (low:after s<=p) by (apply least;[lia|easy]).
  unfold limit in l. assert (inside:0<i<n) by (unfold step in *;lia).
  split;[lia|split;[lia|]]. unfold readAt.
  destruct (lt_dec i p) as [u|u].
  - rewrite (proj2 (hit _ _ _ _ h pre b u)). apply Nat.ltb_lt in u;now rewrite u.
  - pose proof (top n p g i h pre ltac:(lia)) as z.
    rewrite (proj2 (Nat.ltb_ge i (peak (reading n g i))) ltac:(lia)).
    destruct (soon (after s)) as [_ [_ L]].
    destruct (Nat.eq_dec (after s) p);[easy|]. specialize (L p ltac:(lia) pr);lia.
Qed.

Lemma direct n p g i q (h:eligible n p g) (pre:clear n p g)
    (a:step n p<=i) (b:i<p) : works (plain q) n p g i.
Proof.
  pose proof h as [[pr [lo hi]] _].
  destruct (hit _ _ _ _ h pre a b) as [K L].
  unfold works,plain. apply Nat.eqb_neq in K;rewrite K,L. unfold step in *;lia.
Qed.

Lemma missed n p g i q (inside:0<i<n) (e:p=q)
    (d:Nat.divide (B.bin n i) (B.bin n (n-p))) (pre:clear n p g) :
    works (plain q) n p g i.
Proof.
  assert (H:reading n g i=1).
  { apply Nat.divide_1_r. unfold clear in pre. rewrite <-pre. unfold reading.
    apply Nat.gcd_greatest;[apply Nat.gcd_divide_l|].
    eapply Nat.divide_trans;[apply Nat.gcd_divide_r|exact d]. }
  unfold works,plain;rewrite H. cbn [Nat.eqb];lia.
Qed.

Definition lowChoice s := if s =? 1 then 1 else if s =? 2 then 2 else 6.
Definition oldChoice s := if s =? 1 then 1 else 3.

Lemma baseOld n p g (h:eligible n p g) (pre:clear n p g) (cap:step n p<=3) :
    works (plain 3) n p g (oldChoice (step n p)).
Proof.
  pose proof h as [[pr [lo hi]] _]. unfold oldChoice.
  destruct (step n p =? 1) eqn:E.
  - apply Nat.eqb_eq in E;apply direct;auto;lia.
  - apply Nat.eqb_neq in E. destruct (lt_dec 3 p);[apply direct;auto|].
    unfold step in *. assert (p=3) by lia;subst p.
    assert (n=4) by lia;subst n. apply missed;[lia|easy|apply Nat.divide_refl|easy].
Qed.
Lemma baseNew n p g (h:eligible n p g) (pre:clear n p g) (cap:step n p<=6) :
    works (plain 5) n p g (lowChoice (step n p)).
Proof.
  pose proof h as [[pr [lo hi]] _]. unfold lowChoice.
  destruct (step n p =? 1) eqn:E.
  - apply Nat.eqb_eq in E;apply direct;auto;lia.
  - destruct (step n p =? 2) eqn:H.
    + apply Nat.eqb_eq in H;apply direct;auto;lia.
    + apply Nat.eqb_neq in E;apply Nat.eqb_neq in H.
      destruct (lt_dec 6 p);[apply direct;auto|].
      assert (p<>6 /\ p<>4) by (apply primal in pr;split;intro;subst;discriminate).
      unfold step in *. assert (p=5) by lia;subst p.
      assert (Q:n=7 \/ n=8) by lia. destruct Q as [->| ->].
      * apply missed;[lia|easy|exists 3;easy|easy].
      * apply missed;[lia|easy|exists 2;easy|easy].
Qed.

(* A pure case has a single prime as its test number. *)
Definition caseAt s p := p+(s-1).
Theorem cleanAt s p (a:0<s) (b:s<p) (pr:D.prime p) :
    eligible (caseAt s p) p p /\ step (caseAt s p) p=s /\ clear (caseAt s p) p p.
Proof.
  assert (h:eligible (caseAt s p) p p)
   by (unfold eligible,target,caseAt,step;split;[split;[exact pr|lia]|apply Nat.divide_refl]).
  split;[exact h|split;[unfold caseAt,step;lia|]].
  unfold clear. set (n:=caseAt s p) in *. unfold reading.
  destruct (proj2 pr _ (Nat.gcd_divide_l p (B.bin n (n-p)))) as [E|E];[easy|].
  assert (u:Nat.divide p (reading n p (n-p))) by
    (unfold reading;rewrite E;apply Nat.divide_refl).
  apply (seen _ _ _ _ h (Nat.le_sub_l _ _)) in u. unfold step in u;lia.
Qed.
Lemma unit s p i (a:0<s) (b:s<p) (pr:D.prime p) (hi:i<caseAt s p)
    (away:i<s \/ p<=i) : reading (caseAt s p) p i=1.
Proof.
  destruct (cleanAt _ _ a b pr) as [h [e _]].
  destruct (proj2 pr _ (Nat.gcd_divide_l p (B.bin (caseAt s p) i))) as [E|E];[easy|].
  assert (u:Nat.divide p (reading (caseAt s p) p i)) by
    (unfold reading;rewrite E;apply Nat.divide_refl).
  apply (seen _ _ _ _ h (Nat.lt_le_incl _ _ hi)) in u;lia.
Qed.
