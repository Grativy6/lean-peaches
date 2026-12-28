From Stdlib Require Import List Arith PeanoNat Lia.
Import ListNotations.

Definition ltN (a b : nat) := a < b.
Definition leN (a b : nat) := a <= b.
Definition implies (a b : Prop) := a -> b.
Definition both (a b : Prop) := a /\ b.
Definition allN (f : nat -> Prop) := forall i, f i.
Definition nextN (a : nat) := S a.
Definition prime p := 1<p /\ forall d,Nat.divide d p -> d=1 \/ d=p.
Definition Rows := list nat.
Definition anyS (p:Rows->Prop) := forall s, NoDup s -> p s.
Definition someS (p:Rows->Prop) := exists s, NoDup s /\ p s.
Definition valid (s:Rows) := In 2 s /\ In 3 s /\ (forall p, In p s -> prime p).
Definition anchorsSet : Rows := [2;3].
Definition sizeOfSet (s:Rows) := length s.
Definition subsetOf (a b:Rows) := incl a b.
Definition sameSet (a b:Rows) := forall i, In i a <-> In i b.
Fixpoint prodAll (s:Rows) := match s with []=>1|i::t=>i*prodAll t end.
Definition erase p s := remove Nat.eq_dec p s.
Definition row s k i := prodAll s ^ k * prodAll (erase i s).
Definition accepts (g:nat->nat) s m a :=
 s<>[] /\ forall i, In i s -> g i mod m=a.
Definition sameReadings s k t d :=
 (s<>[] <-> t<>[]) /\ forall p, prime p -> forall j, 0<j -> j<=d ->
 forall a, accepts (row s k) s (p^j) a <-> accepts (row s k) t (p^j) a.

Definition Two : Rows -> nat -> Prop :=
fun s k => sameReadings s k anchorsSet k
.

Definition Minimum : Rows -> nat -> Prop :=
fun s k => anyS (fun t => implies (sameReadings s k t k) (leN 2 (sizeOfSet t)))
.

Definition All : Rows -> nat -> Prop :=
fun s k => anyS (fun t => implies (subsetOf t s)
  (implies (sameReadings s k t (nextN k)) (sameSet t s)))
.

Definition EnoughLaw : Prop :=
anyS (fun s => implies (valid s) (allN (fun k => Two s k)))
.

Definition NeededLaw : Prop :=
anyS (fun s => implies (valid s) (allN (fun k =>
  implies (ltN 0 k) (Minimum s k))))
.

Definition EveryLaw : Prop :=
anyS (fun s => implies (valid s) (allN (fun k => All s k)))
.

Definition JumpLaw : Prop :=
allN (fun n => allN (fun k => implies (ltN 0 k) (someS (fun s =>
  both (valid s) (both (leN n (sizeOfSet s)) (both (subsetOf anchorsSet s)
   (both (Two s k) (both (Minimum s k) (All s k)))))))))
.

Lemma splitPrime p a b : prime p -> Nat.divide p (a*b) -> Nat.divide p a \/ Nat.divide p b.
Proof.
  intros [l test] d. destruct (test _ (Nat.gcd_divide_l p a)) as [g|g].
  - right. exact (Nat.gauss p a b d g).
  - left. pose proof (Nat.gcd_divide_r p a). now rewrite g in H.
Qed.

Lemma primePower p a n : prime p -> Nat.divide p (a^n) -> Nat.divide p a.
Proof.
  intros pr. induction n;intro d.
  - apply Nat.divide_1_r in d. destruct pr; lia.
  - destruct (splitPrime _ _ _ pr d);auto.
Qed.

Lemma pp q n : forall a,Nat.divide q a -> Nat.divide (q^n) (a^n).
Proof.
  intros a [r e]. exists (r^n). rewrite e, Nat.pow_mul_l. reflexivity.
Qed.

Lemma lowerPow p j k : j<=k -> Nat.divide (p^j) (p^k).
Proof.
  intro le. replace k with (j+(k-j)) by lia. rewrite Nat.pow_add_r. apply Nat.divide_factor_l.
Qed.

Lemma test0 a b : b<>0 -> (a mod b=0 <-> Nat.divide b a).
Proof.
  intro nz. split.
  - intro eq. exists (a/b). pose proof (Nat.div_mod a b nz);nia.
  - intros [k e]. symmetry. apply (Nat.mod_unique a b k); nia.
Qed.

Lemma prime_factor x : 1<x -> exists p,prime p /\ Nat.divide p x.
Proof.
  intros large.
  assert (least : forall b, (exists i, 1<i<=b /\ Nat.divide i x) ->
    exists p, (1<p<=b /\ Nat.divide p x) /\
    forall i, 1<i -> Nat.divide i x -> p<=i).
  { induction b as [|b ih];intros [i [[lo hi] d]]; [lia|].
    assert (test : forall a, (exists i, 1<i<=a /\ Nat.divide i x) \/
       (forall i, 1<i<=a -> ~Nat.divide i x)).
    { induction a.
      - right;intros;lia.
      - destruct IHa as [[j [l dv]]|no].
        + left. exists j. split;auto;lia.
        + destruct (Nat.eq_dec (x mod S a) 0) as [yes|miss].
          * destruct a.
            -- right;intros;lia.
            -- left. exists (S (S a)). split; [lia|apply test0;auto].
          * right. intros y box yd.
            destruct (Nat.eq_dec y (S a)) as [->|ne].
            -- apply miss; apply test0;auto;lia.
            -- apply (no y); [lia|assumption]. }
    destruct (test b) as [found|none].
    - destruct (ih found) as [p [[l div] min_]].
      exists p;split; [split;auto;lia|exact min_].
    - exists i. split; [split;auto|]. intros j l dv.
      destruct (Nat.le_gt_cases i j); [lia|]. exfalso. now apply (none j ltac:(lia)). }
  destruct (least x) as [p [[[l hi] dv] min_]].
  { exists x. split; [lia|apply Nat.divide_refl]. }
  exists p. split; [split;[lia|]|exact dv].
  intros i ip. pose proof (Nat.divide_pos_le i p ltac:(lia) ip).
  destruct (Nat.eq_dec i 1); [auto|]. right.
  assert (i<>0) by (intro e;subst; apply Nat.divide_0_l in ip;lia).
  specialize (min_ i ltac:(lia) (Nat.divide_trans _ _ _ ip dv)). lia.
Qed.

Lemma prime2 : prime 2.
Proof.
  split; [lia|]. intros x [k e].
  assert (x>0 /\ k>0) by nia. lia || nia.
Qed.
Lemma prime3 : prime 3.
Proof.
  split;[lia|]. intros x [k e]. assert (x>0 /\ k>0) by nia.
  destruct (Nat.eq_dec x 2);[subst;lia|nia].
Qed.

Lemma absentPrime d : 0<d -> exists p,prime p /\ ~Nat.divide p d.
Proof.
  intros pos. destruct (prime_factor (d+1) ltac:(lia)) as [p [pr dv]].
  exists p;split; [exact pr|]. intro hit.
  pose proof (Nat.divide_sub_r _ _ _ dv hit) as bad.
  replace (d+1-d) with 1 in bad by lia. apply Nat.divide_1_r in bad. destruct pr;lia.
Qed.

Lemma hitProd s p : In p s -> Nat.divide p (prodAll s).
Proof.
  induction s as [|a s ih];[easy|]. intros [->|mem].
  - apply Nat.divide_factor_l.
  - apply Nat.divide_mul_r; auto.
Qed.
Lemma posProd s : (forall i,In i s->prime i) -> 0<prodAll s.
Proof.
  induction s as [|a s ih];intro pr; [cbn;lia|].
  specialize (ih ltac:(intros;apply pr;now right)).
  destruct (pr a ltac:(now left)). cbn; nia.
Qed.

Lemma many n : exists s,NoDup s /\ valid s /\ n<=length s.
Proof.
  induction n as [|n [s [nd [[a [b all]] count]]]].
  - exists [2;3]. split;[repeat constructor;cbn;intuition congruence|].
    split; [|lia]. unfold valid. cbn. intros; intuition (subst; auto using prime2,prime3).
  - destruct (absentPrime _ (posProd _ all)) as [p [primeP miss]].
    exists (p::s). split.
    + constructor;[intro h;apply miss;now apply hitProd|exact nd].
    + split; [unfold valid;cbn;intuition (subst;auto)|cbn;lia].
Qed.

Lemma del s p : NoDup s -> In p s -> prodAll s=p*prodAll (erase p s).
Proof.
  unfold erase. induction s as [|a s ih]; [easy|].
  intros nd mem. inversion nd as [|? ? outside unique];subst.
  cbn [prodAll remove]. destruct (Nat.eq_dec p a) as [->|ne].
  - now rewrite notin_remove.
  - destruct mem as [eq|inside];[congruence|]. cbn [prodAll].
    rewrite (ih unique inside). ring.
Qed.

Lemma factorIn s p : prime p -> (forall a,In a s -> prime a) ->
 Nat.divide p (prodAll s) -> In p s.
Proof.
  intros pr. induction s as [|a s ih]; intros all d.
  - apply Nat.divide_1_r in d. destruct pr;lia.
  - destruct (splitPrime _ _ _ pr d) as [hit|hit].
    + destruct (proj2 (all a ltac:(now left)) p hit); [destruct pr;lia|auto;now left].
    + right. apply ih; [intros;apply all;now right|exact hit].
Qed.

Lemma restore s k p : NoDup s -> In p s -> p*row s k p=prodAll s^(S k).
Proof.
  intros nd inside. unfold row. rewrite Nat.pow_succ_r'.
  replace (p*(prodAll s^k*prodAll (erase p s))) with (p*prodAll (erase p s)*prodAll s^k) by ring.
  now rewrite <- (del _ _ nd inside).
Qed.

Lemma own s p k : NoDup s -> valid s -> In p s ->
 ~Nat.divide (p^(S k)) (row s k p).
Proof.
  intros nd [_ [_ all]] hp [r e].
  pose proof (all _ hp) as pr.
  assert (pos:p<>0) by (destruct pr;lia).
  unfold row in e. rewrite (del _ _ nd hp),Nat.pow_mul_l,Nat.pow_succ_r' in e.
  assert (pow : prodAll (erase p s)^(S k) = r*p).
  { apply (proj1 (Nat.mul_cancel_l _ _ (p^k) (Nat.pow_nonzero _ _ pos))).
    rewrite Nat.pow_succ_r'. transitivity (p^k*prodAll (erase p s)^k*prodAll (erase p s)); [ring|].
    rewrite e. ring. }
  apply (remove_In Nat.eq_dec s p). apply factorIn; [assumption| |].
  - intros i h. apply all. exact (proj1 (in_remove _ _ _ _ h)).
  - apply (primePower _ _ (S k) pr). exists r. exact pow.
Qed.

Lemma other s p k q : In p s -> p<>q -> Nat.divide (p^(S k)) (row s k q).
Proof.
  intros mem diff. destruct (hitProd _ _ mem) as [a u].
  destruct (hitProd (erase q s) p (in_in_remove Nat.eq_dec s diff mem)) as [b v].
  unfold row. exists (a^k*b). rewrite u,v,Nat.pow_mul_l,Nat.pow_succ_r'. ring.
Qed.

Lemma twins a b m : m<>0 -> 2*a=3*b -> a mod m=b mod m -> Nat.divide m b.
Proof.
  intros pos eq same. pose proof (Nat.div_mod a m pos) as x.
  pose proof (Nat.div_mod b m pos) as y.
  assert (lo:b/m<=a/m) by nia.
  exists (2*(a/m-b/m)).
  rewrite Nat.mul_sub_distr_l,Nat.mul_sub_distr_r. nia.
Qed.

Lemma base s k p j : NoDup s -> valid s -> prime p -> 0<j ->
 row s k 2 mod p^j = row s k 3 mod p^j -> Nat.divide p (prodAll s).
Proof.
  intros nd [two [three all]] primeP pos eq.
  assert (h23:2*row s k 2=3*row s k 3) by (rewrite !restore;auto).
  pose proof (twins _ _ _ (Nat.pow_nonzero p j ltac:(destruct primeP;lia)) h23 eq) as d.
  apply (primePower p (prodAll s) (S k) primeP). rewrite <-(restore _ _ _ nd three).
  apply Nat.divide_mul_r. apply Nat.divide_trans with (p^j);[|assumption].
  apply Nat.divide_trans with (p^1); [rewrite Nat.pow_1_r;apply Nat.divide_refl|apply lowerPow;assumption].
Qed.

Theorem enough_law : EnoughLaw.
Proof.
  intros s nd ok k. destruct ok as [a [b all]].
  assert (ne:s<>[]) by (intro;subst;contradiction).
  split; [split;[discriminate|auto]|].
  intros p pr j pos le x. split.
  - intros [_ seen]. split; [discriminate|]. intros i [<-|[<-|[]]];now apply seen.
  - intros [_ both_].
    pose proof (both_ 2 ltac:(now left)) as y.
    pose proof (both_ 3 ltac:(right;now left)) as z.
    pose proof (base s k p j nd (conj a (conj b all)) pr pos (eq_trans y (eq_sym z))) as d.
    assert (nz:p^j<>0) by (apply Nat.pow_nonzero;destruct pr;lia).
    assert (every : forall i, row s k i mod p^j=0).
    { intro i. apply test0; [assumption|]. unfold row. apply Nat.divide_mul_l.
      apply Nat.divide_trans with (p^k); [now apply lowerPow|now apply pp]. }
    split; [assumption|]. intros i mem. now rewrite <-z,!every.
Qed.

Theorem needed_law : NeededLaw.
Proof.
  intros s nd ok k depth t nt [nonempty seen].
  destruct ok as [a [b all]].
  assert (ne:t<>[]) by (apply nonempty; intro;subst;contradiction).
  destruct t as [|x [|y ys]]; [contradiction| |unfold sizeOfSet,leN;cbn;lia].
  destruct (absentPrime _ (posProd _ all)) as [p [pr miss]].
  assert (fits: accepts (row s k) [x] (p^1) (row s k x mod p^1)).
  { split;[discriminate|]. intros i [<-|[]]. reflexivity. }
  destruct (proj2 (seen p pr 1 ltac:(lia) depth _) fits) as [_ both_].
  exfalso. apply miss. apply (base s k p 1 nd (conj a (conj b all)) pr ltac:(lia)).
  rewrite (both_ 2 a), (both_ 3 b). reflexivity.
Qed.

Theorem every_law : EveryLaw.
Proof.
  intros s nd ok k t nt sub [nonempty seen] p. split;[now apply sub|].
  intro hp. destruct (in_dec Nat.eq_dec p t); [assumption|]. exfalso.
  pose proof (proj2 (proj2 ok) p hp) as pr.
  assert (nz:p^(S k)<>0) by (apply Nat.pow_nonzero;destruct pr;lia).
  assert (fits:accepts (row s k) t (p^S k) 0).
  { split;[apply nonempty; intro;subst;contradiction|].
    intros i hi. apply test0;[assumption|]. apply other; [assumption|intro;subst;contradiction]. }
  apply (own s p k nd ok hp). apply test0; [assumption|].
  exact (proj2 (proj2 (seen p pr (S k) ltac:(lia) (Nat.le_refl _) 0) fits) p hp).
Qed.

Theorem jump_law : JumpLaw.
Proof.
  intros n k pos. destruct (many n) as [s [nd [ok len_]]]. exists s.
  split; [assumption|]. split;[assumption|]. split;[assumption|]. split.
  - intros i [<-|[<-|[]]];unfold valid in ok;tauto.
  - exact (conj (enough_law s nd ok k)
        (conj (needed_law s nd ok k pos) (every_law s nd ok k))).
Qed.
