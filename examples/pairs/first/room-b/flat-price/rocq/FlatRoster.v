From Stdlib Require Import List Arith Lia PeanoNat.
Require DeeperRows VoteOverlap.
Module D := DeeperRows.
Import ListNotations.

Definition eqN (a b : nat) := a = b.
Definition leN (a b : nat) := a <= b.
Definition implies (a b : Prop) := a -> b.
Definition allN (f : nat -> Prop) := forall i, f i.
Definition nextN (a : nat) := S a.
Definition bin := VoteOverlap.binom.
Definition Labels := list nat.
Definition each (p:Labels->Prop) := forall s, NoDup s -> p s.
Definition inside n i := 0<i<n.
Definition valid n k (q:list nat) := length q<=k /\ forall i, In i q -> inside n i.
Fixpoint value n (q:list nat) :=
 match q with []=>0 | i::t=>Nat.gcd (bin n i) (value n t) end.
Definition serves n k (s:Labels) := forall q, valid n k q -> value n q<>1 ->
  exists p, In p s /\ D.prime p /\ Nat.divide p (value n q).
Definition least n k (s:Labels) :=
 serves n k s /\ forall t, NoDup t -> serves n k t -> length s <= length t.
Definition keeps n k s := least n k s /\ serves n (S k) s.
Definition size (s:Labels) := length s.
Definition same (s t:Labels) := forall i, In i s <-> In i t.
Definition uniqueBest n k := exists s, NoDup s /\ least n k s /\
 forall t, NoDup t -> least n k t -> same t s.
Definition shows n p := exists i,inside n i /\ Nat.divide p (bin n i).
Definition includes n p q := D.prime q /\
 forall i, inside n i -> Nat.divide p (bin n i) -> Nat.divide q (bin n i).

Definition SupportLaw : Prop :=
allN (fun n => allN (fun p => allN (fun q =>
 implies (shows n p) (implies (includes n p q)
  (implies (includes n q p) (eqN p q))))))
.

Definition StableLaw : Prop :=
allN (fun n => allN (fun k => each (fun a => each (fun b =>
 implies (leN 2 n) (implies (keeps n k a) (implies (keeps n k b)
  (same a b)))))))
.

Definition FlatLaw : Prop :=
allN (fun n => allN (fun k => each (fun a => each (fun b =>
 implies (leN 2 n) (implies (least n k a) (implies (least n (nextN k) b)
  (implies (eqN (size a) (size b)) (uniqueBest n (nextN k)))))))))
.

Lemma left n : bin n 0=1.
Proof. destruct n;reflexivity. Qed.
Lemma next n i : bin (S n) (S i)=bin n i+bin n (S i).
Proof. reflexivity. Qed.
Lemma out n i : n<i -> bin n i=0.
Proof.
  revert i. induction n; intros [|i] l; try lia; [reflexivity|].
  rewrite next,!IHn by lia. reflexivity.
Qed.
Lemma edge n : bin n n=1.
Proof. induction n;[reflexivity|]. rewrite next,IHn,out by lia. reflexivity. Qed.

Lemma count n i : S i * bin (S n) (S i) = S n * bin n i.
Proof.
  revert i. induction n; intros [|i].
  - reflexivity.
  - rewrite !out by lia. lia.
  - rewrite (next (S n) 0), !left.
    pose proof (IHn 0). rewrite left in H. nia.
  - pose proof (IHn i) as e. pose proof (IHn (S i)) as f.
    rewrite (next (S n) (S i)).
    rewrite !next in *. nia.
Qed.

Lemma primeGap p k : D.prime p -> 0<k<p -> Nat.divide p (bin p k).
Proof.
  intros pr box. destruct k; [lia|].
  assert (e:S k * bin p (S k) = p * bin (p-1) k).
  { destruct p; [lia|]. rewrite count. replace (S p-1) with p by lia. reflexivity. }
  assert (prod:Nat.divide p (S k * bin p (S k))) by (rewrite e;apply Nat.divide_factor_l).
  destruct (D.splitPrime _ _ _ pr prod) as [d|d];[|assumption].
  pose proof (Nat.divide_pos_le p (S k) ltac:(lia) d);lia.
Qed.

(* A block of p rows at a time. Only one base-p digit is stripped. *)
Definition level p x r := forall k s, s<p ->
 bin (x*p+r) (k*p+s) mod p = (bin x k * bin r s) mod p.

Lemma grow p x r : S r<p -> level p x r -> level p x (S r).
Proof.
  intros lt base k [|s] l.
  - rewrite Nat.add_succ_r,!Nat.add_0_r,!left.
    destruct k as [|k].
    + rewrite Nat.mul_0_l,!left,Nat.mul_1_r. reflexivity.
    + replace (S k*p) with (S (k*p+(p-1))) by nia.
      rewrite next,Nat.Div0.add_mod,(base k (p-1) ltac:(lia)),(out r (p-1)) by lia.
      rewrite Nat.mul_0_r,Nat.Div0.mod_0_l,Nat.add_0_l,Nat.Div0.mod_mod.
      replace (S (k*p+(p-1))) with (S k*p+0) by nia. rewrite base by lia.
      now rewrite left.
  - rewrite !Nat.add_succ_r, !next, Nat.mul_add_distr_l.
    rewrite (Nat.Div0.add_mod (bin _ _) (bin _ _)).
    replace (S (k*p+s)) with (k*p+S s) by lia.
    rewrite !base by lia. symmetry. apply Nat.Div0.add_mod.
Qed.

Lemma carry p x : D.prime p -> level p x (p-1) -> level p (S x) 0.
Proof.
  intros pr before k s low. pose proof (proj1 pr) as pos.
  replace (S x*p+0) with (S (x*p+(p-1))) by nia.
  destruct s as [|s].
  - rewrite Nat.add_0_r, left, Nat.mul_1_r.
    destruct k as [|k].
    + rewrite Nat.mul_0_l,!left. reflexivity.
    + replace (S k*p) with (S (k*p+(p-1))) by nia.
      rewrite next,(Nat.Div0.add_mod (bin _ _) (bin _ _)).
      rewrite (before k (p-1) ltac:(lia)), edge,Nat.mul_1_r.
      replace (S (k*p+(p-1))) with (S k*p+0) by nia.
      rewrite before by lia. rewrite left,Nat.mul_1_r,next. symmetry. apply Nat.Div0.add_mod.
  - rewrite Nat.add_succ_r, next, (Nat.Div0.add_mod (bin _ _) (bin _ _)).
    replace (S (k*p+s)) with (k*p+S s) by lia.
    rewrite !before by lia. rewrite <- Nat.Div0.add_mod, <-Nat.mul_add_distr_l, <-next.
    replace (S (p-1)) with p by lia. rewrite (out 0 (S s)) by lia.
    rewrite Nat.mul_0_r,Nat.Div0.mod_0_l. apply D.test0;[lia|].
    apply Nat.divide_mul_r. apply primeGap;[assumption|lia].
Qed.

Lemma blocks p : D.prime p -> forall x r,r<p -> level p x r.
Proof.
  intros pr x. induction x; intros r l; induction r as [|r grow_].
  - intros k s low. rewrite !Nat.mul_0_l,Nat.add_0_l.
    destruct k; [rewrite Nat.mul_0_l,left,Nat.mul_1_l;reflexivity|].
    rewrite (out 0 (S k*p+s)),(out 0 (S k)) by nia. now rewrite Nat.mul_0_l.
  - apply grow;auto;apply grow_;lia.
  - apply carry;auto;apply IHx. destruct pr;lia.
  - apply grow;auto;apply grow_;lia.
Qed.

Lemma digit p n i s : D.prime p -> s<p ->
 (Nat.divide p (bin n (i*p+s)) <-> Nat.divide p (bin (n/p) i) \/
                                 Nat.divide p (bin (n mod p) s)).
Proof.
  intros pr low. pose proof (proj1 pr).
  pose proof (blocks p pr (n/p) (n mod p) (Nat.mod_upper_bound n p ltac:(lia)) i s low) as value.
  replace (n/p*p+n mod p) with n in value by (pose proof (Nat.div_mod n p ltac:(lia));nia).
  rewrite <-(D.test0 _ p ltac:(lia)),value,D.test0 by lia.
  split;[apply D.splitPrime;assumption|intros [d|d]; [apply Nat.divide_mul_l|apply Nat.divide_mul_r];assumption].
Qed.
Lemma scaled p n i : D.prime p ->
 (Nat.divide p (bin n (i*p)) <-> Nat.divide p (bin (n/p) i)).
Proof.
  intro pr. pose proof (digit p n i 0 pr ltac:(destruct pr;lia)) as e.
  rewrite Nat.add_0_r,left in e.
  assert (no: ~Nat.divide p 1) by (intro a;apply Nat.divide_1_r in a;destruct pr;lia).
  tauto.
Qed.
Definition turn p n j :=
 0<j /\ j<=n /\ Nat.divide p (bin n (j-1)) /\ ~Nat.divide p (bin n j) /\
 forall i l,i<l -> l<j -> Nat.divide p (bin n i) -> Nat.divide p (bin n l).

Lemma step_index p n j : D.prime p -> turn p n j -> Nat.divide p j.
Proof.
  intros pr [pos [len_ [prev [now_ before]]]].
  destruct j as [|j];[lia|]. replace (S j-1) with j in prev by lia.
  assert (hit: Nat.divide p (S j*bin (S n) (S j)))
    by (rewrite count; apply Nat.divide_mul_r;assumption).
  destruct (D.splitPrime _ _ _ pr hit) as [e|e];[assumption|].
  rewrite next in e. exfalso. apply now_. now apply (Nat.divide_add_cancel_r _ _ _ prev).
Qed.

Lemma shrink p n k : D.prime p -> 1<k -> turn p n (k*p) -> turn p (n/p) k.
Proof.
  intros pr big [pos [len_ [prev [back before]]]].
  pose proof (proj1 pr).
  split;[lia|]. split; [apply Nat.div_le_lower_bound;nia|].
  split.
  - apply (proj1 (scaled p n (k-1) pr)).
    replace (k*p-1) with ((k-1)*p+(p-1)) in prev by nia.
    apply (proj1 (digit p n (k-1) (p-1) pr ltac:(lia))) in prev.
    apply (proj2 (scaled _ _ _ pr)).
    destruct prev as [a|a];[assumption|].
    assert (early : Nat.divide p (bin n (p-1))).
    { replace (p-1) with (0*p+(p-1)) at 1 by lia.
      apply (proj2 (digit p n 0 (p-1) pr ltac:(lia))). now right. }
    pose proof (before (p-1) ((k-1)*p) ltac:(nia) ltac:(nia) early) as e.
    now apply scaled.
  - split; [intro bad;apply back;now apply scaled|].
    intros i l lt_ lim hit.
    apply (proj1 (scaled p n l pr)). apply (before (i*p) (l*p));try nia.
    now apply scaled.
Qed.

Lemma power_index p n j : D.prime p -> turn p n j -> exists b, j=p^(S b).
Proof.
  intro pr. revert n. induction j using lt_wf_ind;intros n t.
  destruct (step_index _ _ _ pr t) as [k eq]. subst j.
  pose proof (proj1 pr). pose proof (proj1 t).
  destruct (Nat.eq_dec k 1) as [->|ne].
  - exists 0. cbn;lia.
  - destruct (H k ltac:(nia) (n/p) (shrink p n k pr ltac:(nia) t)) as [b e].
    exists (S b). rewrite Nat.pow_succ_r'. now rewrite <-e,Nat.mul_comm.
Qed.

Lemma noUnit p : D.prime p -> ~Nat.divide p 1.
Proof. intros [lo _] yes. apply Nat.divide_1_r in yes. lia. Qed.
Lemma scan (P:nat->Prop) (dec:forall i,P i \/ ~P i) n :
 (exists i,i<n /\ P i) \/ (forall i,i<n -> ~P i).
Proof.
  induction n; [right;intros;lia|].
  destruct IHn as [[i [lt_ ok]]|no].
  - left. exists i. split;auto.
  - destruct (dec n) as [yes|bad].
    + left. exists n;split;auto;lia.
    + right. intro i. destruct (Nat.eq_dec i n);[subst;auto|intros;apply no;lia].
Qed.
Lemma divides p x : D.prime p -> Nat.divide p x \/ ~Nat.divide p x.
Proof.
  intro pr. destruct (Nat.eq_dec (x mod p) 0);[left|right].
  - apply D.test0;destruct pr;auto;lia.
  - intro d. apply n. apply D.test0;destruct pr;auto;lia.
Qed.

Definition returnAt n p j := ~Nat.divide p (bin n j) /\
  exists a,a<j /\ Nat.divide p (bin n a).
Lemma decReturn n p : D.prime p -> forall j, returnAt n p j \/ ~returnAt n p j.
Proof.
  intros pr j. unfold returnAt.
  destruct (divides p (bin n j) pr) as [yes|no]; [right;tauto|].
  destruct (scan (fun i=>Nat.divide p (bin n i)) (fun i=>divides _ _ pr) j) as [found|none].
  - left;auto.
  - right. intros [_ [i [l d]]]. apply (none i l d).
Qed.

Lemma boundary n p : D.prime p -> shows n p -> exists j,turn p n j.
Proof.
  intros pr [i [good hit]].
  let property := constr:(fun j=>j<=n /\ ~Nat.divide p (bin n j) /\
                         exists k,k<j /\ Nat.divide p (bin n k)) in
  assert (first:forall j,property j->exists a,turn p n a).
  { induction j using lt_wf_ind. intros [len_ [back [k [kj live]]]].
    destruct (scan (returnAt n p) (decReturn n p pr) j) as [[l [lt_ [miss e]]]|never].
    - apply (H l lt_). split; [lia|tauto].
    - assert (go: forall a l,a<l->l<j-> Nat.divide p (bin n a) -> Nat.divide p (bin n l)).
      { intros a l alt lj ha. destruct (divides p (bin n l) pr) as [d|no]; [assumption|].
        exfalso. apply (never l lj). split; [assumption|]. now exists a. }
      exists j. split;[lia|]. split; [assumption|]. split; [|tauto].
      destruct (Nat.eq_dec (j-1) k) as [->|ne];[assumption|].
      apply (go k);auto;lia. }
  apply (first n). split;[lia|]. split;[rewrite edge;now apply noUnit|].
  exists i. unfold inside in *. tauto.
Qed.

Lemma extend_support n p q : D.prime p -> includes n p q -> forall i,i<=n ->
 Nat.divide p (bin n i) -> Nat.divide q (bin n i).
Proof.
  intros pp [pr hi] i l a. pose proof (noUnit p pp). destruct (Nat.eq_dec i 0) as [->|ne].
  - rewrite left in a. contradiction.
  - destruct (Nat.eq_dec i n) as [->|small].
    + rewrite edge in a. contradiction.
    + apply hi;[unfold inside;lia|exact a].
Qed.

Theorem support_law : SupportLaw.
Proof.
  intros n p q seen pq qp.
  pose proof (proj1 pq) as primeQ. pose proof (proj1 qp) as primeP.
  destruct (boundary _ _ primeP seen) as [j t].
  assert (other:turn q n j).
  { destruct t as [pos [len_ [prev [back monotone]]]]. split; [assumption|]. split;[auto|].
    split; [apply (extend_support n p q primeP pq);auto;lia|]. split.
    - intro u. apply back. exact (extend_support n q p primeQ qp j len_ u).
    - intros i l il lj h. apply (extend_support n p q primeP pq);[lia|].
      apply (monotone i);auto. apply (extend_support n q p primeQ qp);auto;lia. }
  destruct (power_index _ _ _ primeQ other) as [b e].
  pose proof (step_index _ _ _ primeP t) as pdiv. rewrite e in pdiv.
  destruct (proj2 primeQ p (D.primePower _ _ _ primeP pdiv)); [destruct primeP;lia|assumption].
Qed.

Lemma gcd_test a b p : Nat.divide p (Nat.gcd a b) <-> Nat.divide p a /\ Nat.divide p b.
Proof.
  split.
  - intros d. split; eapply Nat.divide_trans; [exact d|apply Nat.gcd_divide_l|exact d|apply Nat.gcd_divide_r].
  - intros [l r]. apply Nat.gcd_greatest;assumption.
Qed.

Lemma common n l p :
 Nat.divide p (value n l) <-> forall i,In i l -> Nat.divide p (bin n i).
Proof.
  induction l as [|i l ih].
  - split;[intros ? j f;contradiction|intros; apply Nat.divide_0_r].
  - cbn [value]. rewrite gcd_test,ih. split.
    + intros [x xs] j [<-|mem];auto.
    + intro ok. split;[apply ok;now left|intros;apply ok;now right].
Qed.

Lemma drop_label n k s p :
 NoDup s -> least n k s -> In p s ->
 (forall l,valid n k l -> value n l<>1 ->
   exists r,In r s /\ r<>p /\ D.prime r /\ Nat.divide r (value n l)) -> False.
Proof.
  intros nd [_ min_] mem enough. apply in_split in mem as [a [b e]]. subst s.
  assert (ok:serves n k (a++b)).
  { intros l allowed useful.
    destruct (enough l allowed useful) as [r [present [diff cert]]].
    exists r. split; [|exact cert]. apply in_app_iff in present.
    apply in_app_iff. cbn in present. intuition congruence. }
  specialize (min_ _ (NoDup_remove_1 _ _ _ nd) ok). rewrite !length_app in min_.
  cbn in min_. lia.
Qed.

(* A question exclusive to the missing label can be augmented by a column.
   The winning replacement from the larger budget answers the shorter
   question too. *)
Lemma avoid n k s p q l i :
 keeps n k s -> D.prime q -> valid n k l -> Nat.divide q (value n l) ->
 inside n i -> Nat.divide q (bin n i) -> ~Nat.divide p (bin n i) ->
 exists r, In r s /\ r<>p /\ D.prime r /\ Nat.divide r (value n l).
Proof.
  intros [_ paid] pr [size legal] hit inside_ qi miss.
  assert (ok:valid n (S k) (i::l)).
  { split;[cbn;lia|]. intros j [<-|at_];auto. }
  assert (yes:Nat.divide q (value n (i::l))) by
    (apply Nat.gcd_greatest;assumption).
  assert (ne:value n (i::l)<>1) by (intro eq; rewrite eq in yes;exact (noUnit q pr yes)).
  destruct (paid (i::l) ok ne) as [r [present [rr d]]].
  apply gcd_test in d as [here rest].
  exists r. repeat split;try assumption.
  - intro eq;subst;contradiction.
  - exact (proj1 rr).
  - exact (proj2 rr).
Qed.

Lemma compare n p q : D.prime p -> D.prime q ->
 includes n p q \/ exists i, inside n i /\ Nat.divide p (bin n i) /\ ~Nat.divide q (bin n i).
Proof.
  intros a b.
  set (P:=fun i=>0<i /\ Nat.divide p (bin n i) /\ ~Nat.divide q (bin n i)).
  assert (dec:forall i,P i \/ ~P i).
  { intro i. unfold P.
    destruct (divides p (bin n i) a), (divides q (bin n i) b), (Nat.eq_dec i 0);
      first [right;tauto|right;intros [l _];lia|left;split;[lia|tauto]]. }
  destruct (scan P dec n) as [[i [l [r t]]]|none].
  - right. exists i;split;[split;assumption|exact t].
  - left. split; [exact b|]. intros i [lo hi] d.
    destruct (divides q (bin n i) b); [assumption|].
    exfalso. apply (none _ hi). unfold P. tauto.
Qed.

Lemma top n k s p q :
 NoDup s -> keeps n k s -> In q s -> D.prime q -> includes n q p -> includes n p q.
Proof.
  intros nd keep mem pr [pp sub].
  destruct (compare n p q pp pr) as [ok|[i [legal [pi miss]]]];[exact ok|].
  exfalso. apply (drop_label n k s q nd (proj1 keep) mem).
  intros l allowed ne. destruct (proj1 (proj1 keep) l allowed ne) as [r [rs [prime_ hit]]].
  destruct (Nat.eq_dec r q) as [->|diff].
  - apply (avoid n k s q p l i keep pp allowed); try assumption.
    apply common. intros j jl. exact (sub j (proj2 allowed j jl) (proj1 (common n l q) hit _ jl)).
  - exists r. auto.
Qed.

Lemma visible_hit n k s l :
  2<=n -> keeps n k s -> valid n k l -> value n l<>1 ->
  exists q, In q s /\ D.prime q /\ shows n q /\ Nat.divide q (value n l).
Proof.
  intros high plan legal bad. destruct l as [|i l].
  - assert (one:bin n 1=n).
    { destruct n; [lia|]. pose proof (count n 0) as h. rewrite left in h. lia. }
    assert (simple : value n [1]=n).
    { cbn [value]. rewrite one,Nat.gcd_0_r. reflexivity. }
    assert (ok:valid n (S k) [1]).
    { split; [cbn;lia|]. intros i [<-|[]]. unfold inside;lia. }
    destruct (proj2 plan [1] ok ltac:(lia)) as [q [member [pr hit]]].
    exists q. split; [assumption|]. split; [assumption|]. split.
    + exists 1. split; [unfold inside;lia|]. rewrite one. now rewrite simple in hit.
    + apply Nat.divide_0_r.
  - destruct (proj1 (proj1 plan) _ legal bad) as [q [member [pr hit]]].
    exists q. split; [assumption|]. split; [assumption|]. split;[|exact hit].
    exists i. split.
    + apply (proj2 legal);now left.
    + apply (proj1 (common n (i::l) q) hit). now left.
Qed.

Lemma included n k a b :
 2<=n -> NoDup a -> NoDup b -> keeps n k a -> keeps n k b -> incl a b.
Proof.
  intros high da db aa bb p member. destruct (in_dec Nat.eq_dec p b);[assumption|].
  exfalso. apply (drop_label n k a p da (proj1 aa) member).
  intros l legal bad.
  destruct (proj1 (proj1 aa) _ legal bad) as [r [ra [prime_ hit]]].
  destruct (Nat.eq_dec r p) as [->|ne]; [|exists r;auto].
  destruct (visible_hit n k b l high bb legal bad) as [q [qb [pr [seen divides_]]]].
  destruct (compare n q p pr prime_) as [sub|[i [inside_ [qi miss]]]].
  - assert (q=p) by (apply (support_law n q p seen sub); exact (top n k b p q db bb qb pr sub)).
    subst. contradiction.
  - exact (avoid n k a p q l i aa pr legal divides_ inside_ qi miss).
Qed.

Theorem stable_law : StableLaw.
Proof.
  intros n k a da b db high aa bb p. split.
  - apply (included n k a b high da db aa bb).
  - apply (included n k b a high db da bb aa).
Qed.

Lemma continues n k a b :
 least n k a -> least n (S k) b -> length a=length b -> keeps n k b.
Proof.
  intros [early min_] [late opt] sizes. split; [|assumption]. split.
  - intros l [bounds inside_] bad. apply late; [split; [lia|assumption]|assumption].
  - intros x nd ok. rewrite <-sizes. exact (min_ x nd ok).
Qed.

Theorem flat_law : FlatLaw.
Proof.
  intros n k a da b db hi early late sizes. exists b. split;[assumption|].
  split; [assumption|]. intros v dv best.
  pose proof (proj2 late v dv (proj1 best)).
  pose proof (proj2 best b db (proj1 late)).
  apply (stable_law n k v dv b db hi).
  - apply (continues n k a v early best). unfold eqN,size in sizes. lia.
  - exact (continues n k a b early late sizes).
Qed.
