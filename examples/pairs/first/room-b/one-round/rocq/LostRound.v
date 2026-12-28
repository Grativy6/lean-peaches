From Stdlib Require Import List Arith Bool Lia PeanoNat.
Import ListNotations.

Definition leN (a b : nat) := a <= b.
Definition iffP (a b : Prop) := a <-> b.
Definition both (a b : Prop) := a /\ b.
Definition negP (a : Prop) := ~a.
Definition allN (f : nat -> Prop) := forall i, f i.
Definition plusN (a b : nat) := a+b.
Definition timesN (a b : nat) := a*b.
Definition nextN (a : nat) := S a.
Definition beforeN (a : nat) := Nat.pred a.
Definition output (ds:list nat) p := map (fun d=>d <? p) ds.
Fixpoint flexible (n r t:nat) (live:nat->Prop) : Prop :=
 match r with
 | 0 => forall p q, live p -> live q -> p=q
 | S k => exists ds:list nat, length ds<=t /\ (forall d, In d ds -> d<n) /\
           forall p, live p -> flexible n k (t-length ds)
                         (fun q=>live q /\ output ds q=output ds p)
 end.
Definition search n r t := flexible n r t (fun p=>p<=n).
Definition pow2 (k:nat) := 2^k.

Definition TodayLaw : Prop :=
both (negP (search 100 6 7)) (search 100 7 7)
.

Definition SequentialLaw : Prop :=
allN (fun n => allN (fun k => iffP (search n k k)
  (leN (nextN n) (pow2 k))))
.

Definition LostLaw : Prop :=
allN (fun n => allN (fun k => iffP (search n (nextN k) (plusN k 2))
  (leN (nextN n) (timesN 3 (pow2 k)))))
.

Definition LastLaw : Prop :=
allN (fun k => both
  (search (beforeN (timesN 3 (pow2 k))) (nextN k) (plusN k 2))
  (negP (search (timesN 3 (pow2 k)) (nextN k) (plusN k 2))))
.

Definition cap r t := if r <? t then (3*2^t)/4 else 2^t.

Lemma basepow t : 1<=2^t.
Proof. induction t; cbn; lia. Qed.
Lemma batch b : b+1<=2^b.
Proof. induction b; [cbn; lia|]. rewrite Nat.pow_succ_r'; lia. Qed.
Lemma two_up b : 2<=b -> 4*(b+1)<=3*2^b.
Proof.
  intro l. induction l; [cbn;lia|]. rewrite Nat.pow_succ_r'. lia.
Qed.

Lemma bound r t : 1<=cap r t /\ cap r t<=2^t /\ (r<t -> 4*cap r t<=3*2^t).
Proof.
  unfold cap. pose proof (batch t).
  destruct (Nat.ltb_spec0 r t); [|lia].
  pose proof (Nat.div_mod (3*2^t) 4 ltac:(lia)).
  pose proof (Nat.mod_upper_bound (3*2^t) 4 ltac:(lia)). lia.
Qed.

Lemma pack r t b : b<=t -> (b+1)*cap r (t-b)<=cap (S r) t.
Proof.
  intro bt. destruct (bound r (t-b)) as [pos [u paid]].
  assert (pow : 2^t=2^b * 2^(t-b)) by (rewrite <-Nat.pow_add_r; f_equal; lia).
  unfold cap at 2. destruct (Nat.ltb_spec0 (S r) t).
  - apply Nat.div_le_lower_bound; [lia|].
    destruct (Nat.le_gt_cases 2 b) as [ge|lt].
    + pose proof (two_up b ge). nia.
    + specialize (paid ltac:(lia)).
      destruct b as [|[|b]]; cbn [Nat.pow] in pow; lia.
  - apply Nat.le_trans with (2^b*2^(t-b)); [apply Nat.mul_le_mono;auto using batch|lia].
Qed.

Definition count (ds:list nat) p := length (filter (fun d=>d <? p) ds).
Lemma small ds p : count ds p <= length ds.
Proof. unfold count. induction ds; cbn [length filter]; [lia|]. destruct (a <? p); cbn [length]; lia. Qed.
Lemma monotone ds i j : i<=j -> count ds i<=count ds j.
Proof.
  unfold count. intro ij. induction ds; cbn [length filter]; [lia|].
  destruct (Nat.ltb_spec0 a i), (Nat.ltb_spec0 a j); cbn [length];lia.
Qed.

Lemma middle ds i j k :
 i<=j -> j<=k -> count ds i=count ds k -> output ds j=output ds i.
Proof.
  unfold count, output. intros a b. induction ds as [|d ds ih]; [reflexivity|].
  pose proof (monotone ds i k ltac:(lia)) as h. unfold count in h.
  cbn [filter map]. destruct (Nat.ltb_spec0 d i), (Nat.ltb_spec0 d j), (Nat.ltb_spec0 d k);
  cbn [length];intro e;try lia;f_equal;apply ih;lia.
Qed.

(* An interval longer than the child capacity forces at least one new yes. *)
Lemma upper n r t s a x : flexible n r t s ->
 (forall j, a<=j -> j<a+x -> s j) -> x<=cap r t.
Proof.
  revert t s a x. induction r as [|r ih]; intros t s a x job live.
  - destruct (Nat.le_gt_cases x 1); [pose proof (bound 0 t);lia|].
    specialize (job a (a+1) (live a ltac:(lia) ltac:(lia)) (live (a+1) ltac:(lia) ltac:(lia))). lia.
  - destruct job as [ds [budget [allowed next]]].
    set (c:=cap r (t-length ds)).
    assert (cl: 1<=c) by (apply bound).
    assert (cost : forall i, i*c<x -> i<=count ds (a+i*c)).
    { induction i; [lia|]. rewrite Nat.mul_succ_l. intro fit.
      specialize (IHi ltac:(lia)). pose proof (monotone ds (a+i*c) (a+(i*c+c)) ltac:(lia)).
      destruct (Nat.eq_dec (count ds (a+i*c)) (count ds (a+(i*c+c)))) as [eq|ne]; [|lia].
      specialize (next (a+i*c) (live (a+i*c) ltac:(lia) ltac:(lia))).
      assert (bad : S c<=c).
      { apply (ih _ _ (a+i*c) _ next). intros j l h.
        split; [apply live;lia|apply (middle ds (a+i*c) j (a+(i*c+c)) l ltac:(lia) eq)]. }
      lia. }
    apply Nat.le_trans with ((length ds+1)*c); [|apply pack;assumption].
    destruct (Nat.le_gt_cases x ((length ds+1)*c)); [assumption|].
    specialize (cost (length ds+1) ltac:(lia)).
    pose proof (small ds (a+(length ds+1)*c)). lia.
Qed.

Definition cut n k := Nat.min (n-1) (k-1).

Lemma clip n k p q : 0<n -> 0<k -> p<=n -> q<=n ->
 (cut n k <? p)=(cut n k <? q) -> (p<k <-> q<k).
Proof.
  unfold cut; intros p1 p2 p3 p4.
  destruct (Nat.ltb_spec0 (Nat.min (n-1) (k-1)) p),
           (Nat.ltb_spec0 (Nat.min (n-1) (k-1)) q); intros;try discriminate;lia.
Qed.

Lemma trivial_live n r t (s:nat->Prop) : (forall p, s p -> p=0) -> flexible n r t s.
Proof.
  revert s. induction r; intros s l.
  - intros p q a b. now rewrite (l p a), (l q b).
  - exists []. split; [cbn;lia|]. split; [cbn;tauto|].
    intros p h. cbn [length]. rewrite Nat.sub_0_r. apply IHr. intros x [a _]. now apply l.
Qed.

Lemma binary n k a (s:nat->Prop) : 0<n ->
 (forall p, s p -> p<=n /\ a<=p<a+2^k) -> flexible n k k s.
Proof.
  revert a s. induction k; intros a s hn box.
  - intros p q l r. specialize (box p l) as u. specialize (box q r). cbn in *. lia.
  - set (m:=a+2^k). pose proof (basepow k) as pos.
    exists [cut n m]. split; [cbn;lia|]. split.
    + intros d [<-|[]]. unfold cut. lia.
    + intros p live. pose proof (box p live) as [pn range].
      assert (same : forall q, s q /\ output [cut n m] q=output [cut n m] p ->
             q<=n /\ a<=q<a+2^(S k) /\ (q<m <-> p<m)).
      { intros q [l e]. destruct (box q l) as [b c]. split; [assumption|]. split; [assumption|].
        apply (clip n m q p hn ltac:(unfold m;lia) b pn).
        cbn [output map] in e. now injection e. }
      change (flexible n k (k-0) (fun q=>s q /\ output [cut n m] q=output [cut n m] p)).
      rewrite Nat.sub_0_r.
      destruct (Nat.lt_ge_cases p m) as [l|g].
      * apply (IHk a _ hn). intros q u. specialize (same q u). unfold m in *. lia.
      * apply (IHk m _ hn). intros q u. specialize (same q u).
        unfold m in *. rewrite Nat.pow_succ_r' in same. lia.
Qed.

Lemma triples n k : S n <= 3*2^k -> search n (S k) (k+2).
Proof.
  intro fits. destruct (Nat.eq_dec n 0) as [->|ne].
  - apply trivial_live. intros. lia.
  - pose proof (basepow k) as pos.
    set (m:=2^k).
    exists [cut n m;cut n (2*m)]. split; [cbn;lia|]. split.
    + intros d [<-|[<-|[]]]; unfold cut; lia.
    + intros p pn.
      assert (same : forall q, q<=n /\ output [cut n m;cut n (2*m)] q=output [cut n m;cut n (2*m)] p ->
            q<=n /\ (q<m <-> p<m) /\ (q<2*m <-> p<2*m)).
      { intros q [b e]. cbn [output map] in e. injection e as u v.
        split; [exact b|]. split; apply (clip n); unfold m in *;auto;lia. }
      cbn [length]. replace (k+2-2) with k by lia.
      destruct (Nat.lt_ge_cases p m), (Nat.lt_ge_cases p (2*m)).
      * apply (binary n k 0 _ ltac:(lia)). intros q u. specialize (same q u). unfold m in *. lia.
      * lia.
      * apply (binary n k m _ ltac:(lia)). intros q u. specialize (same q u). unfold m in *. lia.
      * apply (binary n k (2*m) _ ltac:(lia)). intros q u. specialize (same q u). unfold m in *. lia.
Qed.

Lemma maximum n r t : search n r t -> S n <= cap r t.
Proof. intro game. apply (upper n r t _ 0 (S n) game). intros. lia. Qed.

Theorem sequential_law : SequentialLaw.
Proof.
  intros n k. unfold leN, nextN, pow2. split.
  - intro h. exact (Nat.le_trans _ _ _ (maximum n k k h) (proj1 (proj2 (bound k k)))).
  - intro h. destruct (Nat.eq_dec n 0).
    + apply trivial_live. intros;lia.
    + apply (binary n k 0 _ ltac:(lia)). intros;lia.
Qed.

Theorem lost_law : LostLaw.
Proof.
  intros n k. unfold leN, nextN, pow2,timesN,plusN. split; [|apply triples].
  intro h. pose proof (maximum n (S k) (k+2) h).
  pose proof (proj2 (proj2 (bound (S k) (k+2))) ltac:(lia)) as lim.
  rewrite Nat.pow_add_r in lim. cbn [Nat.pow] in lim. lia.
Qed.

Theorem today_law : TodayLaw.
Proof.
  split.
  - intro job. pose proof (proj1 (lost_law 100 5) job) as e. cbv in e. lia.
  - apply (proj2 (sequential_law 100 7)). cbv. lia.
Qed.

Theorem last_law : LastLaw.
Proof.
  intro k. unfold beforeN,timesN,pow2,nextN,plusN. pose proof (basepow k).
  split; [apply (proj2 (lost_law _ k)) |intro job; apply (proj1 (lost_law _ k)) in job];
  unfold leN,nextN,timesN,pow2 in *; lia.
Qed.
