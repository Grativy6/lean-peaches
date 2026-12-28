From Stdlib Require Import Arith Bool List Lia.
Require Import RunNames Retired CompleteTable Keep Roof Window Faces Radius Count Seven Courier Divider Seal.
Require Import LineItems Shortest Interval Position Quotes Routing Panel Grants Calibration.
Import ListNotations.
Require Import Columns Omissions Edges Bill.

Definition six := 6.
Record Strip := mk {low:nat; high:nat; a1:nat; a2:nat; b1:nat; b2:nat}.
Definition Plan := nat -> Strip.
Definition pick t i (x y:Strip) := if Nat.eq_dec t i then x else y.
Definition orP (p q:Prop) := p \/ q.
Definition groupOf i := if (15<=?i)&&(i<=?27) then i-14 else 0.
Definition truth (p:Plan) : Panel := fun t i => (low (p t)<=?i) && (i<=?high (p t)).
Definition ask (p:Plan) : Panel := fun t i =>
  let r:=p t in let k:=groupOf i in
    ((a1 r<=?k)&&(k<=?a2 r))||((b1 r<=?k)&&(k<=?b2 r)).
Definition afford lists calls :=
  exists n, n<=lists /\ exists f q, recorded reserve reserve 42 n f /\
    reliable reserve reserve 42 n 14 f q /\ bill n q<=calls.

Definition Short : Plan :=
fun t =>
  pick t zero (mk 20 27 0 13 1 0) (
  pick t one (mk 15 23 0 5 6 13) (
  pick t two (mk 18 25 1 5 10 13) (
  pick t three (mk 16 21 1 2 6 9) (
  pick t four (mk 17 18 1 3 4 5) (
  pick t five (mk 21 22 6 7 8 9) (mk 25 26 10 11 12 13))))))
.

Definition Cheap : Plan :=
fun t =>
  pick t zero (mk 15 27 0 13 1 0) (
  pick t one (mk 23 27 1 13 1 0) (
  pick t two (mk 19 25 1 8 9 13) (
  pick t three (mk 17 20 1 4 5 8) (
  pick t four (mk 25 26 9 11 12 13) (
  pick t five (mk 16 17 1 2 3 4) (
  pick t six (mk 20 21 5 6 7 8) (mk 24 24 9 10 1 0)))))))
.

Definition ShortLaw : Prop :=
both (recorded reserve reserve fortyTwo seven (truth Short))
  (both (Detect fortyTwo fifteen fifteen seven (truth Short) (ask Short))
    (eqN (bill seven (ask Short)) hundredFourteen))
.

Definition CheapLaw : Prop :=
both (recorded reserve reserve fortyTwo eight (truth Cheap))
  (both (Detect fortyTwo fifteen fifteen eight (truth Cheap) (ask Cheap))
    (eqN (bill eight (ask Cheap)) ninetyTwo))
.

Definition ExactPriceLaw : Prop :=
allN (fun n => allN (fun c =>
   iffP (afford n c)
     (orP (both (leN seven n) (leN hundredFourteen c))
       (both (leN eight n) (leN ninetyTwo c)))))
.

Definition CostLaw : Prop :=
allN (fun c =>
  both (iffP (afford seven c) (leN hundredFourteen c))
    (iffP (afford eight c) (leN ninetyTwo c)))
.

Fixpoint each n (p:nat->bool) :=
  match n with 0=>true|S i=>each i p && p i end.
Fixpoint found n (p:nat->bool) :=
  match n with 0=>false|S i=>found i p || p i end.
Definition real (p:Plan) n :=
  each n (fun t => (15<=?low(p t)) && (low(p t)<=?high(p t)) && (high(p t)<=?27)).
Definition checks (p:Plan) n := each 13 (fun k=>each 43 (fun j=>
  let i:=15+k in
  (i=?j) || found n (fun t=>ask p t i && ask p t j && negb (Bool.eqb (truth p t i) (truth p t j))))).
Lemma at_each {n p} (h:each n p=true) i (l:i<n) : p i=true.
Proof.
  induction n as [|n ih]. lia. cbn [each]in h. apply andb_true_iff in h. destruct h as [u v].
  destruct (Nat.eq_dec i n)as [e|e]. now subst. apply ih;auto;lia.
Qed.
Lemma if_found {n p} (h:found n p=true) : exists t,t<n /\ p t=true.
Proof.
  induction n as [|n ih]. discriminate. cbn [found]in h.
  apply orb_true_iff in h. destruct h as [u|v].
  - destruct (ih u) as [i [l x]]. exists i. split;auto;lia.
  - exists n. split;auto;lia.
Qed.
Lemma realize p n (h:real p n=true):recorded reserve reserve 42 n (truth p).
Proof.
  intros t l. unfold real in h.
  pose proof (at_each h t l)as ok. rewrite !andb_true_iff,!Nat.leb_le in ok.
  destruct (window fixed_law fixed_law 42 (low(p t)) (high(p t))
      ltac:(change(15<=low(p t));lia) ltac:(lia) ltac:(change(high(p t)+15<=42);lia))
      as [xs [len x]].
  exists xs. split. exact len. intro i. unfold truth. now rewrite x,andb_true_iff,!Nat.leb_le.
Qed.
Lemma confirm p n (h:checks p n=true) : Detect 42 15 15 n (truth p) (ask p).
Proof.
  intros i j live cap ne. change(15<=i /\ i+15<=42)in live.
  change(j<=42)in cap. change(i<>j)in ne. unfold checks in h.
  pose proof (at_each (at_each h (i-15) ltac:(lia)) j ltac:(lia))as e.
  cbv beta zeta in e. replace (15+(i-15))with i in e by lia.
  apply Nat.eqb_neq in ne. rewrite ne,orb_false_l in e.
  destruct (if_found e)as [t [l hit]].
  rewrite !andb_true_iff,negb_true_iff in hit. destruct hit as [[x y] d].
  exists t. split. exact l. split. exact x. split. exact y.
  change (truth p t i<>truth p t j). intro eq. rewrite eq,Bool.eqb_reflx in d. discriminate.
Qed.
Theorem short_law : ShortLaw.
Proof. split. apply realize. vm_compute. reflexivity. split.
  apply confirm. vm_compute. reflexivity. vm_compute. reflexivity. Qed.
Theorem cheap_law : CheapLaw.
Proof. split. apply realize. vm_compute. reflexivity. split.
  apply confirm. vm_compute. reflexivity. vm_compute. reflexivity. Qed.
Theorem exact_price_law : ExactPriceLaw.
Proof.
  intros n c. change(afford n c <-> (7<=n /\ 114<=c) \/ (8<=n /\ 92<=c)).
  split.
  - intros [j [l [f [q [realF [ok budget]]]]]].
    pose proof (port_law j f q realF ok)as h.
    change(7<=j /\ 92<=bill j q /\ (j<=7->114<=bill j q))in h. lia.
  - intros [[l b]|[l b]].
    + destruct short_law as [realF [ok costEq]].
      exists 7. split. exact l. exists (truth Short),(ask Short). split. exact realF. split.
      exact (proj2 (miss_law _ _ _ _ _ fixed_law fixed_law _ _ _ _ realF) ok).
      change (bill 7 (ask Short)=114)in costEq. lia.
    + destruct cheap_law as [realF [ok costEq]].
      exists 8. split. exact l. exists (truth Cheap),(ask Cheap). split. exact realF. split.
      exact (proj2 (miss_law _ _ _ _ _ fixed_law fixed_law _ _ _ _ realF) ok).
      change (bill 8 (ask Cheap)=92)in costEq. lia.
Qed.
Theorem cost_law : CostLaw.
Proof.
  intro c. change ((afford 7 c <-> 114<=c) /\ (afford 8 c <-> 92<=c)).
  assert (x:afford 7 c <-> (7<=7 /\ 114<=c) \/ (8<=7 /\ 92<=c))by exact (exact_price_law 7 c).
  assert (y:afford 8 c <-> (7<=8 /\ 114<=c) \/ (8<=8 /\ 92<=c))by exact (exact_price_law 8 c).
  rewrite x,y. lia.
Qed.
