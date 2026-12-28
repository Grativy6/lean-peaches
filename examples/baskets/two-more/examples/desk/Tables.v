From Stdlib Require Import Arith Bool Lia List.
Import ListNotations.
Require Import RunNames LineItems TwoMore.

Fixpoint allTests (n:nat) (p:nat -> bool) :=
  match n with 0 => true | S x => allTests x p && p x end.

Lemma allTests_iff n p : allTests n p=true <-> forall i,i<n -> p i=true.
Proof.
  induction n as [|n ih].
  - split;intros;try reflexivity;lia.
  - cbn [allTests]. rewrite Bool.andb_true_iff,ih. split.
    + intros [h l] i hi. destruct (Nat.eq_dec i n) as [->|ne];[exact l|apply h;lia].
    + intro h. split;[intros i hi|];apply h;lia.
Qed.

Theorem fitCheck n a b
    (w:Old n a (S n)=accMass b (S (S n)))
    (left:allTests (S n) (fun i => accMass b (S i) <=? Old n a (S i))=true)
    (right:allTests (S n) (fun i => Old n a i <=? accMass b (S (S i)))=true) :
    Fits n a b.
Proof.
  split;[exact w|]. intros i hi. unfold leN in hi. split;apply Nat.leb_le.
  - apply (proj1 (allTests_iff _ _) left). lia.
  - apply (proj1 (allTests_iff _ _) right). lia.
Qed.

Theorem rangeCheck n a b l u (p:Fits n a b)
    (h:Low n a b=l) (v:High n a b=u) :
    (forall k,Occurs n a b k <-> l<=k /\ k<=u) /\ (UniqueLedger n a b <-> l=u).
Proof.
  subst l u. split;[|exact (count_law n a b p)].
  intro k. pose proof (range_law n a b k) as q. unfold iffP,both,leN in q. tauto.
Qed.

Theorem binCheck n a b d r w (p:Fits n a b)
    (lo:allTests n (fun i => sameN (Base n a b (S i)) (d i))=true)
    (rd:allTests (S n) (fun i => sameN (Room n a b i) (r i))=true)
    (hi:allTests n (fun i => sameN (d i+Nat.min (r i) (r (S i))) (w i))=true) :
    (forall i,i<=n -> Room n a b i=r i) /\
    (forall i,i<n -> Base n a b (S i)=d i /\
      forall k,(exists f,Flows n a b f /\ f (S i)=k) <-> d i<=k /\ k<=w i).
Proof.
  assert (eq:forall i,i<=n -> Room n a b i=r i).
  { intros i h. apply Nat.eqb_eq. apply (proj1 (allTests_iff _ _) rd). lia. }
  split;[exact eq|]. intros i l.
  pose proof (proj1 (allTests_iff _ _) lo i l) as x.
  pose proof (proj1 (allTests_iff _ _) hi i l) as y.
  apply Nat.eqb_eq in x,y. split;[exact x|]. intro k.
  pose proof (window_law n a b i k l) as q.
  unfold iffP,leN,someMap,both,eqN,successor,addN,least in q.
  rewrite x,(eq i (ltac:(lia))),(eq (S i) l),y in q. tauto.
Qed.

Theorem billCheck n r z c m
    (a:z 0=0)
    (b:allTests (S n) (fun i => z i+z (S i) <=? r i)=true)
    (d:allTests (S n) (fun i => sameN (c i) 0 || sameN (c i) (r i))=true)
    (e:allTests n (fun i => sameN (c i) (r i) || sameN (c (S i)) (r (S i)))=true)
    (f:Amount n z=m) (g:Amount n c=m) :
    Trade n r z /\ Price n r c /\ Amount n z=m /\ Amount n c=m /\ Limit n r=m.
Proof.
  assert (t:Trade n r z).
  { split;[exact a|]. intros i h. apply Nat.leb_le.
    apply (proj1 (allTests_iff _ _) b). unfold leN in h. lia. }
  assert (p:Price n r c).
  { split;intros i hi.
    - unfold leN in hi. pose proof (proj1 (allTests_iff _ _) d i (ltac:(lia))) as ok.
      unfold sameN in ok. rewrite Bool.orb_true_iff,!Nat.eqb_eq in ok. exact ok.
    - pose proof (proj1 (allTests_iff _ _) e i hi) as ok.
      unfold sameN in ok. rewrite Bool.orb_true_iff,!Nat.eqb_eq in ok. exact ok. }
  pose proof (invoice_law _ _ _ _ t p (eq_trans f (eq_sym g))) as k.
  split;[exact t|]. split;[exact p|]. unfold eqN in k. lia.
Qed.

Theorem claimCheck n a b s t f k
    (start:f 0=0)
    (rows:allTests (S n) (fun i => sameN (Pad n a i) (s i+t i+f (S i)))=true)
    (first:b 0=s 0)
    (cols:allTests n (fun i => sameN (b (S i)) (s (S i)+t i+f i))=true)
    (last:b (S n)=f n) (amount:Amount n f=k) :
    Ledger n a b s t f /\ Amount n f=k /\ Occurs n a b k.
Proof.
  assert (h:Ledger n a b s t f).
  { split;[exact start|]. split.
    - intros i hi. apply Nat.eqb_eq. apply (proj1 (allTests_iff _ _) rows).
      unfold leN in hi. lia.
    - split;[exact first|]. split;[|exact last]. intros i hi.
      apply Nat.eqb_eq. exact (proj1 (allTests_iff _ _) cols i hi). }
  split;[exact h|]. split;[exact amount|]. exists f. split;[exists s,t;exact h|exact amount].
Qed.

Theorem outsideCheck n a b l u k
    (h:forall x,Occurs n a b x <-> l<=x /\ x<=u) (bad:((l<=?k)&&(k<=?u))=false) :
    ~ Occurs n a b k.
Proof.
  intro p. apply h in p. rewrite Bool.andb_false_iff,!Nat.leb_gt in bad. lia.
Qed.

Theorem totalCheck n a b x z
    (ha:Old n a (S n)=x) (hb:accMass b (S (S n))=z) (hne:sameN x z=false) :
    ~(exists f,Flows n a b f) /\ Old n a (S n)=x /\ accMass b (S (S n))=z.
Proof.
  split;[|split;assumption]. intro h. pose proof (proj1 (proj1 (reports_law _ _ _) h)) as t.
  unfold Total,eqN,successor in t. apply Nat.eqb_neq in hne. congruence.
Qed.

Theorem belowCheck n a b i z (ok:(i<=?n)=true)
    (nz:(0<?z)=true) (w:Old n a i=accMass b (S (S i))+z) :
    ~(exists f,Flows n a b f) /\ Old n a i=accMass b (S (S i))+z /\ 0<z.
Proof.
  apply Nat.ltb_lt in nz. apply Nat.leb_le in ok. split;[|split;assumption].
  intro p. pose proof (proj2 (proj2 (proj1 (reports_law _ _ _) p) i ok)) as l.
  unfold leN,successor in l. lia.
Qed.

Theorem aboveCheck n a b i z (ok:(i<=?n)=true)
    (nz:(0<?z)=true) (w:accMass b (S i)=Old n a (S i)+z) :
    ~(exists f,Flows n a b f) /\ accMass b (S i)=Old n a (S i)+z /\ 0<z.
Proof.
  apply Nat.ltb_lt in nz. apply Nat.leb_le in ok. split;[|split;assumption].
  intro p. pose proof (proj1 (proj2 (proj1 (reports_law _ _ _) p) i ok)) as l.
  unfold leN,successor in l. lia.
Qed.
Definition oldRow0 (i : nat) := nth i [7;2;6;2;6] 0.
Definition newRow0 (i : nat) := nth i [1;4;6;3;4;4;1] 0.
Definition forced0 (i : nat) := nth i [2;0;1;0;1] 0.
Definition single0 (i : nat) := nth i [4;2;3;2;4] 0.
Definition ceiling0 (i : nat) := nth i [4;2;3;2;1] 0.
Definition bill0 (i : nat) := nth i [0;2;0;2;0] 0.
Definition step0 (i : nat) := nth i [0;2;0;2;0;0] 0.
Theorem fit_0 : Fits 5 oldRow0 newRow0.
Proof. exact (fitCheck 5 oldRow0 newRow0 eq_refl eq_refl eq_refl). Qed.
Theorem range_0 : (forall k,Occurs 5 oldRow0 newRow0 k <-> 4<=k /\ k<=8) /\ (UniqueLedger 5 oldRow0 newRow0 <-> 4=8).
Proof. exact (rangeCheck 5 oldRow0 newRow0 4 8 fit_0 eq_refl eq_refl). Qed.
Theorem bins_0 : (forall i,i<=5 -> Room 5 oldRow0 newRow0 i=single0 i) /\ (forall i,i<5 -> Base 5 oldRow0 newRow0 (S i)=forced0 i /\ forall k,(exists f,Flows 5 oldRow0 newRow0 f /\ f (S i)=k) <-> forced0 i<=k /\ k<=ceiling0 i).
Proof. exact (binCheck 5 oldRow0 newRow0 forced0 single0 ceiling0 fit_0 eq_refl eq_refl eq_refl). Qed.
Theorem bill_0 : Trade 5 single0 step0 /\ Price 5 single0 bill0 /\ Amount 5 step0=4 /\ Amount 5 bill0=4 /\ Limit 5 single0=4.
Proof. exact (billCheck 5 single0 step0 bill0 4 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Definition stay0 (i : nat) := nth i [1;2;2;0;1] 0.
Definition alone0 (i : nat) := nth i [2;0;3;2;4] 0.
Definition bothNew0 (i : nat) := nth i [0;4;0;1;0;1] 0.
Theorem claim_0 : Ledger 5 oldRow0 newRow0 stay0 alone0 bothNew0 /\ Amount 5 bothNew0=6 /\ Occurs 5 oldRow0 newRow0 6.
Proof. exact (claimCheck 5 oldRow0 newRow0 stay0 alone0 bothNew0 6 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
