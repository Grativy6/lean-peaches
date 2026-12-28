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
Definition oldRow1 (i : nat) := nth i [2;1;2] 0.
Definition newRow1 (i : nat) := nth i [0;2;1;2;0] 0.
Definition forced1 (i : nat) := nth i [0;0;0] 0.
Definition single1 (i : nat) := nth i [2;1;2] 0.
Definition ceiling1 (i : nat) := nth i [1;1;0] 0.
Definition bill1 (i : nat) := nth i [0;1;0] 0.
Definition step1 (i : nat) := nth i [0;1;0;0] 0.
Theorem fit_1 : Fits 3 oldRow1 newRow1.
Proof. exact (fitCheck 3 oldRow1 newRow1 eq_refl eq_refl eq_refl). Qed.
Theorem range_1 : (forall k,Occurs 3 oldRow1 newRow1 k <-> 0<=k /\ k<=1) /\ (UniqueLedger 3 oldRow1 newRow1 <-> 0=1).
Proof. exact (rangeCheck 3 oldRow1 newRow1 0 1 fit_1 eq_refl eq_refl). Qed.
Theorem bins_1 : (forall i,i<=3 -> Room 3 oldRow1 newRow1 i=single1 i) /\ (forall i,i<3 -> Base 3 oldRow1 newRow1 (S i)=forced1 i /\ forall k,(exists f,Flows 3 oldRow1 newRow1 f /\ f (S i)=k) <-> forced1 i<=k /\ k<=ceiling1 i).
Proof. exact (binCheck 3 oldRow1 newRow1 forced1 single1 ceiling1 fit_1 eq_refl eq_refl eq_refl). Qed.
Theorem bill_1 : Trade 3 single1 step1 /\ Price 3 single1 bill1 /\ Amount 3 step1=1 /\ Amount 3 bill1=1 /\ Limit 3 single1=1.
Proof. exact (billCheck 3 single1 step1 bill1 1 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem claim_1 : ~ Occurs 3 oldRow1 newRow1 2.
Proof. exact (outsideCheck 3 oldRow1 newRow1 0 1 2 (proj1 range_1) eq_refl). Qed.
Definition oldRow2 (i : nat) := nth i [7;2;6;2;6] 0.
Definition newRow2 (i : nat) := nth i [1;4;6;3;4;4;1] 0.
Definition forced2 (i : nat) := nth i [2;0;1;0;1] 0.
Definition single2 (i : nat) := nth i [4;2;3;2;4] 0.
Definition ceiling2 (i : nat) := nth i [4;2;3;2;1] 0.
Definition bill2 (i : nat) := nth i [0;2;0;2;0] 0.
Definition step2 (i : nat) := nth i [0;2;0;2;0;0] 0.
Theorem fit_2 : Fits 5 oldRow2 newRow2.
Proof. exact (fitCheck 5 oldRow2 newRow2 eq_refl eq_refl eq_refl). Qed.
Theorem range_2 : (forall k,Occurs 5 oldRow2 newRow2 k <-> 4<=k /\ k<=8) /\ (UniqueLedger 5 oldRow2 newRow2 <-> 4=8).
Proof. exact (rangeCheck 5 oldRow2 newRow2 4 8 fit_2 eq_refl eq_refl). Qed.
Theorem bins_2 : (forall i,i<=5 -> Room 5 oldRow2 newRow2 i=single2 i) /\ (forall i,i<5 -> Base 5 oldRow2 newRow2 (S i)=forced2 i /\ forall k,(exists f,Flows 5 oldRow2 newRow2 f /\ f (S i)=k) <-> forced2 i<=k /\ k<=ceiling2 i).
Proof. exact (binCheck 5 oldRow2 newRow2 forced2 single2 ceiling2 fit_2 eq_refl eq_refl eq_refl). Qed.
Theorem bill_2 : Trade 5 single2 step2 /\ Price 5 single2 bill2 /\ Amount 5 step2=4 /\ Amount 5 bill2=4 /\ Limit 5 single2=4.
Proof. exact (billCheck 5 single2 step2 bill2 4 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem claim_2 : ~ Occurs 5 oldRow2 newRow2 3.
Proof. exact (outsideCheck 5 oldRow2 newRow2 4 8 3 (proj1 range_2) eq_refl). Qed.
Definition oldRow3 (i : nat) := nth i [1;1] 0.
Definition newRow3 (i : nat) := nth i [0;1;1;0] 0.
Definition forced3 (i : nat) := nth i [0;0] 0.
Definition single3 (i : nat) := nth i [1;1] 0.
Definition ceiling3 (i : nat) := nth i [1;0] 0.
Definition bill3 (i : nat) := nth i [1;0] 0.
Definition step3 (i : nat) := nth i [0;1;0] 0.
Theorem fit_3 : Fits 2 oldRow3 newRow3.
Proof. exact (fitCheck 2 oldRow3 newRow3 eq_refl eq_refl eq_refl). Qed.
Theorem range_3 : (forall k,Occurs 2 oldRow3 newRow3 k <-> 0<=k /\ k<=1) /\ (UniqueLedger 2 oldRow3 newRow3 <-> 0=1).
Proof. exact (rangeCheck 2 oldRow3 newRow3 0 1 fit_3 eq_refl eq_refl). Qed.
Theorem bins_3 : (forall i,i<=2 -> Room 2 oldRow3 newRow3 i=single3 i) /\ (forall i,i<2 -> Base 2 oldRow3 newRow3 (S i)=forced3 i /\ forall k,(exists f,Flows 2 oldRow3 newRow3 f /\ f (S i)=k) <-> forced3 i<=k /\ k<=ceiling3 i).
Proof. exact (binCheck 2 oldRow3 newRow3 forced3 single3 ceiling3 fit_3 eq_refl eq_refl eq_refl). Qed.
Theorem bill_3 : Trade 2 single3 step3 /\ Price 2 single3 bill3 /\ Amount 2 step3=1 /\ Amount 2 bill3=1 /\ Limit 2 single3=1.
Proof. exact (billCheck 2 single3 step3 bill3 1 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Definition stay3 (i : nat) := nth i [0;0] 0.
Definition alone3 (i : nat) := nth i [1;1] 0.
Definition bothNew3 (i : nat) := nth i [0;0;0] 0.
Theorem claim_3 : Ledger 2 oldRow3 newRow3 stay3 alone3 bothNew3 /\ Amount 2 bothNew3=0 /\ Occurs 2 oldRow3 newRow3 0.
Proof. exact (claimCheck 2 oldRow3 newRow3 stay3 alone3 bothNew3 0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Definition oldRow4 (i : nat) := nth i [1;1] 0.
Definition newRow4 (i : nat) := nth i [0;1;1;0] 0.
Definition forced4 (i : nat) := nth i [0;0] 0.
Definition single4 (i : nat) := nth i [1;1] 0.
Definition ceiling4 (i : nat) := nth i [1;0] 0.
Definition bill4 (i : nat) := nth i [1;0] 0.
Definition step4 (i : nat) := nth i [0;1;0] 0.
Theorem fit_4 : Fits 2 oldRow4 newRow4.
Proof. exact (fitCheck 2 oldRow4 newRow4 eq_refl eq_refl eq_refl). Qed.
Theorem range_4 : (forall k,Occurs 2 oldRow4 newRow4 k <-> 0<=k /\ k<=1) /\ (UniqueLedger 2 oldRow4 newRow4 <-> 0=1).
Proof. exact (rangeCheck 2 oldRow4 newRow4 0 1 fit_4 eq_refl eq_refl). Qed.
Theorem bins_4 : (forall i,i<=2 -> Room 2 oldRow4 newRow4 i=single4 i) /\ (forall i,i<2 -> Base 2 oldRow4 newRow4 (S i)=forced4 i /\ forall k,(exists f,Flows 2 oldRow4 newRow4 f /\ f (S i)=k) <-> forced4 i<=k /\ k<=ceiling4 i).
Proof. exact (binCheck 2 oldRow4 newRow4 forced4 single4 ceiling4 fit_4 eq_refl eq_refl eq_refl). Qed.
Theorem bill_4 : Trade 2 single4 step4 /\ Price 2 single4 bill4 /\ Amount 2 step4=1 /\ Amount 2 bill4=1 /\ Limit 2 single4=1.
Proof. exact (billCheck 2 single4 step4 bill4 1 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Definition stay4 (i : nat) := nth i [0;1] 0.
Definition alone4 (i : nat) := nth i [0;0] 0.
Definition bothNew4 (i : nat) := nth i [0;1;0] 0.
Theorem claim_4 : Ledger 2 oldRow4 newRow4 stay4 alone4 bothNew4 /\ Amount 2 bothNew4=1 /\ Occurs 2 oldRow4 newRow4 1.
Proof. exact (claimCheck 2 oldRow4 newRow4 stay4 alone4 bothNew4 1 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Definition oldRow5 (i : nat) := nth i [3;0;2] 0.
Definition newRow5 (i : nat) := nth i [0;0;2;1;2] 0.
Theorem failed_5 : ~ (exists f,Flows 3 oldRow5 newRow5 f) /\ Old 3 oldRow5 1=accMass newRow5 3+1 /\ 0<1.
Proof. exact (belowCheck 3 oldRow5 newRow5 1 1 eq_refl eq_refl eq_refl). Qed.
Definition oldRow6 (i : nat) := nth i [3;1;2] 0.
Definition newRow6 (i : nat) := nth i [4;0;0;0;2] 0.
Theorem failed_6 : ~ (exists f,Flows 3 oldRow6 newRow6 f) /\ accMass newRow6 1=Old 3 oldRow6 1+1 /\ 0<1.
Proof. exact (aboveCheck 3 oldRow6 newRow6 0 1 eq_refl eq_refl eq_refl). Qed.
Definition oldRow7 (i : nat) := nth i [3;0;2] 0.
Definition newRow7 (i : nat) := nth i [0;0;3;1;2] 0.
Theorem failed_7 : ~ (exists f,Flows 3 oldRow7 newRow7 f) /\ Old 3 oldRow7 4=5 /\ accMass newRow7 5=6.
Proof. exact (totalCheck 3 oldRow7 newRow7 5 6 eq_refl eq_refl eq_refl). Qed.
Definition oldRow8 (i : nat) := nth i [0] 0.
Definition newRow8 (i : nat) := nth i [0;0;0] 0.
Definition forced8 (i : nat) := nth i [0] 0.
Definition single8 (i : nat) := nth i [0] 0.
Definition ceiling8 (i : nat) := nth i [0] 0.
Definition bill8 (i : nat) := nth i [0] 0.
Definition step8 (i : nat) := nth i [0;0] 0.
Theorem fit_8 : Fits 1 oldRow8 newRow8.
Proof. exact (fitCheck 1 oldRow8 newRow8 eq_refl eq_refl eq_refl). Qed.
Theorem range_8 : (forall k,Occurs 1 oldRow8 newRow8 k <-> 0<=k /\ k<=0) /\ (UniqueLedger 1 oldRow8 newRow8 <-> 0=0).
Proof. exact (rangeCheck 1 oldRow8 newRow8 0 0 fit_8 eq_refl eq_refl). Qed.
Theorem bins_8 : (forall i,i<=1 -> Room 1 oldRow8 newRow8 i=single8 i) /\ (forall i,i<1 -> Base 1 oldRow8 newRow8 (S i)=forced8 i /\ forall k,(exists f,Flows 1 oldRow8 newRow8 f /\ f (S i)=k) <-> forced8 i<=k /\ k<=ceiling8 i).
Proof. exact (binCheck 1 oldRow8 newRow8 forced8 single8 ceiling8 fit_8 eq_refl eq_refl eq_refl). Qed.
Theorem bill_8 : Trade 1 single8 step8 /\ Price 1 single8 bill8 /\ Amount 1 step8=0 /\ Amount 1 bill8=0 /\ Limit 1 single8=0.
Proof. exact (billCheck 1 single8 step8 bill8 0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Definition stay8 (i : nat) := nth i [0] 0.
Definition alone8 (i : nat) := nth i [0] 0.
Definition bothNew8 (i : nat) := nth i [0;0] 0.
Theorem claim_8 : Ledger 1 oldRow8 newRow8 stay8 alone8 bothNew8 /\ Amount 1 bothNew8=0 /\ Occurs 1 oldRow8 newRow8 0.
Proof. exact (claimCheck 1 oldRow8 newRow8 stay8 alone8 bothNew8 0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Definition oldRow9 (i : nat) := nth i [9] 0.
Definition newRow9 (i : nat) := nth i [2;3;4] 0.
Definition forced9 (i : nat) := nth i [4] 0.
Definition single9 (i : nat) := nth i [3] 0.
Definition ceiling9 (i : nat) := nth i [4] 0.
Definition bill9 (i : nat) := nth i [0] 0.
Definition step9 (i : nat) := nth i [0;0] 0.
Theorem fit_9 : Fits 1 oldRow9 newRow9.
Proof. exact (fitCheck 1 oldRow9 newRow9 eq_refl eq_refl eq_refl). Qed.
Theorem range_9 : (forall k,Occurs 1 oldRow9 newRow9 k <-> 4<=k /\ k<=4) /\ (UniqueLedger 1 oldRow9 newRow9 <-> 4=4).
Proof. exact (rangeCheck 1 oldRow9 newRow9 4 4 fit_9 eq_refl eq_refl). Qed.
Theorem bins_9 : (forall i,i<=1 -> Room 1 oldRow9 newRow9 i=single9 i) /\ (forall i,i<1 -> Base 1 oldRow9 newRow9 (S i)=forced9 i /\ forall k,(exists f,Flows 1 oldRow9 newRow9 f /\ f (S i)=k) <-> forced9 i<=k /\ k<=ceiling9 i).
Proof. exact (binCheck 1 oldRow9 newRow9 forced9 single9 ceiling9 fit_9 eq_refl eq_refl eq_refl). Qed.
Theorem bill_9 : Trade 1 single9 step9 /\ Price 1 single9 bill9 /\ Amount 1 step9=0 /\ Amount 1 bill9=0 /\ Limit 1 single9=0.
Proof. exact (billCheck 1 single9 step9 bill9 0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Definition stay9 (i : nat) := nth i [2] 0.
Definition alone9 (i : nat) := nth i [3] 0.
Definition bothNew9 (i : nat) := nth i [0;4] 0.
Theorem claim_9 : Ledger 1 oldRow9 newRow9 stay9 alone9 bothNew9 /\ Amount 1 bothNew9=4 /\ Occurs 1 oldRow9 newRow9 4.
Proof. exact (claimCheck 1 oldRow9 newRow9 stay9 alone9 bothNew9 4 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Definition oldRow10 (i : nat) := nth i [4;0;3] 0.
Definition newRow10 (i : nat) := nth i [1;3;0;2;1] 0.
Definition forced10 (i : nat) := nth i [0;0;1] 0.
Definition single10 (i : nat) := nth i [3;0;2] 0.
Definition ceiling10 (i : nat) := nth i [0;0;1] 0.
Definition bill10 (i : nat) := nth i [0;0;0] 0.
Definition step10 (i : nat) := nth i [0;0;0;0] 0.
Theorem fit_10 : Fits 3 oldRow10 newRow10.
Proof. exact (fitCheck 3 oldRow10 newRow10 eq_refl eq_refl eq_refl). Qed.
Theorem range_10 : (forall k,Occurs 3 oldRow10 newRow10 k <-> 1<=k /\ k<=1) /\ (UniqueLedger 3 oldRow10 newRow10 <-> 1=1).
Proof. exact (rangeCheck 3 oldRow10 newRow10 1 1 fit_10 eq_refl eq_refl). Qed.
Theorem bins_10 : (forall i,i<=3 -> Room 3 oldRow10 newRow10 i=single10 i) /\ (forall i,i<3 -> Base 3 oldRow10 newRow10 (S i)=forced10 i /\ forall k,(exists f,Flows 3 oldRow10 newRow10 f /\ f (S i)=k) <-> forced10 i<=k /\ k<=ceiling10 i).
Proof. exact (binCheck 3 oldRow10 newRow10 forced10 single10 ceiling10 fit_10 eq_refl eq_refl eq_refl). Qed.
Theorem bill_10 : Trade 3 single10 step10 /\ Price 3 single10 bill10 /\ Amount 3 step10=0 /\ Amount 3 bill10=0 /\ Limit 3 single10=0.
Proof. exact (billCheck 3 single10 step10 bill10 0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Definition stay10 (i : nat) := nth i [1;0;0] 0.
Definition alone10 (i : nat) := nth i [3;0;2] 0.
Definition bothNew10 (i : nat) := nth i [0;0;0;1] 0.
Theorem claim_10 : Ledger 3 oldRow10 newRow10 stay10 alone10 bothNew10 /\ Amount 3 bothNew10=1 /\ Occurs 3 oldRow10 newRow10 1.
Proof. exact (claimCheck 3 oldRow10 newRow10 stay10 alone10 bothNew10 1 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Definition oldRow11 (i : nat) := nth i [1;1;1;1;1] 0.
Definition newRow11 (i : nat) := nth i [0;1;1;1;1;1;0] 0.
Definition forced11 (i : nat) := nth i [0;0;0;0;0] 0.
Definition single11 (i : nat) := nth i [1;1;1;1;1] 0.
Definition ceiling11 (i : nat) := nth i [1;1;1;1;0] 0.
Definition bill11 (i : nat) := nth i [0;1;0;1;0] 0.
Definition step11 (i : nat) := nth i [0;1;0;1;0;0] 0.
Theorem fit_11 : Fits 5 oldRow11 newRow11.
Proof. exact (fitCheck 5 oldRow11 newRow11 eq_refl eq_refl eq_refl). Qed.
Theorem range_11 : (forall k,Occurs 5 oldRow11 newRow11 k <-> 0<=k /\ k<=2) /\ (UniqueLedger 5 oldRow11 newRow11 <-> 0=2).
Proof. exact (rangeCheck 5 oldRow11 newRow11 0 2 fit_11 eq_refl eq_refl). Qed.
Theorem bins_11 : (forall i,i<=5 -> Room 5 oldRow11 newRow11 i=single11 i) /\ (forall i,i<5 -> Base 5 oldRow11 newRow11 (S i)=forced11 i /\ forall k,(exists f,Flows 5 oldRow11 newRow11 f /\ f (S i)=k) <-> forced11 i<=k /\ k<=ceiling11 i).
Proof. exact (binCheck 5 oldRow11 newRow11 forced11 single11 ceiling11 fit_11 eq_refl eq_refl eq_refl). Qed.
Theorem bill_11 : Trade 5 single11 step11 /\ Price 5 single11 bill11 /\ Amount 5 step11=2 /\ Amount 5 bill11=2 /\ Limit 5 single11=2.
Proof. exact (billCheck 5 single11 step11 bill11 2 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Definition stay11 (i : nat) := nth i [0;1;0;1;0] 0.
Definition alone11 (i : nat) := nth i [0;0;0;0;1] 0.
Definition bothNew11 (i : nat) := nth i [0;1;0;1;0;0] 0.
Theorem claim_11 : Ledger 5 oldRow11 newRow11 stay11 alone11 bothNew11 /\ Amount 5 bothNew11=2 /\ Occurs 5 oldRow11 newRow11 2.
Proof. exact (claimCheck 5 oldRow11 newRow11 stay11 alone11 bothNew11 2 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Definition oldRow12 (i : nat) := nth i [0;0;0;0;0;0;0;0;256] 0.
Definition newRow12 (i : nat) := nth i [0;0;0;0;0;0;0;0;0;0;256] 0.
Definition forced12 (i : nat) := nth i [0;0;0;0;0;0;0;0;256] 0.
Definition single12 (i : nat) := nth i [0;0;0;0;0;0;0;0;0] 0.
Definition ceiling12 (i : nat) := nth i [0;0;0;0;0;0;0;0;256] 0.
Definition bill12 (i : nat) := nth i [0;0;0;0;0;0;0;0;0] 0.
Definition step12 (i : nat) := nth i [0;0;0;0;0;0;0;0;0;0] 0.
Theorem fit_12 : Fits 9 oldRow12 newRow12.
Proof. exact (fitCheck 9 oldRow12 newRow12 eq_refl eq_refl eq_refl). Qed.
Theorem range_12 : (forall k,Occurs 9 oldRow12 newRow12 k <-> 256<=k /\ k<=256) /\ (UniqueLedger 9 oldRow12 newRow12 <-> 256=256).
Proof. exact (rangeCheck 9 oldRow12 newRow12 256 256 fit_12 eq_refl eq_refl). Qed.
Theorem bins_12 : (forall i,i<=9 -> Room 9 oldRow12 newRow12 i=single12 i) /\ (forall i,i<9 -> Base 9 oldRow12 newRow12 (S i)=forced12 i /\ forall k,(exists f,Flows 9 oldRow12 newRow12 f /\ f (S i)=k) <-> forced12 i<=k /\ k<=ceiling12 i).
Proof. exact (binCheck 9 oldRow12 newRow12 forced12 single12 ceiling12 fit_12 eq_refl eq_refl eq_refl). Qed.
Theorem bill_12 : Trade 9 single12 step12 /\ Price 9 single12 bill12 /\ Amount 9 step12=0 /\ Amount 9 bill12=0 /\ Limit 9 single12=0.
Proof. exact (billCheck 9 single12 step12 bill12 0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Definition stay12 (i : nat) := nth i [0;0;0;0;0;0;0;0;0] 0.
Definition alone12 (i : nat) := nth i [0;0;0;0;0;0;0;0;0] 0.
Definition bothNew12 (i : nat) := nth i [0;0;0;0;0;0;0;0;0;256] 0.
Theorem claim_12 : Ledger 9 oldRow12 newRow12 stay12 alone12 bothNew12 /\ Amount 9 bothNew12=256 /\ Occurs 9 oldRow12 newRow12 256.
Proof. exact (claimCheck 9 oldRow12 newRow12 stay12 alone12 bothNew12 256 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Definition oldRow13 (i : nat) := nth i [1;2] 0.
Definition newRow13 (i : nat) := nth i [0;0;0;3] 0.
Theorem failed_13 : ~ (exists f,Flows 2 oldRow13 newRow13 f) /\ Old 2 oldRow13 1=accMass newRow13 3+1 /\ 0<1.
Proof. exact (belowCheck 2 oldRow13 newRow13 1 1 eq_refl eq_refl eq_refl). Qed.
Definition oldRow14 (i : nat) := nth i [1;1] 0.
Definition newRow14 (i : nat) := nth i [0;0;0;2] 0.
Theorem failed_14 : ~ (exists f,Flows 2 oldRow14 newRow14 f) /\ Old 2 oldRow14 1=accMass newRow14 3+1 /\ 0<1.
Proof. exact (belowCheck 2 oldRow14 newRow14 1 1 eq_refl eq_refl eq_refl). Qed.
