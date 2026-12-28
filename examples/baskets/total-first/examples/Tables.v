From Stdlib Require Import Arith Bool Lia List.
Import ListNotations.
Require Import RunNames LineItems TotalFirst.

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

Theorem positiveCheck c n
    (q:allTests n (fun i => 0<?c i)=true) : Positive n c.
Proof. intros i hi. apply Nat.ltb_lt. exact (proj1 (allTests_iff _ _) q i hi). Qed.

Theorem billCheck n b c t v z
    (bill:Bill n b c t=v) (cut:Cutoff n c t=z) :
    Bill n b c t=v /\ Cutoff n c t=z.
Proof. exact (conj bill cut). Qed.

Theorem liveCheck n b c t (pos:Positive n c)
    (p:(Bill n b c t<=?power b)=true) : Possible n b c t.
Proof. apply (proj2 (exact_law _ _ _ _)). split;[exact pos|apply Nat.leb_le;exact p]. Qed.

Theorem zeroCheck n c t (pos:Positive n c)
    (p:(Bill n 0 c t<=?power 0)=true) : Pay n 0 c t.
Proof.
  split;[exact (liveCheck n 0 c t pos p)|]. intros i hi. unfold ltN in hi. lia.
Qed.

Theorem minCheck n j c t (pos:Positive n c)
    (p:(Bill n (S j) c t<=?power (S j))=true)
    (q:(power j <? Bill n j c t)=true) : Pay n (S j) c t.
Proof.
  apply (proj2 (minimum_law _ _ _ _)). split;[exact (liveCheck _ _ _ _ pos p)|].
  apply Nat.ltb_lt. exact q.
Qed.

Theorem neverCheck n c t (pos:Positive n c)
    (q:(power (Cutoff n c t)<?Bill n (Cutoff n c t) c t)=true) : ~Ever n c t.
Proof. apply (proj2 (never_law _ _ _ pos)). apply Nat.ltb_lt. exact q. Qed.

Theorem overCheck n b c t (bad:(power b <? Bill n b c t)=true) : ~ Possible n b c t.
Proof.
  intro h. pose proof (proj2 (proj1 (exact_law _ _ _ _) h)) as r.
  apply Nat.ltb_lt in bad. unfold leN in r. lia.
Qed.

Theorem codeCheck n b c t w p (fit:Possible n b c t)
    (widths:allTests n (fun i => sameN (w i) (Least b c t i))=true)
    (values:allTests n (fun i => sameN (p i) (Place n (Least b c t) i))=true) :
    Code n b c t w p.
Proof.
  pose proof (proj2 (construction_law _ _ _ _) (proj1 (exact_law _ _ _ _) fit)) as h.
  destruct h as [pos [local stop]].
  assert (x:forall i,i<n -> w i=Least b c t i).
  { intros i hi. apply Nat.eqb_eq. exact (proj1 (allTests_iff _ _) widths i hi). }
  assert (y:forall i,i<n -> p i=Place n (Least b c t) i).
  { intros i hi. apply Nat.eqb_eq. exact (proj1 (allTests_iff _ _) values i hi). }
  split;[exact pos|]. split.
  - intros i hi. rewrite (x i hi),(y i hi). exact (local i hi).
  - intros u i j hu hi hj a d. unfold Head in a,d.
    rewrite (x i hi),(y i hi) in a. rewrite (x j hj),(y j hj) in d.
    exact (stop u i j hu hi hj a d).
Qed.

Theorem packetCheck n b c t w p i x v d
    (ok:Code n b c t w p) (hi:(i<?n)=true) (hx:(x<?c i)=true)
    (payload:Word w p i x=v) (stop:b-w i=d) :
    v<power b /\ d<=t i /\ Head w i v=p i /\ Tail w i v=x /\
       (forall j,j<n -> (Head w j v=p j <-> i=j)) /\
       (forall y,y<c i -> Head w i (Word w p i y)=p i).
Proof.
  apply Nat.ltb_lt in hi,hx. subst d v.
  destruct (word_law _ _ _ _ _ _ i x ok hi hx) as [lim [r s]].
  split;[exact lim|]. split;[exact (proj1 (proj2 (proj1 (proj2 ok) i hi)))|].
  split;[exact r|]. split;[exact s|]. split.
  - intros j hj. exact (stop_law _ _ _ _ _ _ i j x ok hi hj hx).
  - intros y hy. exact (proj1 (proj2 (word_law _ _ _ _ _ _ i y ok hi hy))).
Qed.

Theorem decodeCheck n b c t w p v (ok:Code n b c t w p) :
    (exists i x,i<n /\ x<c i /\ Word w p i x=v) <->
    (exists i,i<n /\ Head w i v=p i /\ Tail w i v<c i).
Proof.
  split.
  - intros [i [x [hi [hx e]]]]. subst v.
    destruct (word_law _ _ _ _ _ _ i x ok hi hx) as [_ [q a]].
    exists i. split;[exact hi|]. split;[exact q|]. unfold eqN in a. rewrite a. exact hx.
  - intros [i [hi [x y]]]. exists i,(Tail w i v).
    split;[exact hi|]. split;[exact y|].
    pose proof (TotalFirst.power_pos (w i)).
    pose proof (Nat.div_mod v (power (w i)) (ltac:(lia))) as r.
    unfold Head,quotient in x. rewrite x,Nat.mul_comm in r. symmetry. exact r.
Qed.
Definition counts0 (i : nat) := nth i [1;4;10;12;8] 0.
Definition limits0 (i : nat) := nth i [3;3;3;3;3] 0.
Theorem positive_0 : Positive 5 counts0.
Proof. exact (positiveCheck counts0 5 eq_refl). Qed.
Theorem bill_0 : Bill 5 6 counts0 limits0=56 /\ Cutoff 5 counts0 limits0=7.
Proof. exact (billCheck 5 6 counts0 limits0 56 7 eq_refl eq_refl). Qed.
Theorem lower_0 : Pay 5 6 counts0 limits0.
Proof. exact (minCheck 5 5 counts0 limits0 positive_0 eq_refl eq_refl). Qed.
Definition widths0 (i : nat) := nth i [3;3;4;4;3] 0.
Definition codes0 (i : nat) := nth i [4;5;0;1;6] 0.
Theorem fits_0 : Possible 5 6 counts0 limits0.
Proof. exact (liveCheck 5 6 counts0 limits0 positive_0 eq_refl). Qed.
Theorem code_0 : Code 5 6 counts0 limits0 widths0 codes0.
Proof. exact (codeCheck 5 6 counts0 limits0 widths0 codes0 fits_0 eq_refl eq_refl). Qed.
Theorem word_0 : 9<power 6 /\ 2<=limits0 2 /\ Head widths0 2 9=codes0 2 /\ Tail widths0 2 9=9 /\ (forall j,j<5 -> (Head widths0 j 9=codes0 j <-> 2=j)) /\ (forall y,y<counts0 2 -> Head widths0 2 (Word widths0 codes0 2 y)=codes0 2).
Proof. exact (packetCheck 5 6 counts0 limits0 widths0 codes0 2 9 9 2 code_0 eq_refl eq_refl eq_refl eq_refl). Qed.
Definition counts1 (i : nat) := nth i [1;4;10;12;8] 0.
Definition limits1 (i : nat) := nth i [3;3;3;3;3] 0.
Theorem positive_1 : Positive 5 counts1.
Proof. exact (positiveCheck counts1 5 eq_refl). Qed.
Theorem bill_1 : Bill 5 5 counts1 limits1=48 /\ Cutoff 5 counts1 limits1=7.
Proof. exact (billCheck 5 5 counts1 limits1 48 7 eq_refl eq_refl). Qed.
Theorem lower_1 : Pay 5 6 counts1 limits1.
Proof. exact (minCheck 5 5 counts1 limits1 positive_1 eq_refl eq_refl). Qed.
Theorem fail_1 : ~ Possible 5 5 counts1 limits1.
Proof. exact (overCheck 5 5 counts1 limits1 eq_refl). Qed.
Definition counts2 (i : nat) := nth i [1;4;3] 0.
Definition limits2 (i : nat) := nth i [3;3;3] 0.
Theorem positive_2 : Positive 3 counts2.
Proof. exact (positiveCheck counts2 3 eq_refl). Qed.
Theorem bill_2 : Bill 3 3 counts2 limits2=9 /\ Cutoff 3 counts2 limits2=5.
Proof. exact (billCheck 3 3 counts2 limits2 9 5 eq_refl eq_refl). Qed.
Theorem lower_2 : Pay 3 4 counts2 limits2.
Proof. exact (minCheck 3 3 counts2 limits2 positive_2 eq_refl eq_refl). Qed.
Theorem fail_2 : ~ Possible 3 3 counts2 limits2.
Proof. exact (overCheck 3 3 counts2 limits2 eq_refl). Qed.
Definition counts3 (i : nat) := nth i [1;4;3] 0.
Definition limits3 (i : nat) := nth i [4;4;4] 0.
Theorem positive_3 : Positive 3 counts3.
Proof. exact (positiveCheck counts3 3 eq_refl). Qed.
Theorem bill_3 : Bill 3 4 counts3 limits3=9 /\ Cutoff 3 counts3 limits3=6.
Proof. exact (billCheck 3 4 counts3 limits3 9 6 eq_refl eq_refl). Qed.
Theorem lower_3 : Pay 3 4 counts3 limits3.
Proof. exact (minCheck 3 3 counts3 limits3 positive_3 eq_refl eq_refl). Qed.
Definition widths3 (i : nat) := nth i [0;2;2] 0.
Definition codes3 (i : nat) := nth i [8;0;1] 0.
Theorem fits_3 : Possible 3 4 counts3 limits3.
Proof. exact (liveCheck 3 4 counts3 limits3 positive_3 eq_refl). Qed.
Theorem code_3 : Code 3 4 counts3 limits3 widths3 codes3.
Proof. exact (codeCheck 3 4 counts3 limits3 widths3 codes3 fits_3 eq_refl eq_refl). Qed.
Theorem word_3 : 6<power 4 /\ 2<=limits3 2 /\ Head widths3 2 6=codes3 2 /\ Tail widths3 2 6=2 /\ (forall j,j<3 -> (Head widths3 j 6=codes3 j <-> 2=j)) /\ (forall y,y<counts3 2 -> Head widths3 2 (Word widths3 codes3 2 y)=codes3 2).
Proof. exact (packetCheck 3 4 counts3 limits3 widths3 codes3 2 2 6 2 code_3 eq_refl eq_refl eq_refl eq_refl). Qed.
Definition counts4 (i : nat) := nth i [4;2;2] 0.
Definition limits4 (i : nat) := nth i [1;2;2] 0.
Theorem positive_4 : Positive 3 counts4.
Proof. exact (positiveCheck counts4 3 eq_refl). Qed.
Theorem bill_4 : Bill 3 3 counts4 limits4=8 /\ Cutoff 3 counts4 limits4=3.
Proof. exact (billCheck 3 3 counts4 limits4 8 3 eq_refl eq_refl). Qed.
Theorem lower_4 : Pay 3 3 counts4 limits4.
Proof. exact (minCheck 3 2 counts4 limits4 positive_4 eq_refl eq_refl). Qed.
Definition widths4 (i : nat) := nth i [2;1;1] 0.
Definition codes4 (i : nat) := nth i [0;2;3] 0.
Theorem fits_4 : Possible 3 3 counts4 limits4.
Proof. exact (liveCheck 3 3 counts4 limits4 positive_4 eq_refl). Qed.
Theorem code_4 : Code 3 3 counts4 limits4 widths4 codes4.
Proof. exact (codeCheck 3 3 counts4 limits4 widths4 codes4 fits_4 eq_refl eq_refl). Qed.
Theorem word_4 : 3<power 3 /\ 1<=limits4 0 /\ Head widths4 0 3=codes4 0 /\ Tail widths4 0 3=3 /\ (forall j,j<3 -> (Head widths4 j 3=codes4 j <-> 0=j)) /\ (forall y,y<counts4 0 -> Head widths4 0 (Word widths4 codes4 0 y)=codes4 0).
Proof. exact (packetCheck 3 3 counts4 limits4 widths4 codes4 0 3 3 1 code_4 eq_refl eq_refl eq_refl eq_refl). Qed.
Definition counts5 (i : nat) := nth i [4;2;2] 0.
Definition limits5 (i : nat) := nth i [2;1;2] 0.
Theorem positive_5 : Positive 3 counts5.
Proof. exact (positiveCheck counts5 3 eq_refl). Qed.
Theorem bill_5 : Bill 3 3 counts5 limits5=10 /\ Cutoff 3 counts5 limits5=4.
Proof. exact (billCheck 3 3 counts5 limits5 10 4 eq_refl eq_refl). Qed.
Theorem lower_5 : Pay 3 4 counts5 limits5.
Proof. exact (minCheck 3 3 counts5 limits5 positive_5 eq_refl eq_refl). Qed.
Theorem fail_5 : ~ Possible 3 3 counts5 limits5.
Proof. exact (overCheck 3 3 counts5 limits5 eq_refl). Qed.
Definition counts6 (i : nat) := nth i [1;2;3] 0.
Definition limits6 (i : nat) := nth i [1;1;1] 0.
Theorem positive_6 : Positive 3 counts6.
Proof. exact (positiveCheck counts6 3 eq_refl). Qed.
Theorem bill_6 : Bill 3 6 counts6 limits6=96 /\ Cutoff 3 counts6 limits6=3.
Proof. exact (billCheck 3 6 counts6 limits6 96 3 eq_refl eq_refl). Qed.
Theorem lower_6 : ~ Ever 3 counts6 limits6.
Proof. exact (neverCheck 3 counts6 limits6 positive_6 eq_refl). Qed.
Theorem fail_6 : ~ Possible 3 6 counts6 limits6.
Proof. exact (overCheck 3 6 counts6 limits6 eq_refl). Qed.
Definition counts7 (i : nat) := nth i [1] 0.
Definition limits7 (i : nat) := nth i [0] 0.
Theorem positive_7 : Positive 1 counts7.
Proof. exact (positiveCheck counts7 1 eq_refl). Qed.
Theorem bill_7 : Bill 1 0 counts7 limits7=1 /\ Cutoff 1 counts7 limits7=0.
Proof. exact (billCheck 1 0 counts7 limits7 1 0 eq_refl eq_refl). Qed.
Theorem lower_7 : Pay 1 0 counts7 limits7.
Proof. exact (zeroCheck 1 counts7 limits7 positive_7 eq_refl). Qed.
Definition widths7 (i : nat) := nth i [0] 0.
Definition codes7 (i : nat) := nth i [0] 0.
Theorem fits_7 : Possible 1 0 counts7 limits7.
Proof. exact (liveCheck 1 0 counts7 limits7 positive_7 eq_refl). Qed.
Theorem code_7 : Code 1 0 counts7 limits7 widths7 codes7.
Proof. exact (codeCheck 1 0 counts7 limits7 widths7 codes7 fits_7 eq_refl eq_refl). Qed.
Theorem word_7 : 0<power 0 /\ 0<=limits7 0 /\ Head widths7 0 0=codes7 0 /\ Tail widths7 0 0=0 /\ (forall j,j<1 -> (Head widths7 j 0=codes7 j <-> 0=j)) /\ (forall y,y<counts7 0 -> Head widths7 0 (Word widths7 codes7 0 y)=codes7 0).
Proof. exact (packetCheck 1 0 counts7 limits7 widths7 codes7 0 0 0 0 code_7 eq_refl eq_refl eq_refl eq_refl). Qed.
Definition counts8 (i : nat) := nth i [5] 0.
Definition limits8 (i : nat) := nth i [0] 0.
Theorem positive_8 : Positive 1 counts8.
Proof. exact (positiveCheck counts8 1 eq_refl). Qed.
Theorem bill_8 : Bill 1 3 counts8 limits8=8 /\ Cutoff 1 counts8 limits8=3.
Proof. exact (billCheck 1 3 counts8 limits8 8 3 eq_refl eq_refl). Qed.
Theorem lower_8 : Pay 1 3 counts8 limits8.
Proof. exact (minCheck 1 2 counts8 limits8 positive_8 eq_refl eq_refl). Qed.
Definition widths8 (i : nat) := nth i [3] 0.
Definition codes8 (i : nat) := nth i [0] 0.
Theorem fits_8 : Possible 1 3 counts8 limits8.
Proof. exact (liveCheck 1 3 counts8 limits8 positive_8 eq_refl). Qed.
Theorem code_8 : Code 1 3 counts8 limits8 widths8 codes8.
Proof. exact (codeCheck 1 3 counts8 limits8 widths8 codes8 fits_8 eq_refl eq_refl). Qed.
Theorem word_8 : 4<power 3 /\ 0<=limits8 0 /\ Head widths8 0 4=codes8 0 /\ Tail widths8 0 4=4 /\ (forall j,j<1 -> (Head widths8 j 4=codes8 j <-> 0=j)) /\ (forall y,y<counts8 0 -> Head widths8 0 (Word widths8 codes8 0 y)=codes8 0).
Proof. exact (packetCheck 1 3 counts8 limits8 widths8 codes8 0 4 4 0 code_8 eq_refl eq_refl eq_refl eq_refl). Qed.
Definition counts9 (i : nat) := nth i [1;6;10;4] 0.
Definition limits9 (i : nat) := nth i [3;3;3;3] 0.
Theorem positive_9 : Positive 4 counts9.
Proof. exact (positiveCheck counts9 4 eq_refl). Qed.
Theorem bill_9 : Bill 4 5 counts9 limits9=32 /\ Cutoff 4 counts9 limits9=7.
Proof. exact (billCheck 4 5 counts9 limits9 32 7 eq_refl eq_refl). Qed.
Theorem lower_9 : Pay 4 5 counts9 limits9.
Proof. exact (minCheck 4 4 counts9 limits9 positive_9 eq_refl eq_refl). Qed.
Definition widths9 (i : nat) := nth i [2;3;4;2] 0.
Definition codes9 (i : nat) := nth i [6;2;0;7] 0.
Theorem fits_9 : Possible 4 5 counts9 limits9.
Proof. exact (liveCheck 4 5 counts9 limits9 positive_9 eq_refl). Qed.
Theorem code_9 : Code 4 5 counts9 limits9 widths9 codes9.
Proof. exact (codeCheck 4 5 counts9 limits9 widths9 codes9 fits_9 eq_refl eq_refl). Qed.
Theorem word_9 : 5<power 5 /\ 1<=limits9 2 /\ Head widths9 2 5=codes9 2 /\ Tail widths9 2 5=5 /\ (forall j,j<4 -> (Head widths9 j 5=codes9 j <-> 2=j)) /\ (forall y,y<counts9 2 -> Head widths9 2 (Word widths9 codes9 2 y)=codes9 2).
Proof. exact (packetCheck 4 5 counts9 limits9 widths9 codes9 2 5 5 1 code_9 eq_refl eq_refl eq_refl eq_refl). Qed.
Definition counts10 (i : nat) := nth i [1;6;10;4] 0.
Definition limits10 (i : nat) := nth i [2;2;2;2] 0.
Theorem positive_10 : Positive 4 counts10.
Proof. exact (positiveCheck counts10 4 eq_refl). Qed.
Theorem bill_10 : Bill 4 5 counts10 limits10=40 /\ Cutoff 4 counts10 limits10=6.
Proof. exact (billCheck 4 5 counts10 limits10 40 6 eq_refl eq_refl). Qed.
Theorem lower_10 : Pay 4 6 counts10 limits10.
Proof. exact (minCheck 4 5 counts10 limits10 positive_10 eq_refl eq_refl). Qed.
Theorem fail_10 : ~ Possible 4 5 counts10 limits10.
Proof. exact (overCheck 4 5 counts10 limits10 eq_refl). Qed.
Definition counts11 (i : nat) := nth i [1;1;1;1] 0.
Definition limits11 (i : nat) := nth i [2;2;2;2] 0.
Theorem positive_11 : Positive 4 counts11.
Proof. exact (positiveCheck counts11 4 eq_refl). Qed.
Theorem bill_11 : Bill 4 4 counts11 limits11=16 /\ Cutoff 4 counts11 limits11=2.
Proof. exact (billCheck 4 4 counts11 limits11 16 2 eq_refl eq_refl). Qed.
Theorem lower_11 : Pay 4 2 counts11 limits11.
Proof. exact (minCheck 4 1 counts11 limits11 positive_11 eq_refl eq_refl). Qed.
Definition widths11 (i : nat) := nth i [2;2;2;2] 0.
Definition codes11 (i : nat) := nth i [0;1;2;3] 0.
Theorem fits_11 : Possible 4 4 counts11 limits11.
Proof. exact (liveCheck 4 4 counts11 limits11 positive_11 eq_refl). Qed.
Theorem code_11 : Code 4 4 counts11 limits11 widths11 codes11.
Proof. exact (codeCheck 4 4 counts11 limits11 widths11 codes11 fits_11 eq_refl eq_refl). Qed.
Theorem word_11 : 12<power 4 /\ 2<=limits11 3 /\ Head widths11 3 12=codes11 3 /\ Tail widths11 3 12=0 /\ (forall j,j<4 -> (Head widths11 j 12=codes11 j <-> 3=j)) /\ (forall y,y<counts11 3 -> Head widths11 3 (Word widths11 codes11 3 y)=codes11 3).
Proof. exact (packetCheck 4 4 counts11 limits11 widths11 codes11 3 0 12 2 code_11 eq_refl eq_refl eq_refl eq_refl). Qed.
Definition counts12 (i : nat) := nth i [1;1] 0.
Definition limits12 (i : nat) := nth i [1;1] 0.
Theorem positive_12 : Positive 2 counts12.
Proof. exact (positiveCheck counts12 2 eq_refl). Qed.
Theorem bill_12 : Bill 2 1 counts12 limits12=2 /\ Cutoff 2 counts12 limits12=1.
Proof. exact (billCheck 2 1 counts12 limits12 2 1 eq_refl eq_refl). Qed.
Theorem lower_12 : Pay 2 1 counts12 limits12.
Proof. exact (minCheck 2 0 counts12 limits12 positive_12 eq_refl eq_refl). Qed.
Definition widths12 (i : nat) := nth i [0;0] 0.
Definition codes12 (i : nat) := nth i [0;1] 0.
Theorem fits_12 : Possible 2 1 counts12 limits12.
Proof. exact (liveCheck 2 1 counts12 limits12 positive_12 eq_refl). Qed.
Theorem code_12 : Code 2 1 counts12 limits12 widths12 codes12.
Proof. exact (codeCheck 2 1 counts12 limits12 widths12 codes12 fits_12 eq_refl eq_refl). Qed.
Theorem word_12 : 1<power 1 /\ 1<=limits12 1 /\ Head widths12 1 1=codes12 1 /\ Tail widths12 1 1=0 /\ (forall j,j<2 -> (Head widths12 j 1=codes12 j <-> 1=j)) /\ (forall y,y<counts12 1 -> Head widths12 1 (Word widths12 codes12 1 y)=codes12 1).
Proof. exact (packetCheck 2 1 counts12 limits12 widths12 codes12 1 0 1 1 code_12 eq_refl eq_refl eq_refl eq_refl). Qed.
Definition counts13 (i : nat) := nth i [1;2;1] 0.
Definition limits13 (i : nat) := nth i [2;2;2] 0.
Theorem positive_13 : Positive 3 counts13.
Proof. exact (positiveCheck counts13 3 eq_refl). Qed.
Theorem bill_13 : Bill 3 3 counts13 limits13=6 /\ Cutoff 3 counts13 limits13=3.
Proof. exact (billCheck 3 3 counts13 limits13 6 3 eq_refl eq_refl). Qed.
Theorem lower_13 : Pay 3 2 counts13 limits13.
Proof. exact (minCheck 3 1 counts13 limits13 positive_13 eq_refl eq_refl). Qed.
Definition widths13 (i : nat) := nth i [1;1;1] 0.
Definition codes13 (i : nat) := nth i [0;1;2] 0.
Theorem fits_13 : Possible 3 3 counts13 limits13.
Proof. exact (liveCheck 3 3 counts13 limits13 positive_13 eq_refl). Qed.
Theorem code_13 : Code 3 3 counts13 limits13 widths13 codes13.
Proof. exact (codeCheck 3 3 counts13 limits13 widths13 codes13 fits_13 eq_refl eq_refl). Qed.
Theorem word_13 : 3<power 3 /\ 2<=limits13 1 /\ Head widths13 1 3=codes13 1 /\ Tail widths13 1 3=1 /\ (forall j,j<3 -> (Head widths13 j 3=codes13 j <-> 1=j)) /\ (forall y,y<counts13 1 -> Head widths13 1 (Word widths13 codes13 1 y)=codes13 1).
Proof. exact (packetCheck 3 3 counts13 limits13 widths13 codes13 1 1 3 2 code_13 eq_refl eq_refl eq_refl eq_refl). Qed.
Definition counts14 (i : nat) := nth i [11;3;4] 0.
Definition limits14 (i : nat) := nth i [2;3;1] 0.
Theorem positive_14 : Positive 3 counts14.
Proof. exact (positiveCheck counts14 3 eq_refl). Qed.
Theorem bill_14 : Bill 3 8 counts14 limits14=224 /\ Cutoff 3 counts14 limits14=6.
Proof. exact (billCheck 3 8 counts14 limits14 224 6 eq_refl eq_refl). Qed.
Theorem lower_14 : Pay 3 6 counts14 limits14.
Proof. exact (minCheck 3 5 counts14 limits14 positive_14 eq_refl eq_refl). Qed.
Definition widths14 (i : nat) := nth i [6;5;7] 0.
Definition codes14 (i : nat) := nth i [2;6;0] 0.
Theorem fits_14 : Possible 3 8 counts14 limits14.
Proof. exact (liveCheck 3 8 counts14 limits14 positive_14 eq_refl). Qed.
Theorem code_14 : Code 3 8 counts14 limits14 widths14 codes14.
Proof. exact (codeCheck 3 8 counts14 limits14 widths14 codes14 fits_14 eq_refl eq_refl). Qed.
Theorem word_14 : 193<power 8 /\ 3<=limits14 1 /\ Head widths14 1 193=codes14 1 /\ Tail widths14 1 193=1 /\ (forall j,j<3 -> (Head widths14 j 193=codes14 j <-> 1=j)) /\ (forall y,y<counts14 1 -> Head widths14 1 (Word widths14 codes14 1 y)=codes14 1).
Proof. exact (packetCheck 3 8 counts14 limits14 widths14 codes14 1 1 193 3 code_14 eq_refl eq_refl eq_refl eq_refl). Qed.
