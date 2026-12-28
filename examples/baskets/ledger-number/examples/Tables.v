From Stdlib Require Import Arith Bool Lia List.
Import ListNotations.
Require Import RunNames LineItems TwoMore LedgerNumber.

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
    TwoMore.Fits n a b.
Proof.
  split;[exact w|]. intros i hi. unfold leN in hi. split;apply Nat.leb_le.
  - apply (proj1 (allTests_iff _ _) left). lia.
  - apply (proj1 (allTests_iff _ _) right). lia.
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

Theorem sourceCheck n a b r l u
    (h:stock n a b=r) (lo:Low n a b=l) (hi:High n a b=u) :
    stock n a b=r /\ Low n a b=l /\ High n a b=u.
Proof. exact (conj h (conj lo hi)). Qed.

Theorem modeCheck n a b l j k
    (base:Low n a b=l) (got:l+j=k) :
    forall f,SameTotal n a b (S j) f <-> Amount n f=k.
Proof.
  intro f. unfold SameTotal,either,someN,both,eqN,addN,zero,successor.
  split;[intros [e|[i [y h]]];lia|]. intro g. right. exists j. lia.
Qed.

Theorem countCheck r q n b
    (eq:Count r q=n) (pos:(0<?n)=true) (fits:(n<=?power b)=true)
    (tight:((b=?0)||(power (b-1)<?n))=true) :
    Count r q=n /\ n>0 /\ Taggable r q b /\ (b=0 \/ ~Taggable r q (b-1)).
Proof.
  apply Nat.ltb_lt in pos. apply Nat.leb_le in fits.
  rewrite Bool.orb_true_iff,Nat.eqb_eq,Nat.ltb_lt in tight.
  split;[exact eq|]. split;[exact pos|]. split.
  - apply (proj2 (tags_law _ _ _)). rewrite eq. exact fits.
  - destruct tight as [h|h];[left;exact h|]. right. intro g.
    apply (proj1 (tags_law _ _ _)) in g. unfold leN in g. lia.
Qed.

Theorem chosenCheck n a b r q i e d
    (fit:TwoMore.Fits n a b) (source:stock n a b=r)
    (ix:(i<?Count r q)=true) (p:page (Catalog r q) i=e)
    (v:allTests (S n) (fun j => sameN (d j) (Named n a b e j))=true) :
    i<Count r q /\ page (Catalog r q) i=e /\ Admits r q e /\
    Matches n d (Named n a b e) /\ SameTotal n a b q (Named n a b e).
Proof.
  apply Nat.ltb_lt in ix. pose proof (page_law r q i ix) as t. rewrite p in t.
  split;[exact ix|]. split;[exact p|]. split;[exact t|]. split.
  - intros j hi. apply Nat.eqb_eq. apply (proj1 (allTests_iff _ _) v).
    unfold leN in hi. lia.
  - assert (m:mem e (Catalog (stock n a b) q)).
    { rewrite source. apply (proj2 (listing_law _ _ _)). exact t. }
    exact (proj2 (witness_law n a b q e fit m)).
Qed.

Theorem excludeCheck n a b k
    (bad:((Low n a b<=?k)&&(k<=?High n a b))=false) :
    ~ Occurs n a b k.
Proof.
  intro h. pose proof (proj2 (proj1 (TwoMore.range_law _ _ _ _) h)) as r.
  rewrite Bool.andb_false_iff,!Nat.leb_gt in bad. unfold both,leN in r. lia.
Qed.

Theorem outsideCheck r q i (bad:(i<?Count r q)=false) :
    ~(i<Count r q).
Proof. apply Nat.ltb_ge in bad. lia. Qed.

Theorem seventeenCheck :
    Whole (fill 17)=2584 /\ Slice (fill 17) 5=792 /\
    Taggable (fill 17) 0 12 /\ ~ Taggable (fill 17) 0 11 /\
    Taggable (fill 17) 6 10 /\ ~ Taggable (fill 17) 6 9.
Proof.
  assert (a:Count (fill 17) 0=2584).
  { pose proof (proj2 (singleton_law 17 0)) as h. unfold eqN in h. rewrite h. vm_compute. reflexivity. }
  assert (b:Count (fill 17) 6=792).
  { pose proof (proj2 (singleton_law 17 6)) as h. unfold eqN in h. rewrite h. vm_compute. reflexivity. }
  split;[exact a|]. split;[exact b|]. split.
  - apply (proj2 (tags_law _ _ _)). rewrite a. apply Nat.leb_le. vm_compute. reflexivity.
  - split.
    + intro h. apply (proj1 (tags_law _ _ _)) in h. rewrite a in h. apply Nat.leb_le in h. vm_compute in h. discriminate.
    + split.
      * apply (proj2 (tags_law _ _ _)). rewrite b. apply Nat.leb_le. vm_compute. reflexivity.
      * intro h. apply (proj1 (tags_law _ _ _)) in h. rewrite b in h. apply Nat.leb_le in h. vm_compute in h. discriminate.
Qed.
Definition oldRow0 (i : nat) := nth i [7;2;6;2;6] 0.
Definition newRow0 (i : nat) := nth i [1;4;6;3;4;4;1] 0.
Definition room0 : Row := [4;2;3;2;4].
Theorem fit_0 : TwoMore.Fits 5 oldRow0 newRow0.
Proof. exact (fitCheck 5 oldRow0 newRow0 eq_refl eq_refl eq_refl). Qed.
Theorem input_0 : stock 5 oldRow0 newRow0=room0 /\ Low 5 oldRow0 newRow0=4 /\ High 5 oldRow0 newRow0=8.
Proof. exact (sourceCheck 5 oldRow0 newRow0 room0 4 8 eq_refl eq_refl eq_refl). Qed.
Theorem full_0 : Count room0 0=35 /\ 35>0 /\ Taggable room0 0 6 /\ (6=0 \/ ~ Taggable room0 0 (6-1)).
Proof. exact (countCheck room0 0 35 6 eq_refl eq_refl eq_refl eq_refl). Qed.
Definition trades0 : Row := [2;0;0;0;0].
Definition stays0 (i : nat) := nth i [1;2;2;0;1] 0.
Definition single0 (i : nat) := nth i [2;0;3;2;4] 0.
Definition twice0 (i : nat) := nth i [0;4;0;1;0;1] 0.
Theorem page_0 : 29<Count room0 0 /\ page (Catalog room0 0) 29=trades0 /\ Admits room0 0 trades0 /\ Matches 5 twice0 (Named 5 oldRow0 newRow0 trades0) /\ SameTotal 5 oldRow0 newRow0 0 (Named 5 oldRow0 newRow0 trades0).
Proof. exact (chosenCheck 5 oldRow0 newRow0 room0 0 29 trades0 twice0 fit_0 eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem ledger_0 : Ledger 5 oldRow0 newRow0 stays0 single0 twice0 /\ Amount 5 twice0=6 /\ Occurs 5 oldRow0 newRow0 6.
Proof. exact (claimCheck 5 oldRow0 newRow0 stays0 single0 twice0 6 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Definition oldRow1 (i : nat) := nth i [7;2;6;2;6] 0.
Definition newRow1 (i : nat) := nth i [1;4;6;3;4;4;1] 0.
Definition room1 : Row := [4;2;3;2;4].
Theorem fit_1 : TwoMore.Fits 5 oldRow1 newRow1.
Proof. exact (fitCheck 5 oldRow1 newRow1 eq_refl eq_refl eq_refl). Qed.
Theorem input_1 : stock 5 oldRow1 newRow1=room1 /\ Low 5 oldRow1 newRow1=4 /\ High 5 oldRow1 newRow1=8.
Proof. exact (sourceCheck 5 oldRow1 newRow1 room1 4 8 eq_refl eq_refl eq_refl). Qed.
Theorem full_1 : Count room1 0=35 /\ 35>0 /\ Taggable room1 0 6 /\ (6=0 \/ ~ Taggable room1 0 (6-1)).
Proof. exact (countCheck room1 0 35 6 eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem total_1 : forall f,SameTotal 5 oldRow1 newRow1 3 f <-> Amount 5 f=6.
Proof. exact (modeCheck 5 oldRow1 newRow1 4 2 6 eq_refl eq_refl). Qed.
Theorem group_1 : Count room1 3=10 /\ 10>0 /\ Taggable room1 3 4 /\ (4=0 \/ ~ Taggable room1 3 (4-1)).
Proof. exact (countCheck room1 3 10 4 eq_refl eq_refl eq_refl eq_refl). Qed.
Definition trades1 : Row := [2;0;0;0;0].
Definition stays1 (i : nat) := nth i [1;2;2;0;1] 0.
Definition single1 (i : nat) := nth i [2;0;3;2;4] 0.
Definition twice1 (i : nat) := nth i [0;4;0;1;0;1] 0.
Theorem page_1 : 9<Count room1 3 /\ page (Catalog room1 3) 9=trades1 /\ Admits room1 3 trades1 /\ Matches 5 twice1 (Named 5 oldRow1 newRow1 trades1) /\ SameTotal 5 oldRow1 newRow1 3 (Named 5 oldRow1 newRow1 trades1).
Proof. exact (chosenCheck 5 oldRow1 newRow1 room1 3 9 trades1 twice1 fit_1 eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem ledger_1 : Ledger 5 oldRow1 newRow1 stays1 single1 twice1 /\ Amount 5 twice1=6 /\ Occurs 5 oldRow1 newRow1 6.
Proof. exact (claimCheck 5 oldRow1 newRow1 stays1 single1 twice1 6 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Definition oldRow2 (i : nat) := nth i [2;1;2] 0.
Definition newRow2 (i : nat) := nth i [0;2;1;2;0] 0.
Definition room2 : Row := [2;1;2].
Theorem fit_2 : TwoMore.Fits 3 oldRow2 newRow2.
Proof. exact (fitCheck 3 oldRow2 newRow2 eq_refl eq_refl eq_refl). Qed.
Theorem input_2 : stock 3 oldRow2 newRow2=room2 /\ Low 3 oldRow2 newRow2=0 /\ High 3 oldRow2 newRow2=1.
Proof. exact (sourceCheck 3 oldRow2 newRow2 room2 0 1 eq_refl eq_refl eq_refl). Qed.
Theorem full_2 : Count room2 0=3 /\ 3>0 /\ Taggable room2 0 2 /\ (2=0 \/ ~ Taggable room2 0 (2-1)).
Proof. exact (countCheck room2 0 3 2 eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem total_2 : forall f,SameTotal 3 oldRow2 newRow2 2 f <-> Amount 3 f=1.
Proof. exact (modeCheck 3 oldRow2 newRow2 0 1 1 eq_refl eq_refl). Qed.
Theorem group_2 : Count room2 2=2 /\ 2>0 /\ Taggable room2 2 1 /\ (1=0 \/ ~ Taggable room2 2 (1-1)).
Proof. exact (countCheck room2 2 2 1 eq_refl eq_refl eq_refl eq_refl). Qed.
Definition trades2 : Row := [1;0;0].
Definition stays2 (i : nat) := nth i [0;1;0] 0.
Definition single2 (i : nat) := nth i [1;0;2] 0.
Definition twice2 (i : nat) := nth i [0;1;0;0] 0.
Theorem page_2 : 1<Count room2 2 /\ page (Catalog room2 2) 1=trades2 /\ Admits room2 2 trades2 /\ Matches 3 twice2 (Named 3 oldRow2 newRow2 trades2) /\ SameTotal 3 oldRow2 newRow2 2 (Named 3 oldRow2 newRow2 trades2).
Proof. exact (chosenCheck 3 oldRow2 newRow2 room2 2 1 trades2 twice2 fit_2 eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem ledger_2 : Ledger 3 oldRow2 newRow2 stays2 single2 twice2 /\ Amount 3 twice2=1 /\ Occurs 3 oldRow2 newRow2 1.
Proof. exact (claimCheck 3 oldRow2 newRow2 stays2 single2 twice2 1 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Definition oldRow3 (i : nat) := nth i [2;1;2] 0.
Definition newRow3 (i : nat) := nth i [0;2;1;2;0] 0.
Definition room3 : Row := [2;1;2].
Theorem fit_3 : TwoMore.Fits 3 oldRow3 newRow3.
Proof. exact (fitCheck 3 oldRow3 newRow3 eq_refl eq_refl eq_refl). Qed.
Theorem input_3 : stock 3 oldRow3 newRow3=room3 /\ Low 3 oldRow3 newRow3=0 /\ High 3 oldRow3 newRow3=1.
Proof. exact (sourceCheck 3 oldRow3 newRow3 room3 0 1 eq_refl eq_refl eq_refl). Qed.
Theorem full_3 : Count room3 0=3 /\ 3>0 /\ Taggable room3 0 2 /\ (2=0 \/ ~ Taggable room3 0 (2-1)).
Proof. exact (countCheck room3 0 3 2 eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem total_3 : forall f,SameTotal 3 oldRow3 newRow3 1 f <-> Amount 3 f=0.
Proof. exact (modeCheck 3 oldRow3 newRow3 0 0 0 eq_refl eq_refl). Qed.
Theorem group_3 : Count room3 1=1 /\ 1>0 /\ Taggable room3 1 0 /\ (0=0 \/ ~ Taggable room3 1 (0-1)).
Proof. exact (countCheck room3 1 1 0 eq_refl eq_refl eq_refl eq_refl). Qed.
Definition trades3 : Row := [0;0;0].
Definition stays3 (i : nat) := nth i [0;0;0] 0.
Definition single3 (i : nat) := nth i [2;1;2] 0.
Definition twice3 (i : nat) := nth i [0;0;0;0] 0.
Theorem page_3 : 0<Count room3 1 /\ page (Catalog room3 1) 0=trades3 /\ Admits room3 1 trades3 /\ Matches 3 twice3 (Named 3 oldRow3 newRow3 trades3) /\ SameTotal 3 oldRow3 newRow3 1 (Named 3 oldRow3 newRow3 trades3).
Proof. exact (chosenCheck 3 oldRow3 newRow3 room3 1 0 trades3 twice3 fit_3 eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem ledger_3 : Ledger 3 oldRow3 newRow3 stays3 single3 twice3 /\ Amount 3 twice3=0 /\ Occurs 3 oldRow3 newRow3 0.
Proof. exact (claimCheck 3 oldRow3 newRow3 stays3 single3 twice3 0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Definition oldRow4 (i : nat) := nth i [2;1;2] 0.
Definition newRow4 (i : nat) := nth i [0;2;1;2;0] 0.
Definition room4 : Row := [2;1;2].
Theorem fit_4 : TwoMore.Fits 3 oldRow4 newRow4.
Proof. exact (fitCheck 3 oldRow4 newRow4 eq_refl eq_refl eq_refl). Qed.
Theorem input_4 : stock 3 oldRow4 newRow4=room4 /\ Low 3 oldRow4 newRow4=0 /\ High 3 oldRow4 newRow4=1.
Proof. exact (sourceCheck 3 oldRow4 newRow4 room4 0 1 eq_refl eq_refl eq_refl). Qed.
Theorem full_4 : Count room4 0=3 /\ 3>0 /\ Taggable room4 0 2 /\ (2=0 \/ ~ Taggable room4 0 (2-1)).
Proof. exact (countCheck room4 0 3 2 eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem empty_4 : ~ Occurs 3 oldRow4 newRow4 2.
Proof. exact (excludeCheck 3 oldRow4 newRow4 2 eq_refl). Qed.
Definition oldRow5 (i : nat) := nth i [2;1;2] 0.
Definition newRow5 (i : nat) := nth i [0;2;1;2;0] 0.
Definition room5 : Row := [2;1;2].
Theorem fit_5 : TwoMore.Fits 3 oldRow5 newRow5.
Proof. exact (fitCheck 3 oldRow5 newRow5 eq_refl eq_refl eq_refl). Qed.
Theorem input_5 : stock 3 oldRow5 newRow5=room5 /\ Low 3 oldRow5 newRow5=0 /\ High 3 oldRow5 newRow5=1.
Proof. exact (sourceCheck 3 oldRow5 newRow5 room5 0 1 eq_refl eq_refl eq_refl). Qed.
Theorem full_5 : Count room5 0=3 /\ 3>0 /\ Taggable room5 0 2 /\ (2=0 \/ ~ Taggable room5 0 (2-1)).
Proof. exact (countCheck room5 0 3 2 eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem total_5 : forall f,SameTotal 3 oldRow5 newRow5 2 f <-> Amount 3 f=1.
Proof. exact (modeCheck 3 oldRow5 newRow5 0 1 1 eq_refl eq_refl). Qed.
Theorem group_5 : Count room5 2=2 /\ 2>0 /\ Taggable room5 2 1 /\ (1=0 \/ ~ Taggable room5 2 (1-1)).
Proof. exact (countCheck room5 2 2 1 eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem outside_5 : ~ (2<Count room5 2).
Proof. exact (outsideCheck room5 2 2 eq_refl). Qed.
Definition oldRow6 (i : nat) := nth i [1;1;1;1;1] 0.
Definition newRow6 (i : nat) := nth i [0;1;1;1;1;1;0] 0.
Definition room6 : Row := [1;1;1;1;1].
Theorem fit_6 : TwoMore.Fits 5 oldRow6 newRow6.
Proof. exact (fitCheck 5 oldRow6 newRow6 eq_refl eq_refl eq_refl). Qed.
Theorem input_6 : stock 5 oldRow6 newRow6=room6 /\ Low 5 oldRow6 newRow6=0 /\ High 5 oldRow6 newRow6=2.
Proof. exact (sourceCheck 5 oldRow6 newRow6 room6 0 2 eq_refl eq_refl eq_refl). Qed.
Theorem full_6 : Count room6 0=8 /\ 8>0 /\ Taggable room6 0 3 /\ (3=0 \/ ~ Taggable room6 0 (3-1)).
Proof. exact (countCheck room6 0 8 3 eq_refl eq_refl eq_refl eq_refl). Qed.
Definition trades6 : Row := [1;0;0;0;0].
Definition stays6 (i : nat) := nth i [0;1;0;0;0] 0.
Definition single6 (i : nat) := nth i [0;0;1;1;1] 0.
Definition twice6 (i : nat) := nth i [0;1;0;0;0;0] 0.
Theorem page_6 : 5<Count room6 0 /\ page (Catalog room6 0) 5=trades6 /\ Admits room6 0 trades6 /\ Matches 5 twice6 (Named 5 oldRow6 newRow6 trades6) /\ SameTotal 5 oldRow6 newRow6 0 (Named 5 oldRow6 newRow6 trades6).
Proof. exact (chosenCheck 5 oldRow6 newRow6 room6 0 5 trades6 twice6 fit_6 eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem ledger_6 : Ledger 5 oldRow6 newRow6 stays6 single6 twice6 /\ Amount 5 twice6=1 /\ Occurs 5 oldRow6 newRow6 1.
Proof. exact (claimCheck 5 oldRow6 newRow6 stays6 single6 twice6 1 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Definition oldRow7 (i : nat) := nth i [1] 0.
Definition newRow7 (i : nat) := nth i [0;0;1] 0.
Definition room7 : Row := [0].
Theorem fit_7 : TwoMore.Fits 1 oldRow7 newRow7.
Proof. exact (fitCheck 1 oldRow7 newRow7 eq_refl eq_refl eq_refl). Qed.
Theorem input_7 : stock 1 oldRow7 newRow7=room7 /\ Low 1 oldRow7 newRow7=1 /\ High 1 oldRow7 newRow7=1.
Proof. exact (sourceCheck 1 oldRow7 newRow7 room7 1 1 eq_refl eq_refl eq_refl). Qed.
Theorem full_7 : Count room7 0=1 /\ 1>0 /\ Taggable room7 0 0 /\ (0=0 \/ ~ Taggable room7 0 (0-1)).
Proof. exact (countCheck room7 0 1 0 eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem empty_7 : ~ Occurs 1 oldRow7 newRow7 0.
Proof. exact (excludeCheck 1 oldRow7 newRow7 0 eq_refl). Qed.
Definition oldRow8 (i : nat) := nth i [0] 0.
Definition newRow8 (i : nat) := nth i [0;0;0] 0.
Definition room8 : Row := [0].
Theorem fit_8 : TwoMore.Fits 1 oldRow8 newRow8.
Proof. exact (fitCheck 1 oldRow8 newRow8 eq_refl eq_refl eq_refl). Qed.
Theorem input_8 : stock 1 oldRow8 newRow8=room8 /\ Low 1 oldRow8 newRow8=0 /\ High 1 oldRow8 newRow8=0.
Proof. exact (sourceCheck 1 oldRow8 newRow8 room8 0 0 eq_refl eq_refl eq_refl). Qed.
Theorem full_8 : Count room8 0=1 /\ 1>0 /\ Taggable room8 0 0 /\ (0=0 \/ ~ Taggable room8 0 (0-1)).
Proof. exact (countCheck room8 0 1 0 eq_refl eq_refl eq_refl eq_refl). Qed.
Definition trades8 : Row := [0].
Definition stays8 (i : nat) := nth i [0] 0.
Definition single8 (i : nat) := nth i [0] 0.
Definition twice8 (i : nat) := nth i [0;0] 0.
Theorem page_8 : 0<Count room8 0 /\ page (Catalog room8 0) 0=trades8 /\ Admits room8 0 trades8 /\ Matches 1 twice8 (Named 1 oldRow8 newRow8 trades8) /\ SameTotal 1 oldRow8 newRow8 0 (Named 1 oldRow8 newRow8 trades8).
Proof. exact (chosenCheck 1 oldRow8 newRow8 room8 0 0 trades8 twice8 fit_8 eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem ledger_8 : Ledger 1 oldRow8 newRow8 stays8 single8 twice8 /\ Amount 1 twice8=0 /\ Occurs 1 oldRow8 newRow8 0.
Proof. exact (claimCheck 1 oldRow8 newRow8 stays8 single8 twice8 0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Definition oldRow9 (i : nat) := nth i [2;2] 0.
Definition newRow9 (i : nat) := nth i [0;2;2;0] 0.
Definition room9 : Row := [2;2].
Theorem fit_9 : TwoMore.Fits 2 oldRow9 newRow9.
Proof. exact (fitCheck 2 oldRow9 newRow9 eq_refl eq_refl eq_refl). Qed.
Theorem input_9 : stock 2 oldRow9 newRow9=room9 /\ Low 2 oldRow9 newRow9=0 /\ High 2 oldRow9 newRow9=2.
Proof. exact (sourceCheck 2 oldRow9 newRow9 room9 0 2 eq_refl eq_refl eq_refl). Qed.
Theorem full_9 : Count room9 0=3 /\ 3>0 /\ Taggable room9 0 2 /\ (2=0 \/ ~ Taggable room9 0 (2-1)).
Proof. exact (countCheck room9 0 3 2 eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem total_9 : forall f,SameTotal 2 oldRow9 newRow9 3 f <-> Amount 2 f=2.
Proof. exact (modeCheck 2 oldRow9 newRow9 0 2 2 eq_refl eq_refl). Qed.
Theorem group_9 : Count room9 3=1 /\ 1>0 /\ Taggable room9 3 0 /\ (0=0 \/ ~ Taggable room9 3 (0-1)).
Proof. exact (countCheck room9 3 1 0 eq_refl eq_refl eq_refl eq_refl). Qed.
Definition trades9 : Row := [2;0].
Definition stays9 (i : nat) := nth i [0;2] 0.
Definition single9 (i : nat) := nth i [0;0] 0.
Definition twice9 (i : nat) := nth i [0;2;0] 0.
Theorem page_9 : 0<Count room9 3 /\ page (Catalog room9 3) 0=trades9 /\ Admits room9 3 trades9 /\ Matches 2 twice9 (Named 2 oldRow9 newRow9 trades9) /\ SameTotal 2 oldRow9 newRow9 3 (Named 2 oldRow9 newRow9 trades9).
Proof. exact (chosenCheck 2 oldRow9 newRow9 room9 3 0 trades9 twice9 fit_9 eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem ledger_9 : Ledger 2 oldRow9 newRow9 stays9 single9 twice9 /\ Amount 2 twice9=2 /\ Occurs 2 oldRow9 newRow9 2.
Proof. exact (claimCheck 2 oldRow9 newRow9 stays9 single9 twice9 2 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Definition oldRow10 (i : nat) := nth i [1;0;1] 0.
Definition newRow10 (i : nat) := nth i [0;1;0;1;0] 0.
Definition room10 : Row := [1;0;1].
Theorem fit_10 : TwoMore.Fits 3 oldRow10 newRow10.
Proof. exact (fitCheck 3 oldRow10 newRow10 eq_refl eq_refl eq_refl). Qed.
Theorem input_10 : stock 3 oldRow10 newRow10=room10 /\ Low 3 oldRow10 newRow10=0 /\ High 3 oldRow10 newRow10=0.
Proof. exact (sourceCheck 3 oldRow10 newRow10 room10 0 0 eq_refl eq_refl eq_refl). Qed.
Theorem full_10 : Count room10 0=1 /\ 1>0 /\ Taggable room10 0 0 /\ (0=0 \/ ~ Taggable room10 0 (0-1)).
Proof. exact (countCheck room10 0 1 0 eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem outside_10 : ~ (1<Count room10 0).
Proof. exact (outsideCheck room10 0 1 eq_refl). Qed.
