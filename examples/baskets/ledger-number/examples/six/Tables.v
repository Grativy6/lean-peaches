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
Theorem total_0 : forall f,SameTotal 5 oldRow0 newRow0 3 f <-> Amount 5 f=6.
Proof. exact (modeCheck 5 oldRow0 newRow0 4 2 6 eq_refl eq_refl). Qed.
Theorem group_0 : Count room0 3=10 /\ 10>0 /\ Taggable room0 3 4 /\ (4=0 \/ ~ Taggable room0 3 (4-1)).
Proof. exact (countCheck room0 3 10 4 eq_refl eq_refl eq_refl eq_refl). Qed.
Definition trades0 : Row := [2;0;0;0;0].
Definition stays0 (i : nat) := nth i [1;2;2;0;1] 0.
Definition single0 (i : nat) := nth i [2;0;3;2;4] 0.
Definition twice0 (i : nat) := nth i [0;4;0;1;0;1] 0.
Theorem page_0 : 9<Count room0 3 /\ page (Catalog room0 3) 9=trades0 /\ Admits room0 3 trades0 /\ Matches 5 twice0 (Named 5 oldRow0 newRow0 trades0) /\ SameTotal 5 oldRow0 newRow0 3 (Named 5 oldRow0 newRow0 trades0).
Proof. exact (chosenCheck 5 oldRow0 newRow0 room0 3 9 trades0 twice0 fit_0 eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem ledger_0 : Ledger 5 oldRow0 newRow0 stays0 single0 twice0 /\ Amount 5 twice0=6 /\ Occurs 5 oldRow0 newRow0 6.
Proof. exact (claimCheck 5 oldRow0 newRow0 stays0 single0 twice0 6 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
