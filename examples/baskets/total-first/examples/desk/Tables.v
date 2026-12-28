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
