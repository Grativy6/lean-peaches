From Stdlib Require Import Arith Bool Lia List.
Import ListNotations.
Require Import RunNames LineItems PictureDay.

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

Theorem panelCheck n a b s y
    (h:allTests (S n) (fun i => sameN (a i) (s i+y i))=true)
    (first:b 0=s 0)
    (t:allTests n (fun i => sameN (b (S i)) (y i+s (S i)))=true)
    (last:b (S n)=y n) : Panel n a b s y.
Proof.
  split.
  - intros i hi. apply Nat.eqb_eq. apply (proj1 (allTests_iff _ _) h).
    unfold leN in hi. lia.
  - split;[exact first|]. split;[|exact last].
    intros i hi. apply Nat.eqb_eq. exact (proj1 (allTests_iff _ _) t i hi).
Qed.

Theorem forcedCheck n a b s y (h:Panel n a b s y) :
    forall u v,Panel n a b u v -> forall i,i<=n -> u i=s i /\ v i=y i.
Proof.
  intros u v g i hi. exact (unique_law _ _ _ _ _ _ _ i g h hi).
Qed.

Theorem randomCheck n a b d flag
    (r:allTests (S n) (fun i => sameN (d i) (RandomDrop n b i))=true)
    (f:allTests (S n) (fun i => sameN (S n * a i) (RandomDrop n b i))=flag) :
    (forall i,i<=n -> d i=RandomDrop n b i) /\ (Omit n a b <-> flag=true).
Proof.
  split.
  - intros i hi. apply Nat.eqb_eq. apply (proj1 (allTests_iff _ _) r). lia.
  - rewrite <- f,allTests_iff. split.
    + intros p i hi. apply Nat.eqb_eq. exact (p i (proj1 (Nat.lt_succ_r _ _) hi)).
    + intros p i hi. apply Nat.eqb_eq. apply p. unfold leN in hi. lia.
Qed.

Theorem spanCheck a b s y l u (h:Panel 2 a b s y)
    (lo:Spoke a b 0+Silent a b 2=l) (hi:l+(Silent a b 1+Spoke a b 1)=u) :
    forall k,Realizes a b k <-> l<=k /\ k<=u.
Proof.
  intro k. pose proof (necessary_law _ _ _ _ _ h) as f.
  pose proof (sharp_law a b k) as eq. unfold iffP in eq. rewrite eq.
  unfold Span,leN,addN,both,zero,one,two. rewrite lo,hi. split.
  - tauto.
  - intro p. split;assumption.
Qed.

Theorem totalCheck n a b x z
    (ha:accMass a (S n)=x) (hb:accMass b (S (S n))=z) (hne:sameN x z=false) :
    ~ Possible n a b /\ accMass a (S n)=x /\ accMass b (S (S n))=z.
Proof.
  split;[|split;assumption]. intro h. pose proof (proj1 (proj1 (compatibility_law _ _ _) h)) as t.
  unfold eqN,successor in t. apply Nat.eqb_neq in hne. congruence.
Qed.

Theorem belowCheck n a b i z (ok:(i<=?n)=true)
    (nz:(0<?z)=true) (w:accMass a i=accMass b (S i)+z) :
    ~ Possible n a b /\ accMass a i=accMass b (S i)+z /\ 0<z.
Proof.
  apply Nat.ltb_lt in nz. apply Nat.leb_le in ok. split;[|split;assumption].
  intro p. pose proof (proj1 (proj2 (proj1 (compatibility_law _ _ _) p) i ok)) as l.
  unfold leN,successor in l. lia.
Qed.

Theorem aboveCheck n a b i z (ok:(i<=?n)=true)
    (nz:(0<?z)=true) (w:accMass b (S i)=accMass a (S i)+z) :
    ~ Possible n a b /\ accMass b (S i)=accMass a (S i)+z /\ 0<z.
Proof.
  apply Nat.ltb_lt in nz. apply Nat.leb_le in ok. split;[|split;assumption].
  intro p. pose proof (proj2 (proj2 (proj1 (compatibility_law _ _ _) p) i ok)) as l.
  unfold leN,successor in l. lia.
Qed.
Definition oldRow0 (i : nat) := nth i [76;72;44] 0.
Definition newRow0 (i : nat) := nth i [55;63;45;29] 0.
Definition quiet0 (i : nat) := nth i [55;42;15] 0.
Definition said0 (i : nat) := nth i [21;30;29] 0.
Definition drops0 (i : nat) := nth i [228;216;132] 0.
Theorem panel_0 : Panel 2 oldRow0 newRow0 quiet0 said0.
Proof. exact (panelCheck 2 oldRow0 newRow0 quiet0 said0 eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem forced_0 : forall u v, Panel 2 oldRow0 newRow0 u v -> forall i,i<=2 -> u i=quiet0 i /\ v i=said0 i.
Proof. exact (forcedCheck 2 oldRow0 newRow0 quiet0 said0 panel_0). Qed.
Theorem random_0 : (forall i,i<=2 -> drops0 i=RandomDrop 2 newRow0 i) /\ (Omit 2 oldRow0 newRow0 <-> true=true).
Proof. exact (randomCheck 2 oldRow0 newRow0 drops0 true eq_refl eq_refl). Qed.
Theorem span_0 : forall k, Realizes oldRow0 newRow0 k <-> 36<=k /\ k<=108.
Proof. exact (spanCheck oldRow0 newRow0 quiet0 said0 36 108 panel_0 eq_refl eq_refl). Qed.
Definition oldRow1 (i : nat) := nth i [76;72;44] 0.
Definition newRow1 (i : nat) := nth i [76;36;36;44] 0.
Definition quiet1 (i : nat) := nth i [76;36;0] 0.
Definition said1 (i : nat) := nth i [0;36;44] 0.
Definition drops1 (i : nat) := nth i [264;144;168] 0.
Theorem panel_1 : Panel 2 oldRow1 newRow1 quiet1 said1.
Proof. exact (panelCheck 2 oldRow1 newRow1 quiet1 said1 eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem forced_1 : forall u v, Panel 2 oldRow1 newRow1 u v -> forall i,i<=2 -> u i=quiet1 i /\ v i=said1 i.
Proof. exact (forcedCheck 2 oldRow1 newRow1 quiet1 said1 panel_1). Qed.
Theorem random_1 : (forall i,i<=2 -> drops1 i=RandomDrop 2 newRow1 i) /\ (Omit 2 oldRow1 newRow1 <-> false=true).
Proof. exact (randomCheck 2 oldRow1 newRow1 drops1 false eq_refl eq_refl). Qed.
Theorem span_1 : forall k, Realizes oldRow1 newRow1 k <-> 0<=k /\ k<=72.
Proof. exact (spanCheck oldRow1 newRow1 quiet1 said1 0 72 panel_1 eq_refl eq_refl). Qed.
Definition oldRow2 (i : nat) := nth i [0;1;0] 0.
Definition newRow2 (i : nat) := nth i [0;0;1;0] 0.
Definition quiet2 (i : nat) := nth i [0;0;0] 0.
Definition said2 (i : nat) := nth i [0;1;0] 0.
Definition drops2 (i : nat) := nth i [0;2;1] 0.
Theorem panel_2 : Panel 2 oldRow2 newRow2 quiet2 said2.
Proof. exact (panelCheck 2 oldRow2 newRow2 quiet2 said2 eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem forced_2 : forall u v, Panel 2 oldRow2 newRow2 u v -> forall i,i<=2 -> u i=quiet2 i /\ v i=said2 i.
Proof. exact (forcedCheck 2 oldRow2 newRow2 quiet2 said2 panel_2). Qed.
Theorem random_2 : (forall i,i<=2 -> drops2 i=RandomDrop 2 newRow2 i) /\ (Omit 2 oldRow2 newRow2 <-> false=true).
Proof. exact (randomCheck 2 oldRow2 newRow2 drops2 false eq_refl eq_refl). Qed.
Theorem span_2 : forall k, Realizes oldRow2 newRow2 k <-> 0<=k /\ k<=1.
Proof. exact (spanCheck oldRow2 newRow2 quiet2 said2 0 1 panel_2 eq_refl eq_refl). Qed.
Definition oldRow3 (i : nat) := nth i [0;1;0] 0.
Definition newRow3 (i : nat) := nth i [0;1;0;0] 0.
Definition quiet3 (i : nat) := nth i [0;1;0] 0.
Definition said3 (i : nat) := nth i [0;0;0] 0.
Definition drops3 (i : nat) := nth i [1;2;0] 0.
Theorem panel_3 : Panel 2 oldRow3 newRow3 quiet3 said3.
Proof. exact (panelCheck 2 oldRow3 newRow3 quiet3 said3 eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem forced_3 : forall u v, Panel 2 oldRow3 newRow3 u v -> forall i,i<=2 -> u i=quiet3 i /\ v i=said3 i.
Proof. exact (forcedCheck 2 oldRow3 newRow3 quiet3 said3 panel_3). Qed.
Theorem random_3 : (forall i,i<=2 -> drops3 i=RandomDrop 2 newRow3 i) /\ (Omit 2 oldRow3 newRow3 <-> false=true).
Proof. exact (randomCheck 2 oldRow3 newRow3 drops3 false eq_refl eq_refl). Qed.
Theorem span_3 : forall k, Realizes oldRow3 newRow3 k <-> 0<=k /\ k<=1.
Proof. exact (spanCheck oldRow3 newRow3 quiet3 said3 0 1 panel_3 eq_refl eq_refl). Qed.
Definition oldRow4 (i : nat) := nth i [76;72;44] 0.
Definition newRow4 (i : nat) := nth i [77;35;36;44] 0.
Theorem failed_4 : ~ Possible 2 oldRow4 newRow4 /\ accMass newRow4 1=accMass oldRow4 1+1 /\ 0<1.
Proof. exact (aboveCheck 2 oldRow4 newRow4 0 1 eq_refl eq_refl eq_refl). Qed.
Definition oldRow5 (i : nat) := nth i [76;72;44] 0.
Definition newRow5 (i : nat) := nth i [55;20;88;29] 0.
Theorem failed_5 : ~ Possible 2 oldRow5 newRow5 /\ accMass oldRow5 1=accMass newRow5 2+1 /\ 0<1.
Proof. exact (belowCheck 2 oldRow5 newRow5 1 1 eq_refl eq_refl eq_refl). Qed.
Definition oldRow6 (i : nat) := nth i [76;72;44] 0.
Definition newRow6 (i : nat) := nth i [55;63;45;28] 0.
Theorem failed_6 : ~ Possible 2 oldRow6 newRow6 /\ accMass oldRow6 3=192 /\ accMass newRow6 4=191.
Proof. exact (totalCheck 2 oldRow6 newRow6 192 191 eq_refl eq_refl eq_refl). Qed.
Definition oldRow7 (i : nat) := nth i [0] 0.
Definition newRow7 (i : nat) := nth i [0;0] 0.
Definition quiet7 (i : nat) := nth i [0] 0.
Definition said7 (i : nat) := nth i [0] 0.
Definition drops7 (i : nat) := nth i [0] 0.
Theorem panel_7 : Panel 0 oldRow7 newRow7 quiet7 said7.
Proof. exact (panelCheck 0 oldRow7 newRow7 quiet7 said7 eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem forced_7 : forall u v, Panel 0 oldRow7 newRow7 u v -> forall i,i<=0 -> u i=quiet7 i /\ v i=said7 i.
Proof. exact (forcedCheck 0 oldRow7 newRow7 quiet7 said7 panel_7). Qed.
Theorem random_7 : (forall i,i<=0 -> drops7 i=RandomDrop 0 newRow7 i) /\ (Omit 0 oldRow7 newRow7 <-> true=true).
Proof. exact (randomCheck 0 oldRow7 newRow7 drops7 true eq_refl eq_refl). Qed.
Definition oldRow8 (i : nat) := nth i [13] 0.
Definition newRow8 (i : nat) := nth i [5;8] 0.
Definition quiet8 (i : nat) := nth i [5] 0.
Definition said8 (i : nat) := nth i [8] 0.
Definition drops8 (i : nat) := nth i [13] 0.
Theorem panel_8 : Panel 0 oldRow8 newRow8 quiet8 said8.
Proof. exact (panelCheck 0 oldRow8 newRow8 quiet8 said8 eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem forced_8 : forall u v, Panel 0 oldRow8 newRow8 u v -> forall i,i<=0 -> u i=quiet8 i /\ v i=said8 i.
Proof. exact (forcedCheck 0 oldRow8 newRow8 quiet8 said8 panel_8). Qed.
Theorem random_8 : (forall i,i<=0 -> drops8 i=RandomDrop 0 newRow8 i) /\ (Omit 0 oldRow8 newRow8 <-> true=true).
Proof. exact (randomCheck 0 oldRow8 newRow8 drops8 true eq_refl eq_refl). Qed.
Definition oldRow9 (i : nat) := nth i [0;0;3] 0.
Definition newRow9 (i : nat) := nth i [0;0;0;3] 0.
Definition quiet9 (i : nat) := nth i [0;0;0] 0.
Definition said9 (i : nat) := nth i [0;0;3] 0.
Definition drops9 (i : nat) := nth i [0;0;9] 0.
Theorem panel_9 : Panel 2 oldRow9 newRow9 quiet9 said9.
Proof. exact (panelCheck 2 oldRow9 newRow9 quiet9 said9 eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem forced_9 : forall u v, Panel 2 oldRow9 newRow9 u v -> forall i,i<=2 -> u i=quiet9 i /\ v i=said9 i.
Proof. exact (forcedCheck 2 oldRow9 newRow9 quiet9 said9 panel_9). Qed.
Theorem random_9 : (forall i,i<=2 -> drops9 i=RandomDrop 2 newRow9 i) /\ (Omit 2 oldRow9 newRow9 <-> true=true).
Proof. exact (randomCheck 2 oldRow9 newRow9 drops9 true eq_refl eq_refl). Qed.
Theorem span_9 : forall k, Realizes oldRow9 newRow9 k <-> 0<=k /\ k<=0.
Proof. exact (spanCheck oldRow9 newRow9 quiet9 said9 0 0 panel_9 eq_refl eq_refl). Qed.
Definition oldRow10 (i : nat) := nth i [4;0;0] 0.
Definition newRow10 (i : nat) := nth i [4;0;0;0] 0.
Definition quiet10 (i : nat) := nth i [4;0;0] 0.
Definition said10 (i : nat) := nth i [0;0;0] 0.
Definition drops10 (i : nat) := nth i [12;0;0] 0.
Theorem panel_10 : Panel 2 oldRow10 newRow10 quiet10 said10.
Proof. exact (panelCheck 2 oldRow10 newRow10 quiet10 said10 eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem forced_10 : forall u v, Panel 2 oldRow10 newRow10 u v -> forall i,i<=2 -> u i=quiet10 i /\ v i=said10 i.
Proof. exact (forcedCheck 2 oldRow10 newRow10 quiet10 said10 panel_10). Qed.
Theorem random_10 : (forall i,i<=2 -> drops10 i=RandomDrop 2 newRow10 i) /\ (Omit 2 oldRow10 newRow10 <-> true=true).
Proof. exact (randomCheck 2 oldRow10 newRow10 drops10 true eq_refl eq_refl). Qed.
Theorem span_10 : forall k, Realizes oldRow10 newRow10 k <-> 0<=k /\ k<=0.
Proof. exact (spanCheck oldRow10 newRow10 quiet10 said10 0 0 panel_10 eq_refl eq_refl). Qed.
Definition oldRow11 (i : nat) := nth i [2;1;3;2] 0.
Definition newRow11 (i : nat) := nth i [1;2;1;3;1] 0.
Definition quiet11 (i : nat) := nth i [1;1;1;1] 0.
Definition said11 (i : nat) := nth i [1;0;2;1] 0.
Definition drops11 (i : nat) := nth i [6;8;11;7] 0.
Theorem panel_11 : Panel 3 oldRow11 newRow11 quiet11 said11.
Proof. exact (panelCheck 3 oldRow11 newRow11 quiet11 said11 eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem forced_11 : forall u v, Panel 3 oldRow11 newRow11 u v -> forall i,i<=3 -> u i=quiet11 i /\ v i=said11 i.
Proof. exact (forcedCheck 3 oldRow11 newRow11 quiet11 said11 panel_11). Qed.
Theorem random_11 : (forall i,i<=3 -> drops11 i=RandomDrop 3 newRow11 i) /\ (Omit 3 oldRow11 newRow11 <-> false=true).
Proof. exact (randomCheck 3 oldRow11 newRow11 drops11 false eq_refl eq_refl). Qed.
Definition oldRow12 (i : nat) := nth i [0;4] 0.
Definition newRow12 (i : nat) := nth i [1;1;2] 0.
Theorem failed_12 : ~ Possible 1 oldRow12 newRow12 /\ accMass newRow12 1=accMass oldRow12 1+1 /\ 0<1.
Proof. exact (aboveCheck 1 oldRow12 newRow12 0 1 eq_refl eq_refl eq_refl). Qed.
Definition oldRow13 (i : nat) := nth i [9;1] 0.
Definition newRow13 (i : nat) := nth i [4;3;3] 0.
Theorem failed_13 : ~ Possible 1 oldRow13 newRow13 /\ accMass oldRow13 1=accMass newRow13 2+2 /\ 0<2.
Proof. exact (belowCheck 1 oldRow13 newRow13 1 2 eq_refl eq_refl eq_refl). Qed.
Definition oldRow14 (i : nat) := nth i [0;0;0;0;0;0;0;0;256] 0.
Definition newRow14 (i : nat) := nth i [0;0;0;0;0;0;0;0;0;256] 0.
Definition quiet14 (i : nat) := nth i [0;0;0;0;0;0;0;0;0] 0.
Definition said14 (i : nat) := nth i [0;0;0;0;0;0;0;0;256] 0.
Definition drops14 (i : nat) := nth i [0;0;0;0;0;0;0;0;2304] 0.
Theorem panel_14 : Panel 8 oldRow14 newRow14 quiet14 said14.
Proof. exact (panelCheck 8 oldRow14 newRow14 quiet14 said14 eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem forced_14 : forall u v, Panel 8 oldRow14 newRow14 u v -> forall i,i<=8 -> u i=quiet14 i /\ v i=said14 i.
Proof. exact (forcedCheck 8 oldRow14 newRow14 quiet14 said14 panel_14). Qed.
Theorem random_14 : (forall i,i<=8 -> drops14 i=RandomDrop 8 newRow14 i) /\ (Omit 8 oldRow14 newRow14 <-> true=true).
Proof. exact (randomCheck 8 oldRow14 newRow14 drops14 true eq_refl eq_refl). Qed.
