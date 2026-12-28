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
