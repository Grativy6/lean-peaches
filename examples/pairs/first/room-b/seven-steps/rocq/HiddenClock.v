From Stdlib Require Import Arith Lia Bool.

Definition eqN (a b : nat) := a = b.
Definition neN (a b : nat) := a <> b.
Definition eqB (a b : bool) := a = b.
Definition iffP (a b : Prop) := a <-> b.
Definition implies (a b : Prop) := a -> b.
Definition both (a b : Prop) := a /\ b.
Definition allN (f : nat -> Prop) := forall i, f i.
Definition allB (f : bool -> Prop) := forall i, f i.
Definition someN (f : nat -> Prop) := exists i, f i.
Definition plusN (a b : nat) := a+b.
Definition timesN (a b : nat) := a*b.
Definition yesB := true.
Definition noB := false.
Definition evenStep (x y : nat) := x = 2*y.
Definition oddStep (p : bool) (x y : nat) :=
  x mod 2 = 1 /\ 3*x+1 = if p then 2*y else y.
Definition ran (p : bool) (n z : nat) :=
  exists a b c d e f, evenStep n a /\ evenStep a b /\ evenStep b c /\
    oddStep p c d /\ evenStep d e /\ evenStep e f /\ evenStep f z.
Definition decoded (p : bool) (n z : nat) :=
  (z mod 3 = 2 /\ p = false /\ n = 64*(z/3)+40) \/
  (z mod 3 = 1 /\ p = true /\ n = 128*(z/3)+40).

Definition OrdinaryLaw : Prop :=
allN (fun n => allN (fun z => iffP (ran noB n z)
  (someN (fun q => both (eqN n (plusN (timesN 64 q) 40)) (eqN z (plusN (timesN 3 q) 2))))))
.

Definition ShortcutLaw : Prop :=
allN (fun n => allN (fun z => iffP (ran yesB n z)
  (someN (fun q => both (eqN n (plusN (timesN 128 q) 40)) (eqN z (plusN (timesN 3 q) 1))))))
.

Definition RoundTripLaw : Prop :=
allB (fun p => allN (fun n => allN (fun z => iffP (ran p n z) (decoded p n z))))
.

Definition CommonLaw : Prop :=
allN (fun n => allN (fun z => implies (ran yesB n z)
  (both (ran noB n (timesN 2 z)) (neN z (timesN 2 z)))))
.

Definition FortyLaw : Prop :=
both (ran noB 40 2) (ran yesB 40 1)
.

Definition FinishLaw : Prop :=
allB (fun p => allN (fun n =>
  iffP (ran p n 137) (both (eqB p noB) (eqN n 2920))))
.

Lemma odd_form (c : nat) (h : c mod 2 = 1) : c=2*(c/2)+1.
Proof. pose proof (Nat.div_mod c 2 ltac:(lia)). lia. Qed.

Lemma mod_two (k : nat) : (2*k+1) mod 2 = 1.
Proof.
  symmetry. apply (Nat.mod_unique (2*k+1) 2 k 1); lia.
Qed.

Theorem ordinary_law : OrdinaryLaw.
Proof.
  unfold OrdinaryLaw,allN,iffP,someN,both,eqN,timesN,plusN,noB,ran,evenStep,oddStep.
  intros n z. split.
  - intros (a&b&c&d&e&f&u&v&w&[odd t]&h&i&j).
    pose proof (odd_form _ odd).
    pose proof (Nat.div_mod z 3 ltac:(lia)).
    pose proof (Nat.mod_upper_bound z 3 ltac:(lia)).
    exists (z/3). split; lia.
  - intros [q [a b]].
    exists (32*q+20),(16*q+10),(8*q+5),(8*z),(4*z),(2*z).
    repeat split; try lia. replace (8*q+5) with (2*(4*q+2)+1) by lia. apply mod_two.
Qed.

Theorem shortcut_law : ShortcutLaw.
Proof.
  unfold ShortcutLaw,allN,iffP,someN,both,eqN,timesN,plusN,yesB,ran,evenStep,oddStep.
  intros n z. split.
  - intros (a&b&c&d&e&f&u&v&w&[odd t]&h&i&j).
    pose proof (odd_form _ odd).
    pose proof (Nat.div_mod z 3 ltac:(lia)).
    pose proof (Nat.mod_upper_bound z 3 ltac:(lia)).
    exists (z/3). split; lia.
  - intros [q [a b]].
    exists (64*q+20),(32*q+10),(16*q+5),(8*z),(4*z),(2*z).
    repeat split; try lia. replace (16*q+5) with (2*(8*q+2)+1) by lia. apply mod_two.
Qed.

Theorem round_trip_law : RoundTripLaw.
Proof.
  intros p n z. unfold iffP.
  pose proof (Nat.div_mod z 3 ltac:(lia)).
  pose proof (Nat.mod_upper_bound z 3 ltac:(lia)).
  destruct p.
  - pose proof (shortcut_law n z) as Hs. unfold iffP,yesB in Hs. rewrite Hs.
    unfold decoded,someN,both,eqN,timesN,plusN.
    split.
    + intros [q [a b]]. right. repeat split; lia.
    + intros [[_ [bad _]]|[a [_ b]]]; [discriminate|]. exists (z/3). lia.
  - pose proof (ordinary_law n z) as Ho. unfold iffP,noB in Ho. rewrite Ho.
    unfold decoded,someN,both,eqN,timesN,plusN.
    split.
    + intros [q [a b]]. left. repeat split; lia.
    + intros [[a [_ b]]|[_ [bad _]]]; [|discriminate]. exists (z/3). lia.
Qed.

Theorem common_law : CommonLaw.
Proof.
  intros n z hit. destruct (proj1 (shortcut_law n z) hit) as [q [a b]].
  unfold eqN,plusN,timesN in a,b. split.
  - apply (proj2 (ordinary_law n _)). exists (2*q). unfold both,eqN,plusN,timesN. lia.
  - unfold neN,timesN. lia.
Qed.

Theorem forty_law : FortyLaw.
Proof.
  split.
  - apply (proj2 (ordinary_law 40 2)). exists 0. split; reflexivity.
  - apply (proj2 (shortcut_law 40 1)). exists 0. split; reflexivity.
Qed.

Theorem finish_law : FinishLaw.
Proof.
  intros p n. unfold iffP. rewrite (round_trip_law p n 137).
  unfold decoded, both, eqB, noB, eqN.
  change ((2=2 /\ p=false /\ n=2920) \/ (2=1 /\ p=true /\ n=128*(137/3)+40) <-> p=false /\ n=2920).
  intuition discriminate.
Qed.
