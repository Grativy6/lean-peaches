From Stdlib Require Import ZArith Lia.
Require Import OldFineGrid OldLens OldOrders OldReports.
Open Scope Z_scope.

Definition lost (p:Plan) (i:Z) := if p i then 0 else 1.
Definition fee (p:Plan) (i j:Z) := lost p i+lost p j.
Definition total (p:Plan) :=
  fee p 1688103492 (-173230345) +
  fee p 1688120942 (-173223200) +
  fee p 1688163849 (-173205632) +
  fee p 1688170209 (-173203028) +
  fee p 1688179031 (-173199416) +
  fee p 1689405784 (-172697444) +
  fee p 1690054737 (-172432140).
Definition Covered (p:Plan) :=
  1 <= fee p 1688103492 (-173230345) /\
  1 <= fee p 1688120942 (-173223200) /\
  1 <= fee p 1688163849 (-173205632) /\
  1 <= fee p 1688170209 (-173203028) /\
  1 <= fee p 1688179031 (-173199416) /\
  1 <= fee p 1689405784 (-172697444) /\
  1 <= fee p 1690054737 (-172432140).
Definition KeepFive (p:Plan) :=
  lost p (-173230345) = 0 /\
  lost p (1688163849) = 0 /\
  lost p (1688170209) = 0 /\
  lost p (1688179031) = 0 /\
  lost p (1690054737) = 0.
Definition Best (p:Plan) :=
  lost p (1688103492) = 1 /\
  lost p (-173205632) = 1 /\
  lost p (-173203028) = 1 /\
  lost p (-173199416) = 1 /\
  lost p (-172432140) = 1 /\
  fee p 1688120942 (-173223200) = 1 /\
  fee p 1689405784 (-172697444) = 1.

Theorem local_law (p:Plan) (i j:Z) :
  1<=fee p i j <-> (p i=true -> p j=true -> False).
Proof. unfold fee,lost. destruct (p i),(p j);simpl; intuition (lia || discriminate). Qed.

Theorem all_law (p:Plan) : Clean p <-> Covered p.
Proof.
 unfold Covered. rewrite !local_law. split.
 - intro h. repeat apply conj;apply h;unfold Conflict;lia.
 - intros [a [b [c [d [e [f g]]]]]] i j clash.
   unfold Conflict in clash. destruct clash as [[X Y]|[[X Y]|[[X Y]|[[X Y]|[[X Y]|[[X Y]|[X Y]]]]]]];subst;assumption.
Qed.

Theorem seven_law (p:Plan) (h:OneTrip p) : 7<=total p.
Proof. apply trip_iff in h. apply all_law in h. unfold Covered in h. unfold total. lia. Qed.

Theorem four_law (p:Plan) (k:KeepFive p) :
    (OneTrip p /\ total p = 7) <-> Best p.
Proof. rewrite trip_iff,all_law. unfold KeepFive in k. unfold Covered,Best,total,fee. lia. Qed.

Definition choose (a b:bool) (j:Z) :=
  if Z.eqb j (1688103492) then false else
  if Z.eqb j (-173205632) then false else
  if Z.eqb j (-173203028) then false else
  if Z.eqb j (-173199416) then false else
  if Z.eqb j (-172432140) then false else
  if Z.eqb j 1688120942 then a else if Z.eqb j (-173223200) then negb a else
  if Z.eqb j 1689405784 then b else if Z.eqb j (-172697444) then negb b else true.

Theorem choose_law (a b:bool) :
    KeepFive (choose a b) /\ OneTrip (choose a b) /\ total (choose a b)=7 /\
    choose a b 1688120942=a /\ choose a b 1689405784=b.
Proof. rewrite trip_iff,all_law. destruct a,b;unfold KeepFive,Covered;repeat split;vm_compute;discriminate || reflexivity. Qed.

Theorem digits_law (a b:bool) (n:nat) (h:(n<=6)%nat) (i:Z) :
    choose a b ((2*i+1)*10^Z.of_nat (6-n))=true.
Proof.
 assert (aux : forall t:Z, (t <> (1688103492) /\ t <> (-173205632) /\ t <> (-173203028) /\ t <> (-173199416) /\ t <> (-172432140) /\ t <> (1688120942) /\ t <> (-173223200) /\ t <> (1689405784) /\ t <> (-172697444)) -> choose a b t=true).
 { intros t h0. unfold choose. destruct (Z.eqb_spec t (1688103492));[exfalso;lia|].
  destruct (Z.eqb_spec t (-173205632));[exfalso;lia|].
  destruct (Z.eqb_spec t (-173203028));[exfalso;lia|].
  destruct (Z.eqb_spec t (-173199416));[exfalso;lia|].
  destruct (Z.eqb_spec t (-172432140));[exfalso;lia|].
  destruct (Z.eqb_spec t (1688120942));[exfalso;lia|].
  destruct (Z.eqb_spec t (-173223200));[exfalso;lia|].
  destruct (Z.eqb_spec t (1689405784));[exfalso;lia|].
  destruct (Z.eqb_spec t (-172697444));[exfalso;lia|]. reflexivity. }
 apply aux. destruct n as [|[|[|[|[|[|[|n]]]]]]];try lia;cbn [Nat.sub Z.of_nat Z.pow Pos.iter];lia.
Qed.

Theorem required_law (p:Plan) (d:forall i:Z,p (2*i+1)=true) : KeepFive p.
Proof.
 unfold KeepFive,lost.
 assert (h0 : p (-173230345)=true) by exact (d (-86615173)).
 assert (h1 : p (1688163849)=true) by exact (d (844081924)).
 assert (h2 : p (1688170209)=true) by exact (d (844085104)).
 assert (h3 : p (1688179031)=true) by exact (d (844089515)).
 assert (h4 : p (1690054737)=true) by exact (d (845027368)).
 rewrite h0,h1,h2,h3,h4. repeat split;reflexivity.
Qed.
