From Stdlib Require Import List ZArith Arith Bool Lia.
Require Import ResidueRow TurnsScreen LiftLabels LabelProgram AllExponents.
Import ListNotations.
Require Import CutoffSteps.
Local Open Scope Z_scope.

Definition prior : nat := Z.to_nat 11502.
Definition cutoff : nat := Z.to_nat 11503.
Lemma low_price : Z.of_nat prior=11502.
Proof. apply Z2Nat.id;lia. Qed.
Lemma high_price : Z.of_nat cutoff=11503.
Proof. apply Z2Nat.id;lia. Qed.
Lemma adjacent : cutoff=S prior.
Proof. apply Nat2Z.inj;rewrite high_price,Nat2Z.inj_succ,low_price;easy. Qed.
Definition prefix70 := startPlan++to32++firstn 10 to100.
Definition special : list (Z*Z*Z) := [
  (569,4,284);
  (853,4,852);
  (1279,431,639);
  (1847,1159,923);
  (2131,762,2130);
  (2273,125,568);
  (2557,2077,2556);
  (2699,2575,2698);
  (4261,1868,4260);
  (5113,4,426);
  (6959,2640,497);
  (7243,2173,7242);
  (7669,7413,7668);
  (8237,2501,8236);
  (8521,1455,4260);
  (8663,2460,4331);
  (9941,4456,9940);
  (10651,906,3550)].
Definition nextGate : list gate := map (fun w=>(fst (fst w),snd w)) special.
Definition schedule := prefix70++[(71,nextGate)]++firstn 3 (skipn 11 to100).
Definition m70:Z := 79211881234889091923261227200.
Definition m71:Z := 5624043567677125526551547131200.
Definition m81:Z := 97301577764381948734868316916891200.
Definition extra:Z := 16+18*m70.
Definition lifted:Z := 37002008445610036842837247278254416.
Definition survivors := seq 0 17.
Definition before : band := (m81,map Z.of_nat survivors++[lifted;32]).
Definition last : list stage := [(1,[(11503,5751)])].

Lemma cheaper : forallb (cheap prior) schedule=true.
Proof. vm_compute;reflexivity. Qed.
Lemma reaches_before : run initial schedule=before.
Proof. vm_compute;reflexivity. Qed.
Lemma reaches_after : run before last=(m81,labels).
Proof. vm_compute;reflexivity. Qed.
Lemma remain : keepsLabel prior before.
Proof. rewrite <-reaches_before. apply priced;[exact cheaper|apply startAny]. Qed.
Lemma finish : keepsLabel cutoff (m81,labels).
Proof.
  rewrite <-reaches_after. apply priced;[vm_compute;reflexivity|].
  (* The same first filter is paid for at the higher ceiling. *)
  split;[exact (proj1 remain)|]. intros n b h.
  apply (proj2 remain n b). apply down with cutoff;[easy|rewrite adjacent;lia].
Qed.
