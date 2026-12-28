(* Representatives at the final requested precision also work on
   the earlier pass. Evaluate only first rows and the failed runner-up. *)
From Stdlib Require Import List ZArith Arith Lia.
Require Import PolynomialRows HeightSteps NarrowSteps.
Import ListNotations.
Open Scope Z_scope.

Definition keys10 : list Z := [90008583;
  423827464;
  247465993;
  5790730;
  244318229;
  227212483;
  122653434;
  183419654;
  497293188;
  105493925].
Definition last10 : Z := 636325.
Definition short10 : Z := 2057.

Lemma first10 : crossing 10 20 2057 88.
Proof.
  apply exact_value.
  - apply (jumped 10 8 20 1 0 keys10);vm_compute;reflexivity.
  - vm_compute;reflexivity.
Qed.
Lemma end10 : crossing 10 21 last10 171.
Proof.
  apply exact_value.
  - apply (jumped 10 8 21 1 0 keys10);vm_compute;reflexivity.
  - vm_compute;reflexivity.
Qed.

Theorem price10 i : gate 10 96 i <-> (21<=i)%nat.
Proof.
  apply (price 10 20 short10 96).
  - apply (proj2 (proj2 (proj2 (proj2 end10)) 96%nat));lia.
  - vm_compute;reflexivity.
Qed.
Theorem advance10 n (late:later 10 n) (paid:RowScale.hit n 10) :
    bits 96<=total 10 n.
Proof.
  refine (chain 10 21 96 _ _ n late paid).
  - apply (proj2 (proj2 (proj2 (proj2 first10)) 21%nat));lia.
  - apply price10;lia.
Qed.

Definition keys12 : list Z := [1052742325650439;
  340579338717192;
  717994740761609;
  713135203880970;
  993220267876363;
  476444870918156;
  1065779860602905;
  726889105183779;
  425146205908036;
  40579967407218;
  572325372771589;
  756462088220166].
Definition last12 : Z := 579326328069.
Definition short12 : Z := 13647823881.

Lemma first12 : crossing 12 24 9743428 249.
Proof.
  apply exact_value.
  - apply (jumped 12 10 24 1 0 keys12);vm_compute;reflexivity.
  - vm_compute;reflexivity.
Qed.
Lemma end12 : crossing 12 40 last12 440.
Proof.
  apply exact_value.
  - apply (jumped 12 10 40 1 0 keys12);vm_compute;reflexivity.
  - vm_compute;reflexivity.
Qed.

Theorem price12 i : gate 12 415 i <-> (40<=i)%nat.
Proof.
  apply (price 12 39 short12 415).
  - apply (proj2 (proj2 (proj2 (proj2 end12)) 415%nat));lia.
  - vm_compute;reflexivity.
Qed.
Theorem advance12 n (late:later 12 n) (paid:RowScale.hit n 12) :
    bits 415<=total 12 n.
Proof.
  refine (chain 12 40 415 _ _ n late paid).
  - apply (proj2 (proj2 (proj2 (proj2 first12)) 40%nat));lia.
  - apply price12;lia.
Qed.

Definition keys14 : list Z := [1806933389337182350061972149125009665488361765775999244439944132253156660477759350930569093131;
  1503386647658014510063996194775002461176590176052022083500321769309695665210433709518879703052;
  3873660478384233394188586546285714887255086215206269458031911524412381604586756789716066467854;
  907044530302352214879007039925319490857935481469465353060477448182997617350735405853517545501;
  3181330325073092788440875337292156098169854569779845067604307129806779708410618241297150305926;
  3051174294967309706248638606697486949503454648079339344299529034473262029237840907155603171336;
  430619472315379004199342429692809179101284815138230248975236339274244260358656552415367850948;
  2324040160675216506379839784566528043277035339805488238086653067500711137904820257663368900621;
  1893999330396099550259085424928382003608248453753069518044301502038265995958278355369464246883;
  443485435302398468057515541858711870827405058953238815569370911208444698535877621859863000071;
  3599872983713862150069974317928127869776904572384117410490408657157741367045936952442273372169;
  4154194534085355971453882342490347391262569696927030016826344764969702982986081393759380921125].
Definition last14 : Z := 563520833505906489548708583146209190032046288123721527394948220297938956050571601905713181.
Definition short14 : Z := 54097123163778397883276728881378320606501526561130530850117686162265985091220355532439564.

Lemma first14 : crossing 14 28 86323213 332.
Proof.
  apply exact_value.
  - apply (jumped 14 11 28 16 8 keys14);vm_compute;reflexivity.
  - vm_compute;reflexivity.
Qed.
Lemma end14 : crossing 14 300 last14 4137.
Proof.
  apply exact_value.
  - apply (jumped 14 11 300 16 8 keys14);vm_compute;reflexivity.
  - vm_compute;reflexivity.
Qed.

Theorem price14 i : gate 14 4098 i <-> (300<=i)%nat.
Proof.
  apply (price 14 299 short14 4098).
  - apply (proj2 (proj2 (proj2 (proj2 end14)) 4098%nat));lia.
  - vm_compute;reflexivity.
Qed.
Theorem advance14 n (late:later 14 n) (paid:RowScale.hit n 14) :
    bits 4098<=total 14 n.
Proof.
  refine (chain 14 300 4098 _ _ n late paid).
  - apply (proj2 (proj2 (proj2 (proj2 first14)) 300%nat));lia.
  - apply price14;lia.
Qed.
