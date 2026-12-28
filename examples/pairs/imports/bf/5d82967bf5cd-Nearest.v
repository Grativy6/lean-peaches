(* The same 87 pairs, used at the two different reading widths.
   Rows sharing the certified low byte survive arbitrarily stringent tests. *)
From Stdlib Require Import List ZArith Arith PeanoNat Bool Lia.
Require Import Witness20 Panels20 Stair20 OuterBits PermanentFit.
Import ListNotations.
Open Scope Z_scope.
Definition rivals : list Edge := [
  (112647,487432);
  (991242,17);
  (1627142,262158);
  (991242,1572879);
  (37897,41);
  (1627142,112647);
  (20,41);
  (262158,18);
  (112647,991242);
  (393229,38034);
  (18,41);
  (1627142,378979);
  (991242,278539);
  (278539,17);
  (262158,378979);
  (41,38034);
  (1572879,41);
  (19,378979);
  (37897,18);
  (19,261316);
  (278539,1572879);
  (950284,378979);
  (37897,950284);
  (278539,19);
  (378979,38034);
  (112647,278539);
  (950284,20);
  (1048592,41);
  (18,378979);
  (487432,37897);
  (1048592,20);
  (37897,20);
  (112647,19);
  (472581,20);
  (1572879,38034);
  (37897,278539);
  (472581,278539);
  (393229,41);
  (18,38034);
  (1572879,18);
  (1627142,487432);
  (950284,262158);
  (1572879,17);
  (1627142,19);
  (991242,38034);
  (472581,393229);
  (262158,19);
  (1627142,950284);
  (393229,20);
  (112647,17);
  (487432,17);
  (393229,378979);
  (41,378979);
  (41,261316);
  (112647,1572879);
  (950284,18);
  (1572879,19);
  (20,378979);
  (1627142,261316);
  (262158,261316);
  (1048592,378979);
  (472581,17);
  (18,20);
  (487432,261316);
  (278539,18);
  (950284,261316);
  (37897,1572879);
  (472581,950284);
  (1572879,378979);
  (37897,19);
  (278539,950284);
  (472581,19);
  (19,20);
  (950284,41);
  (1627142,278539);
  (278539,262158);
  (472581,37897);
  (1627142,1048592);
  (950284,19);
  (487432,950284);
  (991242,18);
  (1048592,38034);
  (37897,378979);
  (472581,261316);
  (1048592,17);
  (112647,18);
  (20,261316)].
Lemma correct : forallb fresh rivals=true.
Proof. vm_compute;reflexivity. Qed.
Lemma check15 : forallb (forbid 15 5 rivals) five=true.
Proof. vm_compute;reflexivity. Qed.
Lemma check7 : forallb (forbid 7 6 rivals) middle=true.
Proof. vm_compute;reflexivity. Qed.

Theorem nearest5 d N l : (17<=d)%nat -> within l 15 -> (length l<=5)%nat ->
   (good d N l <-> incl five l).
Proof.
  intros D W L. split.
  - intros G i I. pose proof check15 as H. rewrite forallb_forall in H.
    exact (must _ _ _ 15 5 _ i G ltac:(lia) W L correct (H _ I)).
  - intro S. exact (more _ _ _ _ S (all_five d N D)).
Qed.

Theorem nearest6 d N l : (7<=d)%nat -> within l 7 -> (length l<=6)%nat ->
   (good d N l <-> incl middle l).
Proof.
  intros D W L. split.
  - intros G i I. pose proof check7 as H. rewrite forallb_forall in H.
    exact (must _ _ _ 7 6 _ i G ltac:(lia) W L correct (H _ I)).
  - intro S. exact (more _ _ _ _ S (all_six d N D)).
Qed.
