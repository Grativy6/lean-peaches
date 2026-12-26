From Stdlib Require Import Arith Bool Lia List.
Import ListNotations.
Require Import RunNames LineItems EveryQuote DecisionTime OmissionClock MissingFactors ForgottenOrder.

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

Definition Report t k m d f guard z :=
  (guard=true <-> Covers t k m d f) /\ Answer t k m d f=z /\
  (forall w,Explains t k m d f w -> Start t k m d f w<z) /\
  forall y,y<z -> exists w, Explains t k m d f w /\ Start t k m d f w=y /\
    forall v,Explains t k m d f v -> Start t k m d f v=y -> Agree m w v.

Theorem report t k m d f g z (h:Checked t k m d f=g) (e:Answer t k m d f=z) :
    Report t k m d f g z.
Proof.
  subst g. subst z. exact (conj (check_law t k m d f) (conj eq_refl (answer_law t k m d f))).
Qed.

Fixpoint walkB (m:nat) (g:Rule) (q:nat) (s:Mark) (w:View) {struct q} : bool :=
  match q with
  | 0 => true
  | S n => (w 0 <? m) && (g s (w 0) && walkB m g n (Take s (w 0)) (Tail w))
  end.

Lemma visit m g q s w (h:walkB m g q s w=true) : Path m g q s w.
Proof.
  revert s w h. induction q as [|q ih];intros s w h;[exact I|].
  cbn [walkB] in h. repeat rewrite Bool.andb_true_iff in h. destruct h as [a [b c]].
  apply Nat.ltb_lt in a. exact (conj a (conj b (ih _ _ c))).
Qed.

Definition Specific t k m d f w z := Explains t k m d f w /\ Start t k m d f w=z.

Theorem specific t k m d f w z (h:Checked t k m d f=true)
    (v:walkB m (AllowedNext t k m d f) m Fresh w=true)
    (e:Start t k m d f w=z) : Specific t k m d f w z.
Proof.
  split;[|assumption]. exact (proj1 (walk_law t k m d f w (proj1 (check_law _ _ _ _ _) h))
    (visit _ _ _ _ _ v)).
Qed.

Definition firstCounts t k m d f :=
  Branch (AllowedNext t k m d f) (Full t k m d f (m-1)) Fresh.

Theorem starts t k m d f a (v:Checked t k m d f=true)
    (e:allTests m (fun i => sameN (a i) (firstCounts t k m d f i))=true) :
    Covers t k m d f /\ Agree m a (firstCounts t k m d f).
Proof.
  split;[exact (proj1 (check_law _ _ _ _ _) v)|].
  intros i hi. apply Nat.eqb_eq. exact (proj1 (allTests_iff _ _) e i hi).
Qed.

Definition raw0 (i x : nat) : bool := nth x (nth i [[false;true;true;true];[true;false;true;true];[true;true;false;false];[false;false;true;true];[false;true;true;false]] []) false.
Definition keep0 (i : nat) : bool := nth i [true;true;true;false;false] false.
Theorem outcome_0 : Report 4 1 5 raw0 keep0 true 25.
Proof. exact (report 4 1 5 raw0 keep0 true 25 eq_refl eq_refl). Qed.
Definition first0 (i : nat) : nat := nth i [0;0;5;12;8] 0.
Theorem branches_0 : Covers 4 1 5 raw0 keep0 /\ Agree 5 first0 (firstCounts 4 1 5 raw0 keep0).
Proof. exact (starts 4 1 5 raw0 keep0 first0 eq_refl eq_refl). Qed.
Definition order0_12 (i : nat) : nat := nth i [3;4;0;2;1] 0.
Theorem path_0_12 : Specific 4 1 5 raw0 keep0 order0_12 12.
Proof. exact (specific 4 1 5 raw0 keep0 order0_12 12 eq_refl eq_refl eq_refl). Qed.

Definition raw1 (i x : nat) : bool := nth x (nth i [[false;true;true;true];[true;false;true;true];[true;true;false;false];[false;false;true;true];[false;true;true;false]] []) false.
Definition keep1 (i : nat) : bool := nth i [false;false;true;true;false] false.
Theorem outcome_1 : Report 4 1 5 raw1 keep1 true 70.
Proof. exact (report 4 1 5 raw1 keep1 true 70 eq_refl eq_refl). Qed.
Definition first1 (i : nat) : nat := nth i [16;24;14;0;16] 0.
Theorem branches_1 : Covers 4 1 5 raw1 keep1 /\ Agree 5 first1 (firstCounts 4 1 5 raw1 keep1).
Proof. exact (starts 4 1 5 raw1 keep1 first1 eq_refl eq_refl). Qed.
Definition order1_35 (i : nat) : nat := nth i [1;4;0;3;2] 0.
Theorem path_1_35 : Specific 4 1 5 raw1 keep1 order1_35 35.
Proof. exact (specific 4 1 5 raw1 keep1 order1_35 35 eq_refl eq_refl eq_refl). Qed.

Definition raw2 (i x : nat) : bool := nth x (nth i [[false;true;true;true];[true;false;true;true];[true;true;false;false];[false;false;true;true];[false;true;true;false]] []) false.
Definition keep2 (i : nat) : bool := nth i [false;true;true;false;true] false.
Theorem outcome_2 : Report 4 1 5 raw2 keep2 true 25.
Proof. exact (report 4 1 5 raw2 keep2 true 25 eq_refl eq_refl). Qed.
Definition first2 (i : nat) : nat := nth i [8;0;5;12;0] 0.
Theorem branches_2 : Covers 4 1 5 raw2 keep2 /\ Agree 5 first2 (firstCounts 4 1 5 raw2 keep2).
Proof. exact (starts 4 1 5 raw2 keep2 first2 eq_refl eq_refl). Qed.
Definition order2_12 (i : nat) : nat := nth i [2;3;1;0;4] 0.
Theorem path_2_12 : Specific 4 1 5 raw2 keep2 order2_12 12.
Proof. exact (specific 4 1 5 raw2 keep2 order2_12 12 eq_refl eq_refl eq_refl). Qed.

Definition raw3 (i x : nat) : bool := nth x (nth i [[false;true;true;true];[true;false;true;true];[true;true;false;false];[false;false;true;true];[false;true;true;false]] []) false.
Definition keep3 (i : nat) : bool := nth i [true;true;true;false;false] false.
Theorem outcome_3 : Report 4 2 5 raw3 keep3 false 0.
Proof. exact (report 4 2 5 raw3 keep3 false 0 eq_refl eq_refl). Qed.

Definition raw4 (i x : nat) : bool := nth x (nth i [[]] []) false.
Definition keep4 (i : nat) : bool := nth i [false] false.
Theorem outcome_4 : Report 0 0 1 raw4 keep4 false 0.
Proof. exact (report 0 0 1 raw4 keep4 false 0 eq_refl eq_refl). Qed.

Definition raw5 (i x : nat) : bool := nth x (nth i [] []) false.
Definition keep5 (i : nat) : bool := nth i [] false.
Theorem outcome_5 : Report 0 0 0 raw5 keep5 true 1.
Proof. exact (report 0 0 0 raw5 keep5 true 1 eq_refl eq_refl). Qed.
Definition order5_0 (i : nat) : nat := nth i [] 0.
Theorem path_5_0 : Specific 0 0 0 raw5 keep5 order5_0 0.
Proof. exact (specific 0 0 0 raw5 keep5 order5_0 0 eq_refl eq_refl eq_refl). Qed.

Definition raw6 (i x : nat) : bool := nth x (nth i [[];[]] []) false.
Definition keep6 (i : nat) : bool := nth i [true;true] false.
Theorem outcome_6 : Report 0 0 2 raw6 keep6 true 0.
Proof. exact (report 0 0 2 raw6 keep6 true 0 eq_refl eq_refl). Qed.
Definition first6 (i : nat) : nat := nth i [0;0] 0.
Theorem branches_6 : Covers 0 0 2 raw6 keep6 /\ Agree 2 first6 (firstCounts 0 0 2 raw6 keep6).
Proof. exact (starts 0 0 2 raw6 keep6 first6 eq_refl eq_refl). Qed.

Definition raw7 (i x : nat) : bool := nth x (nth i [[];[];[]] []) false.
Definition keep7 (i : nat) : bool := nth i [false;true;false] false.
Theorem outcome_7 : Report 0 4 3 raw7 keep7 true 2.
Proof. exact (report 0 4 3 raw7 keep7 true 2 eq_refl eq_refl). Qed.
Definition first7 (i : nat) : nat := nth i [1;0;1] 0.
Theorem branches_7 : Covers 0 4 3 raw7 keep7 /\ Agree 3 first7 (firstCounts 0 4 3 raw7 keep7).
Proof. exact (starts 0 4 3 raw7 keep7 first7 eq_refl eq_refl). Qed.
Definition order7_1 (i : nat) : nat := nth i [2;0;1] 0.
Theorem path_7_1 : Specific 0 4 3 raw7 keep7 order7_1 1.
Proof. exact (specific 0 4 3 raw7 keep7 order7_1 1 eq_refl eq_refl eq_refl). Qed.

Definition raw8 (i x : nat) : bool := nth x (nth i [[false;true;false];[false;true;true];[true;false;false]] []) false.
Definition keep8 (i : nat) : bool := nth i [false;true;true] false.
Theorem outcome_8 : Report 3 1 3 raw8 keep8 true 3.
Proof. exact (report 3 1 3 raw8 keep8 true 3 eq_refl eq_refl). Qed.
Definition first8 (i : nat) : nat := nth i [2;0;1] 0.
Theorem branches_8 : Covers 3 1 3 raw8 keep8 /\ Agree 3 first8 (firstCounts 3 1 3 raw8 keep8).
Proof. exact (starts 3 1 3 raw8 keep8 first8 eq_refl eq_refl). Qed.
Definition order8_1 (i : nat) : nat := nth i [0;2;1] 0.
Theorem path_8_1 : Specific 3 1 3 raw8 keep8 order8_1 1.
Proof. exact (specific 3 1 3 raw8 keep8 order8_1 1 eq_refl eq_refl eq_refl). Qed.

Definition raw9 (i x : nat) : bool := nth x (nth i [[false;false];[true;true]] []) false.
Definition keep9 (i : nat) : bool := nth i [true;false] false.
Theorem outcome_9 : Report 2 0 2 raw9 keep9 true 1.
Proof. exact (report 2 0 2 raw9 keep9 true 1 eq_refl eq_refl). Qed.
Definition first9 (i : nat) : nat := nth i [0;1] 0.
Theorem branches_9 : Covers 2 0 2 raw9 keep9 /\ Agree 2 first9 (firstCounts 2 0 2 raw9 keep9).
Proof. exact (starts 2 0 2 raw9 keep9 first9 eq_refl eq_refl). Qed.
Definition order9_0 (i : nat) : nat := nth i [1;0] 0.
Theorem path_9_0 : Specific 2 0 2 raw9 keep9 order9_0 0.
Proof. exact (specific 2 0 2 raw9 keep9 order9_0 0 eq_refl eq_refl eq_refl). Qed.

Definition raw10 (i x : nat) : bool := nth x (nth i [[false;true];[true;false]] []) false.
Definition keep10 (i : nat) : bool := nth i [true;true] false.
Theorem outcome_10 : Report 2 2 2 raw10 keep10 true 2.
Proof. exact (report 2 2 2 raw10 keep10 true 2 eq_refl eq_refl). Qed.
Definition first10 (i : nat) : nat := nth i [1;1] 0.
Theorem branches_10 : Covers 2 2 2 raw10 keep10 /\ Agree 2 first10 (firstCounts 2 2 2 raw10 keep10).
Proof. exact (starts 2 2 2 raw10 keep10 first10 eq_refl eq_refl). Qed.
Definition order10_1 (i : nat) : nat := nth i [1;0] 0.
Theorem path_10_1 : Specific 2 2 2 raw10 keep10 order10_1 1.
Proof. exact (specific 2 2 2 raw10 keep10 order10_1 1 eq_refl eq_refl eq_refl). Qed.
