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
Definition order0_9 (i : nat) : nat := nth i [3;2;4;0;1] 0.
Theorem path_0_9 : Specific 4 1 5 raw0 keep0 order0_9 9.
Proof. exact (specific 4 1 5 raw0 keep0 order0_9 9 eq_refl eq_refl eq_refl). Qed.
