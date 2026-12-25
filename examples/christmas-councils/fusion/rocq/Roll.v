From Stdlib Require Import Arith List.
Import ListNotations.

Module RollFacts.

(* A deterministic reader must give the same answer every time it
   receives the same report. This part needs no decidability assumption. *)
Section Reading.
  Context {History Report : Type}.
  Variable possible : History -> Prop.
  Variable report : History -> Report.
  Variable target : History -> bool.

  Definition readable : Prop :=
    exists read : Report -> bool,
      forall w, possible w -> read (report w) = target w.

  Definition collision : Prop :=
    exists x y, possible x /\ possible y /\
      report x = report y /\ target x <> target y.

  Lemma readable_excludes_collision : readable -> ~ collision.
  Proof.
    intros [read ok] (x & y & Hx & Hy & same & different).
    apply different. rewrite <- (ok x Hx), <- (ok y Hy), same. reflexivity.
  Qed.

  (* To construct a total reader, ask whether a report has a feasible
     witness with answer true. The answer on unreachable reports is false. *)
  Definition has_yes (r : Report) : Prop :=
    exists w, possible w /\ report w = r /\ target w = true.

  Theorem reader_iff_no_collision
      (decide_yes : forall r, {has_yes r} + {~ has_yes r}) :
      readable <-> ~ collision.
  Proof.
    split; [apply readable_excludes_collision|].
    intro safe. exists (fun r => if decide_yes r then true else false).
    intros x Hx. destruct (decide_yes (report x)) as [yes|no].
    - destruct yes as (y & Hy & same & good).
      destruct (target x) eqn:T; [reflexivity|].
      exfalso. apply safe. exists y, x. repeat split; try assumption.
      rewrite good, T. discriminate.
    - destruct (target x) eqn:T; [|reflexivity].
      exfalso. apply no. exists x. auto.
  Qed.
End Reading.

(* A finite list of feasible histories and decidable report equality
   suffice to implement the existence test by an ordinary scan. *)
Section FiniteReading.
  Context {History Report : Type}.
  Variable report : History -> Report.
  Variable target : History -> bool.
  Variable eq_report : forall r s : Report, {r = s} + {r <> s}.

  Lemma decide_on_list (ws : list History) (r : Report) :
      {has_yes (fun w => In w ws) report target r} +
      {~ has_yes (fun w => In w ws) report target r}.
  Proof.
    set (matches := fun w => if eq_report (report w) r then target w else false).
    assert (test : existsb matches ws = true <->
                   has_yes (fun w => In w ws) report target r).
    { rewrite existsb_exists. unfold has_yes, matches.
      split.
      - intros (w & Hw & yes). exists w. split; [exact Hw|].
        destruct (eq_report (report w) r); [auto|discriminate].
      - intros (w & Hw & same & yes). exists w. split; [exact Hw|].
        destruct (eq_report (report w) r); congruence. }
    destruct (existsb matches ws).
    - left. apply test. reflexivity.
    - right. intro yes. apply test in yes. discriminate.
  Defined.

  Theorem finite_reader_iff_no_collision (ws : list History) :
      readable (fun w => In w ws) report target <->
      ~ collision (fun w => In w ws) report target.
  Proof.
    apply reader_iff_no_collision. apply decide_on_list.
  Qed.
End FiniteReading.

(* Number the names clockwise from zero. A history chooses a leader i,
   a starting point j for the two followers, and the truth of the vote. *)
Record history := {
  leader : nat;
  anchor : nat;
  truth : bool
}.

Definition first (n : nat) (w : history) := (anchor w + 1) mod n.
Definition second (n : nat) (w : history) := (anchor w + 2) mod n.

Definition feasible (n : nat) (w : history) : Prop :=
  leader w < n /\ anchor w < n /\
  NoDup [leader w; first n w; second n w].

Definition legal (w : history) : Prop := leader w = anchor w.
Definition verdict (w : history) := leader w =? anchor w.

(* A trusted observer can send just this Boolean, for any ring size. *)
Theorem verdict_correct (w : history) : verdict w = true <-> legal w.
Proof. apply Nat.eqb_eq. Qed.

Definition attending (n : nat) (w : history) (x : nat) : bool :=
  (x =? leader w) || (x =? first n w) || (x =? second n w).

(* The leader lies. Each of the two distinct followers tells the truth. *)
Definition ballot (n : nat) (w : history) (x : nat) : option bool :=
  if attending n w x then
    Some (if x =? leader w then negb (truth w) else truth w)
  else None.

(* Mask only the ballot. The covered person's attendance stays public. *)
Definition seen (n covered : nat) (w : history) (x : nat) :=
  (attending n w x, if x =? covered then None else ballot n w x).

Definition roll (n covered : nat) (w : history) :=
  map (seen n covered w) (seq 0 n).

(* In the ring A, B, C, D, E, numbering starts at A = 0.
   For C leading A and B, the follower sequence wraps around from E. *)
Definition abc := {| leader := 0; anchor := 0; truth := true |}.
Definition cab := {| leader := 2; anchor := 4; truth := false |}.

Lemma abc_feasible : feasible 5 abc.
Proof. compute. repeat constructor; simpl; intuition discriminate. Qed.

Lemma cab_feasible : feasible 5 cab.
Proof. compute. repeat constructor; simpl; intuition discriminate. Qed.

Lemma opposite : legal abc /\ ~ legal cab /\ truth abc <> truth cab.
Proof. unfold legal. simpl. repeat split; discriminate. Qed.

(* B is the only participant whose ballot changes. *)
Lemma hidden_ballots :
    ballot 5 abc 1 = Some true /\ ballot 5 cab 1 = Some false.
Proof. split; reflexivity. Qed.

Theorem same_observation (x : nat) : seen 5 1 abc x = seen 5 1 cab x.
Proof. destruct x as [|[|[|x]]]; reflexivity. Qed.

Theorem same_roll : roll 5 1 abc = roll 5 1 cab.
Proof. apply map_ext. apply same_observation. Qed.

(* A votes no, B attends with vote covered, C votes yes, D and E are absent. *)
Lemma public_record :
    roll 5 1 abc =
    [(true, Some false); (true, None); (true, Some true);
     (false, None); (false, None)].
Proof. reflexivity. Qed.

(* Even a checker that receives a story of arbitrary type cannot be
   correct in every allowed case if one story is allowed in both worlds. *)
Section Stories.
  Context {Story : Type}.
  Variable allowed : history -> Story -> Prop.
  Variable s : Story.
  Hypothesis left_story : allowed abc s.
  Hypothesis right_story : allowed cab s.

  Definition admissible (p : history * Story) : Prop :=
    feasible 5 (fst p) /\ allowed (fst p) (snd p).
  Definition evidence (p : history * Story) :=
    (roll 5 1 (fst p), snd p).

  Lemma shared_story (target : history -> bool)
      (opposite_answers : target abc <> target cab) :
      ~ readable admissible evidence (fun p => target (fst p)).
  Proof.
    intro reader. apply (readable_excludes_collision _ _ _ reader).
    exists (abc, s), (cab, s).
    split; [split; [apply abc_feasible|exact left_story]|].
    split; [split; [apply cab_feasible|exact right_story]|].
    split; [unfold evidence; cbn [fst snd]; rewrite same_roll; reflexivity|].
    exact opposite_answers.
  Qed.

  Theorem cannot_guarantee_legality :
      ~ readable admissible evidence (fun p => verdict (fst p)).
  Proof. apply shared_story. discriminate. Qed.

  Theorem cannot_guarantee_truth :
      ~ readable admissible evidence (fun p => truth (fst p)).
  Proof. apply shared_story. discriminate. Qed.
End Stories.

(* The same feasible pair rules out even a perfect reader of a constant
   report. Together with verdict_correct this gives the one-bit bound. *)
Theorem constant_insufficient {Report : Type} (c : Report) :
    ~ readable (feasible 5) (fun _ => c) verdict.
Proof.
  intro reader. apply (readable_excludes_collision _ _ _ reader).
  exists abc, cab.
  split; [apply abc_feasible|]. split; [apply cab_feasible|].
  split; [reflexivity|discriminate].
Qed.

End RollFacts.
