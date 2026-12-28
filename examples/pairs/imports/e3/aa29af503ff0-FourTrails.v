From Stdlib Require Import List Bool Arith Lia.
Require Import TwoEndorsements Source17 Footprints HeldRecords FewRecords.
Import ListNotations.

Inductive card := newTest | dissent | ledger | absent.
Definition vs := [1;2;3;4;5;6].
Definition answer c := match c with dissent=>false|_=>true end.
Definition file (c:card) : graph := fun n=>
  match n with
  | 1 => root
  | 2 => match c with newTest | dissent=>root | _=>gap end
  | 3 => via 1 []
  | 4 => match c with
         | newTest | dissent => via 2 []
         | ledger => via 5 []
         | absent => via 6 []
         end
  | 5 => match c with ledger=>via 3 [] | _=>gap end
  | _ => gap
  end.
Definition out c := solve (file c) (answer c) 3 4 vs.
Definition rowAt c a := trail (file c) (length vs+1) a.
Definition enclosed (g:graph) ns :=
  forallb (fun s=>forallb (fun t=>existsb (Nat.eqb t) ns) (parents (g s))) ns=true.

Theorem scope g ns (ok:enclosed g ns) x (p:In x ns) : covers g x ns.
Proof.
  intros z [l q]. induction q as [a|a b c s e _ ih];[exact p|].
  apply ih. pose proof (proj1 (forallb_forall _ _) ok _ p) as h.
  pose proof (proj1 (forallb_forall _ _) h _ e) as m.
  apply existsb_exists in m. destruct m as [y [in0 eq]]. apply Nat.eqb_eq in eq. now rewrite eq.
Qed.

Theorem all c : covers (file c) 3 vs /\ covers (file c) 4 vs.
Proof.
  assert (valid:enclosed (file c) vs) by (destruct c;reflexivity).
  split;apply (scope _ _ valid);cbn;auto.
Qed.

Theorem record c : tells (file c) (answer c) 3 4 (out c).
Proof. apply (proj1 (correct _ _ _ _ (proj1 (all c)) (proj2 (all c)) _ _));reflexivity. Qed.

Theorem old :
    [out newTest;out dissent;out ledger;out absent]=TwoEndorsements.four.
Proof. reflexivity. Qed.

Theorem answers :
    [out newTest;out dissent;out ledger;out absent]=[accepted;refused;refused;unknown].
Proof. rewrite old. exact TwoEndorsements.trial_law. Qed.

Lemma list_of c xs (nd:NoDup xs) (rows:xs=fst (rowAt c 3)++fst (rowAt c 4)) :
    roster (file c) 3 4 xs.
Proof.
  split;[assumption|]. intro y. rewrite rows,in_app_iff.
  unfold rowAt,trail. cbn [fst]. rewrite (reaches_all _ _ _ (proj1 (all c))),
    (reaches_all _ _ _ (proj2 (all c))). tauto.
Qed.

Theorem fresh_cost : least (file newTest) true 3 4 accepted 4.
Proof.
  change 4 with (length [3;1;4;2]) at 2.
  apply full_price;[exact (record newTest)|discriminate|apply list_of;[repeat constructor;cbn;intuition lia|reflexivity]].
Qed.

Theorem missing_cost : least (file absent) true 3 4 unknown 4.
Proof.
  change 4 with (length [3;1;4;6]) at 2.
  apply full_price;[exact (record absent)|discriminate|apply list_of;[repeat constructor;cbn;intuition lia|reflexivity]].
Qed.

Theorem receipt : forces (file ledger) true 3 4 [4;5] refused.
Proof.
  apply no. right. exists 3,[],[4;5]. split;[apply here|]. split.
  - eapply (hop (y:=5));[now left|]. eapply (hop (y:=3));[now left|apply here].
  - split;[intros x []|apply incl_refl].
Qed.

Theorem copy_cost : least (file ledger) true 3 4 refused 2.
Proof.
  intro n;split.
  - intro h. apply cheap in h. destruct h as [bad|[z [l [r [p [q s]]]]]];[discriminate|].
    destruct (le_dec n 1) as [lo|l0];[|lia].
    assert (short1:short (file ledger) 3 4 1) by (exists z,l,r;auto;repeat split;try assumption;lia).
    pose proof (adjacent _ _ _ short1) as bad. cbn in bad. intuition lia.
  - intro h. exists [4;5]. split;[exact h|exact receipt].
Qed.

Definition sharedGap : graph := fun i=>match i with 3 | 4 => via 6 [] | _=>gap end.
Definition fork : graph := fun i=>match i with
  | 1 | 2=>root | 3=>via 5 [6] | 4=>via 2 [] | 5 | 6=>via 1 [] | _=>gap end.
Definition cycle : graph := fun i=>match i with
  | 1=>root | 3=>via 1 [] | 4=>via 5 [] | 5=>via 4 [] | _=>gap end.

Theorem controls :
  solve sharedGap true 3 4 vs=refused /\ solve fork true 3 4 vs=accepted /\
  solve cycle true 3 4 vs=unknown.
Proof. repeat split;reflexivity. Qed.
