From Stdlib Require Import Bool.

Definition eqB (a b : bool) := a = b.
Definition iffP (a b : Prop) := a <-> b.
Definition implies (a b : Prop) := a -> b.
Definition both (a b : Prop) := a /\ b.
Definition negP (a : Prop) := ~a.
Definition yesB := true.
Definition noB := false.
Inductive Who := alice | ben | cara.
Inductive Supply := absent | sole (w : Who) | shared.
Definition allWho (f : Who -> Prop) := forall w, f w.
Definition allSupply (f : Supply -> Prop) := forall s, f s.
Definition sameSource (s t : Supply) := s=t.
Definition away (x y : Who) : bool :=
  match x,y with
  | alice,alice | ben,ben | cara,cara => false
  | _,_ => true
  end.
Definition live (s : Supply) (out : Who) : bool :=
  match s with absent => false | sole w => away w out | shared => true end.
Definition via (early late removed : Who) : bool :=
  let route := fun w => away w early && away w late && away w removed in
  route alice || route ben || route cara.
Definition sameHub (x y : Who) := x=y.

Definition ConstantLaw : Prop :=
allWho (fun early => allWho (fun gone => eqB (via early early gone) yesB))
.

Definition IsolatedLaw : Prop :=
both (eqB (via ben alice cara) noB)
  (both (eqB (via alice ben cara) noB) (eqB (via alice cara ben) noB))
.

Definition SameReplies : Supply -> Supply -> Prop :=
fun s t => allWho (fun out => eqB (live s out) (live t out))
.

Definition RecoverLaw : Prop :=
allSupply (fun s => allSupply (fun t => iffP (SameReplies s t) (sameSource s t)))
.

Definition NeedsThirdLaw : Prop :=
allWho (fun w =>
  both (negP (eqB (live (sole w) w) (live shared w)))
    (allWho (fun u => implies (negP (sameHub w u))
      (eqB (live (sole w) u) (live shared u)))))
.

Definition MissLaw : Prop :=
both (eqB (live (sole cara) alice) (live shared alice))
  (both (eqB (live (sole cara) ben) (live shared ben))
        (negP (sameSource (sole cara) shared)))
.

Theorem constant_law : ConstantLaw.
Proof. intros x y. destruct x,y; reflexivity. Qed.

Theorem isolated_law : IsolatedLaw.
Proof. repeat split; reflexivity. Qed.

Theorem recover_law : RecoverLaw.
Proof.
  intros s t. split.
  - intro h. pose proof (h alice) as a. pose proof (h ben) as b. pose proof (h cara) as c.
    unfold eqB,sameSource in *.
    destruct s as [|x|], t as [|y|]; try destruct x; try destruct y;
      simpl in a,b,c; try discriminate; reflexivity.
  - unfold sameSource. intros -> w. reflexivity.
Qed.

Theorem needs_third_law : NeedsThirdLaw.
Proof.
  intro w. split.
  - destruct w; unfold negP, eqB; discriminate.
  - intro u. unfold negP, implies, eqB, sameHub. destruct w,u; simpl; intuition discriminate.
Qed.

Theorem miss_law : MissLaw.
Proof. repeat split; unfold negP, sameSource; discriminate. Qed.
