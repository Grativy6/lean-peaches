From Stdlib Require Import Arith Bool List Lia.
Import ListNotations.

Definition iffP (a b : Prop) := a <-> b.
Definition implies (a b : Prop) := a -> b.
Definition both (a b : Prop) := a /\ b.
Definition either (a b : Prop) := a \/ b.
Definition negP (a : Prop) := ~a.
Definition allP (f : Prop -> Prop) := forall p, f p.
Definition allN (f : nat -> Prop) := forall i, f i.
Definition allB (f : bool -> Prop) := forall i, f i.
Definition yesB := true.
Definition noB := false.
Inductive Origin := fresh | copy | missing.
Inductive Result := accepted | refused | unknown.
Definition Trail := (list nat * bool)%type.
Definition eachLive (p:(Origin -> Prop) -> Prop) := forall s, p s.
Definition eachOrigin (p:Origin -> Prop) := forall o,p o.
Definition eachTrail (p:Trail -> Prop) := forall t,p t.
Definition occurs (x:nat) (a:Trail) := In x (fst a).
Definition form (a b:Trail) :=
 if existsb (fun i=>existsb (Nat.eqb i) (fst b)) (fst a) then copy
 else if snd a && snd b then fresh else missing.
Definition sameR (a b:Result) := a=b.
Definition judge (a:bool) (o:Origin) :=
 if a then match o with fresh=>accepted | copy=>refused | missing=>unknown end else refused.
Definition someWriter (p:(Origin -> bool) -> Prop) := exists w,p w.
Definition someReader (p:(bool -> Result) -> Prop) := exists r,p r.
Definition allowed (_:Origin) := True.
Definition four :=
 let a:=([3;1],true) in let b:=([4;2],true) in
 [judge true (form a b); judge false (form a b);
  judge true (form a ([4;5;3;1],true));judge true (form a ([4;6],false))].
Definition quartet (xs:list Result) := xs=[accepted;refused;refused;unknown].

Definition OneBit : (Origin -> Prop) -> Prop :=
fun s => someWriter (fun w => someReader (fun r => eachOrigin (fun o =>
  implies (s o) (sameR (r (w o)) (judge yesB o)))))
.

Definition Omitted : (Origin -> Prop) -> Prop :=
fun s => either (negP (s fresh)) (either (negP (s copy)) (negP (s missing)))
.

Definition Shortcut : Prop :=
eachLive (fun s => implies (negP (both (s fresh) (both (s copy) (s missing)))) (OneBit s))
.

Definition Weak : Prop :=
allP (fun p => either (negP p) (negP (negP p)))
.

Definition EchoLaw : Prop :=
eachTrail (fun a => eachTrail (fun b => allN (fun x =>
  implies (occurs x a) (implies (occurs x b) (allB (fun m => sameR (judge m (form a b)) refused))))))
.

Definition TrialLaw : Prop :=
quartet four
.

Definition ShortLaw : Prop :=
negP (OneBit allowed)
.

Definition CodeLaw : Prop :=
eachLive (fun s => iffP (OneBit s) (Omitted s))
.

Definition LogicLaw : Prop :=
iffP Shortcut Weak
.

Theorem echo_law : EchoLaw.
Proof.
  intros a b x u v m. unfold sameR, form.
  assert (e : existsb (fun i=>existsb (Nat.eqb i) (fst b)) (fst a)=true).
  { apply existsb_exists. exists x. split; [exact u|].
    apply existsb_exists. exists x. split; [exact v|apply Nat.eqb_refl]. }
  rewrite e. destruct m;reflexivity.
Qed.

Theorem trial_law : TrialLaw.
Proof. reflexivity. Qed.

Theorem code_law : CodeLaw.
Proof.
  intro s. split.
  - intros [w [r good]].
    assert (missingOne : forall i j:Result, exists o, i<>judge true o /\ j<>judge true o).
    { intros [] []; first [exists fresh;split;discriminate
                          |exists copy;split;discriminate
                          |exists missing;split;discriminate]. }
    destruct (missingOne (r false) (r true)) as [o [lo hi]].
    assert (no : ~s o) by (intro p; specialize (good o p); destruct (w o); contradiction).
    destruct o; unfold Omitted,either,negP; auto.
  - intros [a|[b|c]].
    + exists (fun o=>match o with copy=>true|_=>false end),
             (fun v:bool=>if v then refused else unknown). intros [] p; [contradiction|reflexivity|reflexivity].
    + exists (fun o=>match o with fresh=>true|_=>false end),
             (fun v:bool=>if v then accepted else unknown). intros [] p; [reflexivity|contradiction|reflexivity].
    + exists (fun o=>match o with fresh=>true|_=>false end),
             (fun v:bool=>if v then accepted else refused). intros [] p; [reflexivity|reflexivity|contradiction].
Qed.

Theorem short_law : ShortLaw.
Proof.
  intro h. destruct (proj1 (code_law allowed) h) as [a|[a|a]]; exact (a I).
Qed.

Theorem logic_law : LogicLaw.
Proof.
  split.
  - intros simple p. pose (s:=fun o=>match o with fresh=>p|copy=>~p|missing=>True end).
    assert (never : ~(s fresh /\ s copy /\ s missing)).
    { intros [a [b c]]. exact (b a). }
    destruct (proj1 (code_law s) (simple s never)) as [a|[b|c]].
    + left; exact a.
    + right; exact b.
    + exfalso; exact (c I).
  - intros weak s h. apply (proj2 (code_law s)).
    destruct (weak (s fresh)) as [a|a]; [left;exact a|].
    destruct (weak (s copy)) as [b|b]; [right;left;exact b|].
    right;right. intro u. apply a; intro x. apply b; intro y. exact (h (conj x (conj y u))).
Qed.
