From Stdlib Require Import Arith Bool List Lia.
Require Import RunNames.
Import ListNotations.

Inductive Stage := fresh | once | spent.
Definition Tape := list Stage.
Definition Rule := Tape -> bool.
Definition allTape (p : Tape -> Prop) := forall xs, p xs.
Definition allStage (p : Stage -> Prop) := forall x, p x.
Definition allRule (p : Rule -> Prop) := forall code, p code.
Definition either (p q : Prop) := p \/ q.
Definition eqS (x y : Stage) := x = y.
Definition size (xs : Tape) := length xs.
Definition zeros (n : nat) := repeat fresh n.
Definition atCell (p : Tape) (x : Stage) (s : Tape) := p ++ x :: s.
Definition pairOf (x : Stage) : Tape := [x;x].
Definition flipB (x y : bool) := xorb x y.
Definition oldBit (x : Stage) := match x with once => true | _ => false end.
Definition spentBit (x : Stage) := match x with spent => true | _ => false end.
Fixpoint foldBits (f : Stage -> bool) (xs : Tape) : bool :=
  match xs with
  | [] => false
  | x::ys => flipB (f x) (foldBits f ys)
  end.

Definition Pick : bool -> bool -> bool -> Prop :=
fun a b c => either (eqB c a) (eqB c b)
.

Definition Mix : Stage -> Stage -> Stage -> Prop :=
fun x y z => both (Pick (oldBit x) (oldBit y) (oldBit z))
                  (Pick (spentBit x) (spentBit y) (spentBit z))
.

Definition Endpoint : Stage -> Stage -> Stage -> Prop :=
fun x y z => either (eqS z x) (eqS z y)
.

Definition CornerLaw : Prop :=
allStage (fun x => allStage (fun y => allStage (fun z =>
  iffP (both (Mix x y z) (deny (Endpoint x y z)))
    (both (eqS z fresh) (either (both (eqS x once) (eqS y spent))
                                 (both (eqS x spent) (eqS y once)))))))
.

Definition InDesk : nat -> Tape -> Tape -> Prop :=
fun n p s => eqN (size (atCell p fresh s)) n
.

Definition Protected : nat -> Rule -> Prop :=
fun n code => allTape (fun p => allTape (fun s => implies (InDesk n p s)
  (allStage (fun x => allStage (fun y => allStage (fun z =>
    implies (Mix x y z) (implies (Pick (code (atCell p x s)) (code (atCell p y s))
      (code (atCell p z s))) (Endpoint x y z))))))))
.

Definition Toggle : nat -> Rule -> Prop :=
fun n code => allTape (fun p => allTape (fun s => implies (InDesk n p s)
  (both (eqB (code (atCell p once s)) (notB (code (atCell p fresh s))))
        (eqB (code (atCell p spent s)) (notB (code (atCell p fresh s)))))))
.

Definition LocalLaw : Prop :=
allN (fun n => allRule (fun code => iffP (Protected n code) (Toggle n code)))
.

Definition Used : Stage -> bool :=
fun x => orB (oldBit x) (spentBit x)
.

Definition Light : Rule :=
foldBits Used
.

Definition Visits : Rule :=
foldBits oldBit
.

Definition ParityLaw : Prop :=
allN (fun n => Protected n Light)
.

Definition ClassLaw : Prop :=
allN (fun n => allRule (fun code => iffP (Protected n code)
  (allTape (fun xs => implies (eqN (size xs) n)
    (eqB (code xs) (flipB (Light xs) (code (zeros n))))))))
.

Definition FlatLaw : Prop :=
allN (fun n => allB (fun b => iffP (Protected n (fun _ => b)) (eqN n zero)))
.

Definition VisitsLaw : Prop :=
allN (fun n => iffP (Protected n Visits) (eqN n zero))
.

Definition SimultaneousLaw : Prop :=
allRule (fun code => implies (Protected two code)
  (both (both (Mix once spent fresh) (deny (Endpoint once spent fresh)))
    (both (eqB (code (pairOf fresh)) (code (pairOf once)))
          (eqB (code (pairOf fresh)) (code (pairOf spent))))))
.

Definition SecondOnly : nat -> Rule -> Prop :=
fun n code => allTape (fun p => allTape (fun s => implies (InDesk n p s)
  (allStage (fun z => implies (Mix once spent z)
    (implies (Pick (code (atCell p once s)) (code (atCell p spent s))
                   (code (atCell p z s))) (Endpoint once spent z))))))
.

Definition ForwardLaw : Prop :=
allN (fun n => allRule (fun code => iffP (Protected n code) (SecondOnly n code)))
.

Definition Twins : Tape -> Tape -> Tape -> Stage -> Tape :=
fun p m s x => atCell p x (atCell m x s)
.

Definition AnywhereLaw : Prop :=
allRule (fun code => allTape (fun p => allTape (fun m => allTape (fun s =>
  implies (Protected (size (Twins p m s fresh)) code)
    (both (eqB (code (Twins p m s fresh)) (code (Twins p m s once)))
          (eqB (code (Twins p m s fresh)) (code (Twins p m s spent))))))))
.

Theorem corner_law : CornerLaw.
Proof.
  intros x y z. unfold iffP, Mix, Pick, Endpoint, eqB, eqS, both, either, deny.
  destruct x,y,z; cbn; intuition discriminate.
Qed.

Lemma opposite (x y : bool) : x <> y -> y = notB x.
Proof. destruct x,y; intros h; first [reflexivity | now destruct (h eq_refl)]. Qed.

Lemma toggle_if n f : SecondOnly n f -> Toggle n f.
Proof.
  intros h p s len.
  assert (e : ~ Pick (f (atCell p once s)) (f (atCell p spent s))
                      (f (atCell p fresh s))).
  { intro u.
    destruct (h p s len fresh
      (conj (or_intror eq_refl) (or_introl eq_refl)) u) as [bad|bad];
      discriminate. }
  split; apply opposite; intro k; apply e; [left|right]; exact k.
Qed.

Theorem local_law : LocalLaw.
Proof.
  intros n f. split.
  - intro h. apply toggle_if. intros p s len. exact (h p s len once spent).
  - intros h p s len x y z mix pick.
    assert (dec : {Endpoint x y z} + {~Endpoint x y z}).
    { unfold Endpoint, either, eqS.
      destruct x,y,z; first [left; now (left + right)|right; intros [e|e]; discriminate]. }
    destruct dec as [ok|bad]; [assumption|].
    destruct (proj1 (corner_law x y z) (conj mix bad)) as [ez cases].
    destruct (h p s len) as [a b]. unfold eqB in a,b.
    destruct cases as [[ex ey]|[ex ey]]; unfold eqS in ex,ey,ez; subst;
      unfold Pick, eqB, either in pick; rewrite a,b in pick;
      destruct (f (atCell p fresh s)); destruct pick; discriminate.
Qed.

Lemma light_split p x s :
  Light (atCell p x s) = flipB (Light p) (flipB (Used x) (Light s)).
Proof.
  unfold Light,atCell. induction p as [|y p ih].
  - reflexivity.
  - cbn [app foldBits]. rewrite ih.
    destruct (Used y), (foldBits Used p), (flipB (Used x) (foldBits Used s)); reflexivity.
Qed.

Theorem parity_law : ParityLaw.
Proof.
  intro n. apply (proj2 (local_law n Light)). intros p s _.
  unfold both,eqB. rewrite !light_split.
  destruct (Light p),(Light s); split; reflexivity.
Qed.

Lemma fixed n f (h : Toggle n f) p x s (len : InDesk n p s) :
  flipB (Light (atCell p x s)) (f (atCell p x s)) =
  flipB (Light (atCell p fresh s)) (f (atCell p fresh s)).
Proof.
  destruct (h p s len) as [a b].
  destruct (proj1 (local_law n Light) (parity_law n) p s len) as [c d].
  unfold eqB in *. destruct x; [reflexivity|rewrite a,c|rewrite b,d];
    destruct (Light (atCell p fresh s)), (f (atCell p fresh s)); reflexivity.
Qed.

Lemma normalize n f (h : Toggle n f) p s (len : length (p ++ s) = n) :
  flipB (Light (p ++ s)) (f (p ++ s)) =
  flipB (Light (p ++ zeros (length s))) (f (p ++ zeros (length s))).
Proof.
  revert p len. induction s as [|x s ih]; intros p len.
  - reflexivity.
  - assert (L : InDesk n p s).
    { unfold InDesk,eqN,size,atCell. rewrite length_app in *. exact len. }
    eapply eq_trans; [exact (fixed n f h p x s L)|].
    specialize (ih (p++[fresh])).
    rewrite <- !app_assoc in ih.
    cbn [app] in ih. apply ih. exact L.
Qed.

Lemma baseline n : Light (zeros n) = false.
Proof.
  induction n as [|k ih]; [reflexivity|].
  change (flipB false (Light (zeros k)) = false). now rewrite ih.
Qed.

Theorem class_law : ClassLaw.
Proof.
  intros n f. unfold iffP.
  split.
  - intros h xs len. unfold eqN,size in len.
    pose proof (normalize n f (proj1 (local_law n f) h) [] xs len) as e.
    cbn [app] in e. rewrite len,baseline in e.
    unfold eqB. destruct (Light xs), (f xs), (f (zeros n)); congruence || discriminate || reflexivity.
  - intro h. apply (proj2 (local_law n f)). intros p s len.
    assert (H : forall x, f (atCell p x s) =
      flipB (Light (atCell p x s)) (f (zeros n))).
    { intro x. apply h. unfold InDesk,eqN,size,atCell in *. rewrite length_app in *. exact len. }
    destruct (proj1 (local_law n Light) (parity_law n) p s len) as [a b].
    unfold eqB in a,b. unfold both,eqB. rewrite !H, a,b.
    destruct (Light (atCell p fresh s)), (f (zeros n)); split; reflexivity.
Qed.

Lemma no_keys f : Protected 0 f.
Proof.
  intros p s len. unfold InDesk,eqN,size,atCell in len.
  rewrite length_app in len. simpl in len. lia.
Qed.

Lemma sized n : InDesk (S n) [] (zeros n).
Proof. unfold InDesk,eqN,size,atCell,zeros. simpl. now rewrite repeat_length. Qed.

Theorem flat_law : FlatLaw.
Proof.
  intros [|n] b.
  - split; [reflexivity|intro; apply no_keys].
  - split; [intro h|discriminate].
    pose proof (proj1 (proj1 (local_law _ _) h [] (zeros n) (sized n))) as e.
    destruct b; discriminate.
Qed.

Theorem visits_law : VisitsLaw.
Proof.
  intros [|n].
  - split; [reflexivity|intro; apply no_keys].
  - split; [intro h|discriminate].
    pose proof (proj2 (proj1 (local_law _ _) h [] (zeros n) (sized n))) as e.
    change (flipB false (Visits (zeros n)) = notB (flipB false (Visits (zeros n)))) in e.
    destruct (Visits (zeros n)); discriminate.
Qed.

Theorem simultaneous_law : SimultaneousLaw.
Proof.
  intros f h.
  assert (e : forall x, f (pairOf x) = flipB (Light (pairOf x)) (f (zeros two))).
  { intro x. exact (proj1 (class_law _ _) h (pairOf x) eq_refl). }
  split.
  - split; [exact (conj (or_intror eq_refl) (or_introl eq_refl))|].
    intros [b|b]; discriminate.
  - unfold both, eqB. rewrite !e. split; reflexivity.
Qed.

Theorem forward_law : ForwardLaw.
Proof.
  intros n f. split.
  - intros h p s len. exact (h p s len once spent).
  - intro h. exact (proj2 (local_law n f) (toggle_if n f h)).
Qed.

Theorem anywhere_law : AnywhereLaw.
Proof.
  intros f p m s h.
  assert (e : forall x, f (Twins p m s x) =
    flipB (Light (Twins p m s x)) (f (zeros (size (Twins p m s fresh))))).
  { intro x. apply (proj1 (class_law _ _) h).
    unfold Twins,size,atCell,eqN. rewrite !length_app. simpl. now rewrite !length_app. }
  unfold both,eqB. rewrite !e. unfold Twins. rewrite !light_split.
  destruct (Light p),(Light m),(Light s); split; reflexivity.
Qed.
