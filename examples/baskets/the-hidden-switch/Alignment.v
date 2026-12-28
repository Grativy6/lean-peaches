From Stdlib Require Import Arith Bool List Lia.
Require Import RunNames Retired CompleteTable Keep Roof Window Faces Radius Count Seven Courier Divider Seal.
Require Import LineItems Shortest Interval Position Quotes Routing Panel Grants Calibration.
Import ListNotations.
Require Import Columns Omissions Edges Bill Frontier Direct.
Require Import Fingerprint Partner Dispatch Calendar Switch TwoStates ThirtyOne Sight Mirror.
Require Import Links.
Definition flipIf (t b:bool) := if t then negb b else b.
Definition Orient : Table -> Seen -> Table :=
fun f v i b => f i (flipIf (v i) b)
.

Definition Delta : Seen -> Seen -> Seen :=
fun v w i => agreesBit (v i) (w i)
.

Definition Good : Table -> Seen -> Prop :=
fun f v => aware reserve reserve fortyTwo (Orient f v)
.


Definition edges (f:Table) (p:nat->nat->bool->bool->Prop) :=
  forall i j, i<43 -> j<43 -> classes i<>classes j -> forall b d, f i b=f j d -> p i j b d.
Definition consistentEdges f (v:Seen) :=
  edges f (fun i j b d => flipIf (v i) b<>flipIf (v j) d).
Definition fixedEdges f (d:Seen) := edges f (fun i j _ _=>d i=d j).
Definition decided f n x y :=
  forall v w, Agreed n x y v w -> (Good f v <-> Good f w).
Definition ValuesLaw : Prop :=
allTable (fun f => allSeen (fun v => TwoValues f (Orient f v)))
.

Definition ConstraintLaw : Prop :=
allTable (fun f => allSeen (fun v =>
    iffP (Good f v) (consistentEdges f v)))
.

Definition RelativeLaw : Prop :=
allTable (fun f => allSeen (fun v => allSeen (fun w =>
    implies (Good f v) (iffP (Good f w) (fixedEdges f (Delta v w))))))
.

Definition ScopeLaw : Prop :=
allTable (fun f => allN (fun n => allMap (fun x => allMap (fun y =>
  allSeen (fun start => implies (Good f start)
    (iffP (decided f n x y) (allSeen (fun d => implies (Quiet n x y d) (fixedEdges f d)))))))))
.

Definition BlindLaw : Prop :=
allTable (fun f => allSeen (fun v =>
  iffP (common reserve reserve fortyTwo f)
       (common reserve reserve fortyTwo (Orient f v))))
.

Lemma reverse_twice v b : flipIf v (flipIf v b)=b.
Proof. destruct v,b;reflexivity. Qed.
Theorem values_law : ValuesLaw.
Proof.
  intros f v i _. unfold eitherBits,both,eqN,Orient.
  destruct (v i). right. split;reflexivity. left. split;reflexivity.
Qed.
Theorem constraint_law : ConstraintLaw.
Proof.
  intros f v. split.
  - intros h i j l r ne b d hit same.
    apply ne. apply (proj1 (sections _) h i j l r (flipIf (v i) b)).
    unfold Orient. now rewrite reverse_twice,hit,same,reverse_twice.
  - intro h. apply (proj2 (sections _)).
    intros i j l r b e. destruct (Nat.eq_dec (classes i)(classes j)) as [z|z]. exact z.
    exfalso. apply (h i j l r z (flipIf (v i) b)(flipIf (v j) b) e).
    now rewrite !reverse_twice.
Qed.
Lemma preservation x y a b s t (start : flipIf x s<>flipIf y t) :
  flipIf a s<>flipIf b t <-> agreesBit x a=agreesBit y b.
Proof. destruct x,y,a,b,s,t;cbv [flipIf agreesBit negb Bool.eqb] in *;intuition congruence. Qed.
Theorem relative_law : RelativeLaw.
Proof.
  intros f v w ok. pose proof (proj1 (constraint_law f v) ok)as edge.
  apply (iff_trans (constraint_law f w)). split.
  - intros good i j l r z b d e.
    exact (proj1 (preservation _ _ _ _ _ _ (edge i j l r z b d e)) (good i j l r z b d e)).
  - intros test i j l r z b d e.
    exact (proj2 (preservation _ _ _ _ _ _ (edge i j l r z b d e)) (test i j l r z b d e)).
Qed.
Theorem scope_law : ScopeLaw.
Proof.
  intros f n x y start ok. split.
  - intros exactTest d silent.
    pose (w:=fun i=> if d i then start i else negb (start i)).
    assert (id : forall i, agreesBit (start i) (w i)=d i).
    { intro i. unfold w. destruct (d i),(start i);reflexivity. }
    assert (same: Agreed n x y start w).
    { intros k h. apply (proj2 (square _ _ _ _)).
      rewrite !id. exact (silent k h). }
    pose proof (proj1 (relative_law f start w ok) (proj1 (exactTest start w same) ok))as eq.
    intros i j l r bad b a e. rewrite <-(id i),<-(id j).
    exact (eq i j l r bad b a e).
  - intros test v w same.
    assert (quiet:Quiet n x y (Delta v w)).
    { intros k h. exact (proj1 (square _ _ _ _) (same k h)). }
    assert (rev:Quiet n x y (Delta w v)).
    { intros k h. exact (proj1 (square _ _ _ _) (eq_sym (same k h))). }
    split.
    + intro h. exact (proj2 (relative_law f v w h) (test _ quiet)).
    + intro h. exact (proj2 (relative_law f w v h) (test _ rev)).
Qed.
Theorem blind_law : BlindLaw.
Proof. intros f v. exact (invariance_law f _ (values_law f v)). Qed.
