From Stdlib Require Import Arith Bool List Lia.
Require Import RunNames Retired CompleteTable Keep Roof Window Faces Radius Count Seven Courier Divider Seal.
Require Import LineItems Shortest Interval Position Quotes Routing Panel Grants Calibration.
Import ListNotations.
Require Import Switch.

Definition selectMode (s:Seen)(f:Table) : Label := fun i=>f i (s i).
Definition fixedMode b (f:Table) : Label := fun i=>f i b.
Definition aware {T:Type} (P Q:list T->Prop) m (f:Table) := forall b,knows P Q m (fixedMode b f).
Definition common {T:Type} (P Q:list T->Prop) m (f:Table) :=
  exists read:list T->nat->Prop, forall xs:list T,length xs=m ->
    forall i,i<=m->forall b, (read xs (f i b)<->success P Q xs i).
Definition supply {T:Type} (P Q:list T->Prop) m w slots :=
  exists f,Within (S m) slots f /\ Changes (S m) w f /\ common P Q m f.

Definition BandLaw : Prop :=
allN (fun m => allN (fun a => allN (fun b => implies (leN one a)
   (Covered (successor m) (Spaces m a b) (Cell m a b)))))
.

Definition CommonLaw : Prop :=
allProblems (fun _ P Q a b => allN (fun m => allTable (fun f =>
   iffP (common P Q m f) (Blind (successor m) (Cell m a b) f))))
.

Definition OrderLaw : Prop :=
allProblems (fun _ P Q _ _ => allN (fun m => allTable (fun f =>
   iffP (common P Q m f) (allSeen (fun s => knows P Q m (selectMode s f))))))
.

Definition CostLaw : Prop :=
allProblems (fun _ P Q a b => allN (fun m => allSeen (fun w => allN (fun slots =>
   iffP (supply P Q m w slots)
     (leN (Size (successor m) (Spaces m a b) (Cell m a b) w) slots)))))
.

Definition SeparateLaw : Prop :=
allProblems (fun _ P Q a b => allN (fun m => allTable (fun f =>
  iffP (aware P Q m f) (allB (fun b0 => MustSplit m a b (fixedMode b0 f))))))
.

Theorem band_law : BandLaw.
Proof.
  intros m a b pos. change(1<=a) in pos. split.
  - intros i l. change (i<S m)in l. unfold ltN,Cell,ifBoth,Spaces,plusC,minusC,one,zero.
    destruct ((a<=?i) && (i+b<=?m))eqn:e.
    + apply andb_true_iff in e. destruct e as [u v]. apply Nat.leb_le in u. apply Nat.leb_le in v. lia.
    + lia.
  - intros j l. destruct (seat m a b j l) as [bound eq].
    exists (IndexAt a j). split. change (IndexAt a j<S m). lia.
    unfold eqN,Cell,ifBoth,plusC,minusC,one,zero.
    destruct eq as [[z zz]|[active y]].
    + rewrite zz. assert (e:(a<=?0)=false)by(apply Nat.leb_gt;lia).
      rewrite e. exact (eq_sym z).
    + change(a<=IndexAt a j /\ IndexAt a j+b<=m)in active.
      assert(e: (a<=?IndexAt a j) && (IndexAt a j+b<=?m)=true)by
        (apply andb_true_iff;split;apply Nat.leb_le;lia).
      rewrite e. lia.
Qed.

Lemma all_sections {T:Type} {P Q:list T->Prop} {a b}
    (p:Price P a) (u:Price Q b) m f
    (each:forall s,knows P Q m (selectMode s f)) :
    Blind (S m) (Cell m a b) f.
Proof.
  intros i j x y l v eq. change(i<S m)in l. change(j<S m)in v.
  change(f i x=f j y)in eq.
  destruct (Nat.eq_dec i j)as [same|same]. now subst j.
  pose (s:=fun k=>if Nat.eq_dec k i then x else y).
  pose proof (proj1 (tag_law _ _ _ _ _ p u m _) (each s))as law.
  assert (e:selectMode s f i=selectMode s f j)by
    (unfold selectMode,s;destruct (Nat.eq_dec i i),(Nat.eq_dec j i);congruence).
  assert (noI:~Band m a b i)by (intro h;apply same;apply (law i j h);[unfold leN;lia|exact e]).
  assert (noJ:~Band m a b j)by (intro h;apply same;symmetry;apply (law j i h);[unfold leN;lia|exact (eq_sym e)]).
  unfold eqN,Cell,ifBoth.
  assert (no:forall k, ~Band m a b k->(a<=?k) && (plusC k b<=?m)=false).
  { intros k h. destruct ((a<=?k) && (plusC k b<=?m))eqn:d. 2:reflexivity.
    rewrite andb_true_iff,!Nat.leb_le in d. contradiction. }
  now rewrite (no i noI),(no j noJ).
Qed.

Theorem common_law : CommonLaw.
Proof.
  intros T P Q a b p u m f. split.
  - intros [r ok]. apply (all_sections p u m f).
    intro s. exists r. intros xs l i t. exact (ok xs l i t (s i)).
  - intro h. destruct (proj2 (read_law _ _ _) h)as [decode y].
    destruct (proj2 (rank_law _ _ _ _ _ p u m))as [r ok].
    exists (fun xs tag=>r xs (decode tag)).
    intros xs len i l state.
    assert(eq:decode (f i state)=Cell m a b i)by exact(y i ltac:(change(i<S m);lia) state).
    rewrite eq. exact (ok xs len i l).
Qed.
Theorem order_law : OrderLaw.
Proof.
  intros T P Q a b p u m f. split.
  - intros [r h] s. exists r. intros xs l i t. exact (h xs l i t (s i)).
  - intro each. exact (proj2 (common_law _ _ _ _ _ p u m f) (all_sections p u m f each)).
Qed.
Theorem cost_law : CostLaw.
Proof.
  intros T P Q a b p u m w slots.
  pose proof (symbols_law _ _ _ w slots (band_law m a b (proj1 p)))as price.
  split.
  - intros [f [l [h ok]]]. apply (proj1 price). exists f.
    exact (conj l (conj h (proj1 (common_law _ _ _ _ _ p u m f) ok))).
  - intro lim. destruct (proj2 price lim)as [f [l [h ok]]].
    exists f. exact (conj l (conj h (proj2 (common_law _ _ _ _ _ p u m f) ok))).
Qed.
Theorem separate_law : SeparateLaw.
Proof.
  intros T P Q a b p u m f. split.
  - intros h state. exact (proj1 (tag_law _ _ _ _ _ p u m _) (h state)).
  - intros h state. exact (proj2 (tag_law _ _ _ _ _ p u m _) (h state)).
Qed.
