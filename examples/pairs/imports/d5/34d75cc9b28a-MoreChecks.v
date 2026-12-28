From Stdlib Require Import ZArith List Lia.
Require Import SevenDesk CutPairs.
Import ListNotations.
Open Scope Z_scope.

Definition separates (gs:list row) :=
  forall i j,(forall g,In g gs -> g i=g j) -> i=j.
Definition protectsAll (gs:list row) :=
  forall x q b c y z, possible x q b y -> possible x q c z ->
    (forall g, In g gs -> read g y=read g z) -> geometry y z.
Definition tinyTest (gs:list row) :=
  forall x q b c y z, realized y -> realized z -> possible x q b y -> possible x q c z ->
    (forall g, In g gs -> read g y=read g z) -> geometry y z.

Theorem necessary gs (h:tinyTest gs) : separates gs.
Proof.
  intros i j same.
  destruct (rivals i j) as [Y [Z [A [B [tie ans]]]]].
  apply tie. apply agreement;[apply balanced|apply balanced|].
  exact (h _ _ _ _ _ _ Y Z A B (fun g mem=>proj2 (ans g) (same _ mem))).
Qed.

Theorem sufficient gs (ok:separates gs) : protectsAll gs.
Proof.
  intros x q b c y z a h both.
  destruct (restore _ _ _ _ a) as [i [yi _]]. destruct (restore _ _ _ _ h) as [j [zj _]].
  intros k _. rewrite yi,zj.
  destruct (Z.eq_dec (total x) 0) as [zero|nz].
  - unfold bump;rewrite zero;destruct (eqSite k i),(eqSite k j);lia.
  - assert (e:i=j).
    { apply ok. intros g mem. pose proof (both _ mem) as E.
      rewrite (same_read _ _ _ yi),(same_read _ _ _ zj),!price in E. nia. }
    now rewrite e.
Qed.

Theorem price gs : protectsAll gs <-> separates gs.
Proof.
  split;[intros h;apply necessary;intros x q b c y z _ _;exact (h x q b c y z)|apply sufficient].
Qed.

Definition six := [mark 1 (-1) 0 0;mark 1 0 (-1) 0;mark 1 0 0 (-1);
  mark 0 1 (-1) 0;mark 0 1 0 (-1);mark 0 0 1 (-1)].
Definition three := [mark 0 1 (-2) 1;mark 1 (-2) 0 1;mark 1 (-2) 1 0].
Definition two := [mark 0 1 (-3) 2;mark 1 (-1) (-2) 2].
Definition one := [mark 1 (-2) (-2) 3].

Lemma peel i j (g:row) gs :
   (forall h,In h (g::gs) -> h i=h j) -> g i=g j /\ (forall h,In h gs -> h i=h j).
Proof. intro a. split;[apply a;left;reflexivity|intros h k;apply a;now right]. Qed.

Theorem examples : protectsAll six /\ protectsAll three /\ protectsAll two /\ protectsAll one.
Proof.
  refine (conj (sufficient _ _) (conj (sufficient _ _) (conj (sufficient _ _) (sufficient _ _)))).
  all: intros i j q;unfold six,three,two,one in q;
       repeat (apply peel in q;destruct q as [? q]); clear q;
       destruct i,j; try reflexivity; vm_compute in *;congruence.
Qed.
