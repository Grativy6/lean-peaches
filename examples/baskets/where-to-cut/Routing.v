From Stdlib Require Import Arith Bool List Lia.
Require Import RunNames LineItems Shortest Interval Position Quotes.

Definition paired {T : Type} (P Q : list T -> Prop) m tag := knows P Q m tag /\ knows Q P m tag.
Definition canPair {T : Type} (P Q : list T -> Prop) m n :=
  exists tag, Fits (m+1) n tag /\ paired P Q m tag.
Definition leastC (x y : nat) := Nat.min x y.

Definition Stretch : nat -> nat -> nat -> nat :=
fun m a b => minusC (plusC m one) (plusC a b)
.

Definition Extra : nat -> nat -> nat -> nat :=
fun m a b => leastC (minusC b a) (Stretch m a b)
.

Definition BothSlots : nat -> nat -> nat -> nat :=
fun m a b => plusC (Spaces m a b) (Extra m a b)
.

Definition part1 m a b i : {a<=i /\ i<b /\ i+b<=m}+{~(a<=i /\ i<b /\ i+b<=m)}.
Proof. destruct (le_dec a i),(lt_dec i b),(le_dec (i+b) m);first [left;lia|right;lia]. Defined.
Definition part2 m a b i : {b<=i /\ i+a<=m}+{~(b<=i /\ i+a<=m)}.
Proof. destruct (le_dec b i),(le_dec (i+a) m);first [left;lia|right;lia]. Defined.
Definition route m a b i :=
  if part1 m a b i then 1+(i-a)
  else if part2 m a b i then 1+Extra m a b+(i-b) else 0.
Definition cutOf m a b r :=
  if Nat.eq_dec r 0 then 0
  else if le_dec r (Extra m a b) then a+(r-1) else b+(r-1-Extra m a b).

Definition RouteLaw : Prop :=
allProblems (fun _ P Q a b => allN (fun m => allMap (fun tag =>
  iffP (paired P Q m tag) (both (MustSplit m a b tag) (MustSplit m b a tag)))))
.

Definition EitherLaw : Prop :=
allProblems (fun _ P Q a b => implies (leN a b)
  (allN (fun m => paired P Q m (route m a b))))
.

Definition SizeLaw : Prop :=
allProblems (fun _ P Q a b => implies (leN a b)
  (allN (fun m => allN (fun n =>
     iffP (canPair P Q m n) (leN (BothSlots m a b) n)))))
.

Definition WireLaw : Prop :=
allProblems (fun _ P Q a b => implies (leN a b)
  (allN (fun m => allN (fun k =>
    iffP (canPair P Q m (power k)) (leN (BothSlots m a b) (power k))))))
.

Definition BlindLaw : Prop :=
both (possible plate welded five two)
  (both (possible welded plate five two)
    (both (deny (canPair welded plate five two)) (canPair welded plate five three)))
.

Theorem route_law : RouteLaw.
Proof.
  intros T P Q a b p q m tag. unfold paired,iffP,both.
  now rewrite (tag_law _ _ _ _ _ p q m tag),(tag_law _ _ _ _ _ q p m tag).
Qed.
Lemma shares m a b i j (sorted:a<=b) (inside:Band m a b i \/ Band m b a i)
    (same:route m a b i=route m a b j) : i=j.
Proof.
  unfold Band,both,leN,plusC in inside.
  unfold route in same.
  destruct (part1 m a b i),(part1 m a b j);
    repeat match goal with
    | [ H : context [part2 ?m ?a ?b ?i] |- _ ] => destruct (part2 m a b i)
    end; unfold Extra,leastC,Stretch,minusC,plusC,one in *;lia.
Qed.

Theorem either_law : EitherLaw.
Proof.
  intros T P Q a b p q le m.
  apply (proj2 (route_law _ _ _ _ _ p q m _)). split.
  - intros i j here _ e. exact (shares _ _ _ i j le (or_introl here) e).
  - intros i j here _ e. exact (shares _ _ _ i j le (or_intror here) e).
Qed.
Lemma bounded m a b (le : a<=b) :
    Fits (m+1) (BothSlots m a b) (route m a b).
Proof.
  intros i _. unfold route,ltN,BothSlots,Spaces,Extra,leastC,Stretch,plusC,minusC,one.
  destruct (part1 m a b i). lia. destruct (part2 m a b i);lia.
Qed.
Lemma cut_of m a b r (pos:1<=a) (le:a<=b) (bound:r<BothSlots m a b) :
    cutOf m a b r <=m /\ route m a b (cutOf m a b r)=r /\
    (r=0 \/ Band m a b (cutOf m a b r) \/ Band m b a (cutOf m a b r)).
Proof.
  unfold route,cutOf,Band,both,leN,plusC.
  destruct (Nat.eq_dec r 0);[|destruct (le_dec r (Extra m a b))];
  repeat match goal with
    | [ |- context [part1 ?m ?a ?b ?i]] => destruct (part1 m a b i)
    | [ |- context [part2 ?m ?a ?b ?i]] => destruct (part2 m a b i)
  end;unfold BothSlots,Spaces,Extra,leastC,Stretch,plusC,minusC,one in *;lia.
Qed.

Theorem size_law : SizeLaw.
Proof.
  intros T P Q a b p q le m n. split.
  - intros [tag [fit h]]. destruct (proj1 (route_law _ _ _ _ _ p q m tag) h)as [l r].
    assert (apart : forall i j, Band m a b i \/ Band m b a i -> j<=m -> tag i=tag j -> i=j).
    { intros i j [e|e] v t. exact (l i j e v t). exact (r i j e v t). }
    apply (proj1 (capacity_law _ _)). exists (fun x=>tag (cutOf m a b x)). split.
    + intros i v. apply fit. unfold ltN. pose proof (proj1 (cut_of m a b i (proj1 p) le v)). lia.
    + apply (proj2 (label_law _ _)). intros i j u v e.
      destruct (cut_of m a b i (proj1 p) le u)as [x [xi y]].
      destruct (cut_of m a b j (proj1 p) le v)as [z [zj w]].
      change (tag (cutOf m a b i)=tag (cutOf m a b j)) in e.
      assert (eq : cutOf m a b i=cutOf m a b j).
      { destruct y as [l0|l1].
        - destruct w as [r0|r1]. now rewrite l0,r0.
          exact (eq_sym (apart _ _ r1 x (eq_sym e))).
        - exact (apart _ _ l1 z e). }
      rewrite eq,zj in xi. exact (eq_sym xi).
  - intro h. exists (route m a b). split.
    + intros i hi. exact (Nat.lt_le_trans _ _ _ (bounded m a b le i hi) h).
    + exact (either_law _ _ _ _ _ p q le m).
Qed.
Theorem wire_law : WireLaw.
Proof.
  intros T P Q a b p q le m k. exact (size_law _ _ _ _ _ p q le m (power k)).
Qed.
Theorem blind_law : BlindLaw.
Proof.
  pose proof (proj1 workshop_law)as p. pose proof (proj1 (proj2 workshop_law))as w.
  pose proof (size_law _ _ _ _ _ w p (Nat.le_succ_diag_r 2) 5)as count.
  split. exact (proj2 (buyer_law 5 2) (Nat.le_refl 2)).
  split. exact (proj2 (stamp_law _ _ _ _ _ w p 5 2) (Nat.le_refl 2)).
  split.
  - intro bad. pose proof (proj1 (count 2) bad)as e. change (3<=2)in e. lia.
  - exact (proj2 (count 3) (Nat.le_refl 3)).
Qed.
