From Stdlib Require Import List Arith Bool Lia Permutation.
Require Import CutMenus Score10.
Import ListNotations.

(* A consecutive stretch in the original, already punctured row. *)
Definition cut m i xs := NoDup xs /\ exists a b,forall x,
    In x xs <-> present m i x /\ a<=x /\ x<=b.
Definition mark (z x:nat) := if z=?x then 1 else 0.
Definition remains m i xs := filter (fun x=>negb (existsb (Nat.eqb x) xs)) (row m i).
Definition retained m i xs w := score w (remains m i xs).
Definition same m i j xs ys := forall z,
    retained m i xs (mark z)=retained m j ys (mark z).
Definition collisionAt m bound := exists i j xs ys,
   i<>j /\ cut m i xs /\ cut m j ys /\ length xs<=bound /\ length ys<=bound /\ same m i j xs ys.

Lemma inside m i xs x : cut m i xs -> In x xs -> present m i x.
Proof. intros [_ [a [b s]]] t. apply s in t. tauto. Qed.
Lemma left_over m i xs x : In x (remains m i xs) <-> present m i x /\ ~In x xs.
Proof.
  unfold remains,present. rewrite filter_In,Bool.negb_true_iff,<-Bool.not_true_iff_false,existsb_exists.
  split;intros [u v];split;[assumption| |assumption|].
  - intro h. apply v. exists x. now rewrite Nat.eqb_refl.
  - intros [y [h e]]. apply Nat.eqb_eq in e. subst. contradiction.
Qed.
Lemma split_score m i xs : cut m i xs -> Permutation (remains m i xs++xs) (row m i).
Proof.
  intro h. assert (a:NoDup (row m i)) by (apply clean,clean,seq_NoDup).
  apply NoDup_Permutation.
  - apply NoDup_app;[apply NoDup_filter;exact a|exact (proj1 h)|].
    intros x u. apply left_over in u. exact (proj2 u).
  - exact a.
  - intro x. rewrite in_app_iff,left_over. split.
    + intros [[v _]|v];[exact v|exact (inside _ _ _ _ h v)].
    + intro r. destruct (in_dec Nat.eq_dec x xs);unfold present;tauto.
Qed.
Lemma app w xs ys : score w (xs++ys)=score w xs+score w ys.
Proof. induction xs;cbn [List.app score];lia. Qed.
Lemma order w xs ys : Permutation xs ys -> score w xs=score w ys.
Proof. intro h. induction h;cbn [score] in *;lia. Qed.
Lemma combined m i xs w : 2<=m -> cut m i xs ->
    retained m i xs w + (score w xs + amount w (m mod 10) i) = score w (full m).
Proof.
  intros l h. unfold retained. rewrite Nat.add_assoc,<-app,(order _ _ _ (split_score _ _ _ h)).
  exact (balance w _ i l).
Qed.
Theorem same_iff m i j xs ys : 2<=m -> cut m i xs -> cut m j ys ->
    (same m i j xs ys <-> forall z,score (mark z) xs+amount (mark z) (m mod 10) i =
       score (mark z) ys+amount (mark z) (m mod 10) j).
Proof.
  intros l a b. split;intros e z;specialize (e z);
   pose proof (combined _ _ _ (mark z) l a);pose proof (combined _ _ _ (mark z) l b);lia.
Qed.

Definition leftDigit h i := match i with A=>1 | B=>h | C=>2*h mod 10 end.
Definition rightDigit h i := match i with A=>4*h mod 10|B=>(3*h+1) mod 10|C=>(2*h+1) mod 10 end.
Lemma amount_split w h i : amount w h i = w (leftDigit h i)+w (rightDigit h i).
Proof. now destruct i. Qed.

Lemma disjoint h i j : phase h -> i<>j ->
  leftDigit h i<>rightDigit h i /\ leftDigit h i<>leftDigit h j /\
  leftDigit h i<>rightDigit h j /\ rightDigit h i<>leftDigit h j /\ rightDigit h i<>rightDigit h j.
Proof. intros [->|[->|[->| ->]]] e;destruct i,j;try contradiction;vm_compute;lia. Qed.
Lemma found ys z : 0<score (mark z) ys -> exists y,In y ys /\ y mod 10=z.
Proof.
  induction ys as [|a s ih];cbn [score];intro h;[lia|].
  unfold mark at 1 in h. destruct (Nat.eqb_spec z (a mod 10)).
  - exists a. split;[now left|now symmetry].
  - destruct (ih ltac:(lia)) as [y [a0 b]]. exists y. split;[now right|assumption].
Qed.
Lemma needed m i j xs ys z :
    2<=m -> cut m i xs -> cut m j ys -> same m i j xs ys ->
    (z=leftDigit (m mod 10) i \/ z=rightDigit (m mod 10) i) ->
    z<>leftDigit (m mod 10) j -> z<>rightDigit (m mod 10) j ->
    exists y,In y ys /\ y mod 10=z.
Proof.
  intros l a b h s n r. apply found.
  pose proof (proj1 (same_iff _ _ _ _ _ l a b) h z) as e.
  rewrite !amount_split in e. unfold mark at 2 3 5 6 in e.
  rewrite (proj2 (Nat.eqb_neq _ _) n),(proj2 (Nat.eqb_neq _ _) r) in e.
  destruct s as [-> | ->];rewrite Nat.eqb_refl in e;lia.
Qed.

Lemma both_needed m i j xs ys : 2<=m -> phase (m mod 10) -> i<>j ->
    cut m i xs -> cut m j ys -> same m i j xs ys ->
    exists u v,In u ys /\ In v ys /\ u mod 10=leftDigit (m mod 10) i /\
      v mod 10=rightDigit (m mod 10) i /\ u<>v.
Proof.
  intros l p e a b ok.
  destruct (disjoint _ _ _ p e) as [d [f [g [x y]]]].
  destruct (needed _ _ _ _ _ _ l a b ok (or_introl eq_refl) f g) as [u [s t]].
  destruct (needed _ _ _ _ _ _ l a b ok (or_intror eq_refl) x y) as [v [r k]].
  exists u,v. repeat split;try assumption;congruence.
Qed.

Lemma span m i xs x y : cut m i xs -> In x xs -> In y xs -> y+1<=x+length xs+2.
Proof.
  intros [_ [u [v e]]] a b. apply e in a,b. destruct b as [t p]. apply member in t.
  assert (sub:incl (seq x (y+1-x)) (lo m i::hi m i::xs)).
  { intros z h. apply in_seq in h. cbn [In]. rewrite e,member. lia. }
  pose proof (NoDup_incl_length (seq_NoDup _ _) sub) as r.
  rewrite length_seq in r. cbn [length] in r. lia.
Qed.
Lemma tight m i xs x y : cut m i xs -> In x xs -> In y xs ->
   (forall z,x<=z -> z<=y -> z<>lo m i /\ z<>hi m i) -> y+1<=x+length xs.
Proof.
  intros [_ [u [v e]]] a b f. apply e in a,b. destruct b as [t p]. apply member in t.
  assert (sub:incl (seq x (y+1-x)) xs).
  { intros z h. apply in_seq in h. rewrite e,member.
    pose proof (f z ltac:(lia) ltac:(lia)). lia. }
  pose proof (NoDup_incl_length (seq_NoDup _ _) sub) as r. rewrite length_seq in r. lia.
Qed.
Lemma need_four m i j xs ys : 2<=m -> m mod 10=2 -> i<>j ->
  cut m i xs -> cut m j ys -> same m i j xs ys -> (i=B \/ i=A /\ j=C) -> 4<=length ys.
Proof.
  intros l p n a b e m0.
  destruct (both_needed m i j xs ys l (or_introl p) n a b e) as [x [y [u [v [s [t d]]]]]].
  rewrite p in s,t.
  pose proof (span _ _ _ _ _ b u v). pose proof (span _ _ _ _ _ b v u).
  pose proof (Nat.div_mod x 10 ltac:(lia)) as f. pose proof (Nat.div_mod y 10 ltac:(lia)) as g.
  destruct m0 as [-> | [-> ->]].
  - change (x mod 10=2) in s. change (y mod 10=7) in t. lia.
  - change (x mod 10=1) in s. change (y mod 10=8) in t.
    destruct (le_dec 4 (length ys));[assumption|].
    assert (k:forall z,y<=z -> z<=x -> z<>lo m C /\ z<>hi m C).
    { intros z h1 h2. pose proof (Nat.div_mod m 10 ltac:(lia)). cbn [lo hi]. lia. }
    pose proof (tight _ _ _ _ _ b v u k). lia.
Qed.

Definition limit m := if m mod 10=?2 then 4 else 2.
Theorem lower_bound m n : 2<=m -> phase (m mod 10) -> collisionAt m n -> limit m<=n.
Proof.
  intros l p [i [j [xs [ys [ne [a [b [x [y e]]]]]]]]].
  unfold limit. destruct (Nat.eqb_spec (m mod 10) 2) as [r|r].
  - assert (h:i=B \/ i=A /\ j=C \/ j=B \/ j=A /\ i=C) by (destruct i,j;intuition congruence).
    assert (f:same m j i ys xs) by (intro z;symmetry;apply e).
    destruct h as [t|[t|h]].
    + exact (Nat.le_trans _ _ _ (need_four _ _ _ _ _ l r ne a b e (or_introl t)) y).
    + exact (Nat.le_trans _ _ _ (need_four _ _ _ _ _ l r ne a b e (or_intror t)) y).
    + exact (Nat.le_trans _ _ _ (need_four _ _ _ _ _ l r (not_eq_sym ne) b a f h) x).
  - destruct (both_needed m i j xs ys l p ne a b e) as [u [v [s [t [_ [_ d]]]]]].
    assert (M:incl [u;v] ys) by (intros z [<-|[<-|[]]];assumption).
    assert (N:NoDup [u;v]) by (repeat constructor;cbn;intuition congruence).
    exact (Nat.le_trans _ _ _ (NoDup_incl_length N M) y).
Qed.
