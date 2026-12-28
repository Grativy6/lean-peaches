(* Any conflict must use a visible vertex of degree three.
   On the leafless side, removing some hidden adjacency creates a leaf. *)
From Stdlib Require Import List Arith Lia Bool.
Require Import Readers Neighbour VisibleRows.
Import ListNotations.
Section RadiusTwo.
Variable L:Labels.
Implicit Types (g h:Graph L) (o x y:V L).

Lemma unique g x : NoDup (near L g x).
Proof. apply NoDup_filter,once. Qed.
Lemma at_least g x : leaf L g=false -> 2<=deg L g x.
Proof.
  unfold leaf;rewrite Nat.eqb_neq. intros A.
  destruct (attained L g) as [y Y]. pose proof (nonempty L g y).
  pose proof (low L g x). unfold deg,near in *;lia.
Qed.
Lemma one_leaf g : leaf L g=true -> exists x,deg L g x=1.
Proof. unfold leaf;rewrite Nat.eqb_eq;intro H;rewrite <-H;apply attained. Qed.
Lemma opposite g h : clash L g h -> leaf L g<>leaf L h.
Proof. exact (proj1 (proper_iff _ _) (leaf_sufficient L 2 (le_n _)) g h). Qed.
Lemma touch g x d : touches L (near L g) d x=true <->
   exists y, adj L g x y=true /\ deg L g y=d.
Proof.
  unfold touches;rewrite existsb_exists;unfold deg. split.
  - intros [y [E D]];exists y;now rewrite <-step,<-Nat.eqb_eq.
  - intros [y [E D]];exists y;now rewrite step,Nat.eqb_eq.
Qed.
Lemma clean g o : leaf L g=false -> test L (near L g) o 1=false.
Proof.
  intro A. unfold test.
  assert (N:forall w, touches L (near L g) 1 w=false).
  { intro w;apply not_true_is_false;rewrite touch.
    intros [y [_ D]];pose proof (at_least _ y A);lia. }
  assert (X:filter (touches L (near L g) 1) (near L g o)=[]).
  { induction (near L g o);[reflexivity|]. cbn;now rewrite N. }
  now rewrite X.
Qed.

Lemma heavy g o : leaf L g=false -> qualifies L g o -> deg L g o=3.
Proof.
  intros A B. pose proof (cap L g o);pose proof (at_least _ o A).
  change (deg L g o<=3) in H.
  destruct (Nat.eq_dec (deg L g o) 2) as [E|E];[|lia].
  assert (T:filter (touches L (near L g) 2) (near L g o)=near L g o).
  { assert (R:forall w, In w (near L g o) -> touches L (near L g) 2 w=true).
    { intros w W;apply touch;exists o;split;[rewrite sym;apply step,W|assumption]. }
    revert R;induction (near L g o) as [|y ys I];intro R;[reflexivity|].
    cbn;rewrite (R y (or_introl eq_refl));f_equal;apply I;intros;apply R;now right. }
  unfold qualifies,test in B;rewrite T,Nat.eqb_eq in B;unfold deg in E;lia.
Qed.
Definition testable g o :=
   deg L g o=3 /\ qualifies L g o /\ forall x,dist L g o x<=2 -> 2<=deg L g x.
Lemma local_test g h o : same L g h o -> want L g o<>want L h o ->
  leaf L g=false -> leaf L h=true -> testable g o.
Proof.
  intros S W G H. rewrite <- !degree_test,G,H,<- (close_test _ _ _ _ 1 S),clean in W by exact G.
  assert (Q:qualifies L g o) by (unfold qualifies;apply not_false_is_true;assumption).
  split;[apply heavy;assumption|split;[exact Q|intros;apply at_least,G]].
Qed.
Lemma tested g h o : same L g h o -> want L g o<>want L h o ->
   testable g o.
Proof.
  intros S W. assert (C: clash L g h) by (exists o;auto).
  pose proof (opposite _ _ C).
  destruct (leaf L g) eqn:G,(leaf L h) eqn:J;try congruence.
  - assert (R:same L h g o) by (unfold same in *;congruence).
    destruct (local_test _ _ _ R (not_eq_sym W) J G) as [D [E A]].
    unfold testable,deg,qualifies. split.
    + rewrite (lists_same _ _ _ _ _ S ltac:(rewrite self;lia));exact D.
    + split;[rewrite (close_test _ _ _ _ _ S);exact E|].
      intros x X;rewrite (lists_same _ _ _ _ _ S X);apply A;rewrite <- (rows _ _ _ _ S x);exact X.
  - exact (local_test _ _ _ S W G J).
Qed.
End RadiusTwo.
