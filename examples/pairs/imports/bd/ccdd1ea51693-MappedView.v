(* Sight and observation equality transport through a relabeling, even
   though the stored neighbor lists are in the recipient's own order. *)
From Stdlib Require Import Arith List Lia Bool.
Require Import Readers Neighbour VisibleRows Names FixedObserver Realize SevenRoles
               TwoPatterns Places LocalTest StaticFace.
Import ListNotations.

Lemma deflect D L E g f : layout D L E g f ->
 forall x y n,route L (adj L g) x y n ->
   forall i j,f i=x -> f j=y -> route D E i j n.
Proof.
  intros [[I U] T] x y n R;induction R as [a|a b c d M P J].
  - intros i j A B;replace j with i by (apply I;congruence);constructor.
  - intros i j A B. destruct (U b) as [u Q].
    apply more with u;[rewrite <-T,A,Q;assumption|now apply J].
Qed.
Lemma straight D L E g f : layout D L E g f ->
  forall x y n,route D E x y n -> route L (adj L g) (f x) (f y) n.
Proof.
  intros [F T] x y n R;induction R;[constructor|].
  eapply more;[rewrite T;eassumption|assumption].
Qed.
Theorem depth D L E g f o H : layout D L E g f -> sight D E o H ->
   forall y,dist L g (f o) (f y)=H y.
Proof.
  intros F T y.
  destruct (climbs _ _ _ _ T y) as [m [W N]].
  pose proof (shortest L g _ _ _ (straight _ _ _ _ _ F _ _ _ W)).
  pose proof (deflect _ _ _ _ _ F _ _ _ (walk L g (f o) (f y)) o y eq_refl eq_refl) as D0.
  destruct T as [P [B _]].
  pose proof (bounds _ _ _ _ _ _ B D0);lia.
Qed.

Section Check.
Variable L:Labels.
Implicit Types (x y o:V L) (g:Graph L).
Lemma qualify_two g o x y : qualifies L g o -> x<>y ->
   adj L g o x=true -> adj L g o y=true ->
   deg L g x=2 -> deg L g y=2 -> adj L g x y=true -> False.
Proof.
  unfold qualifies,test;rewrite Nat.eqb_eq.
  intros Q D U V0 W T Z.
  assert (G:In x (filter (touches L (near L g) 2) (near L g o))).
  { rewrite filter_In,step,touch. split;[assumption|now exists y]. }
  assert (H:In y (filter (touches L (near L g) 2) (near L g o))).
  { rewrite filter_In,step,touch. split;[assumption|exists x;rewrite sym;auto]. }
  apply D;destruct (filter _ _) as [|t [|s l]];cbn in Q,G,H;try lia;intuition congruence.
Qed.
Theorem core_only k b f g o :
  layout (house k) L (net k A b) g f -> testable L g o ->
  exists r,core r=true /\ o=f (room k r).
Proof.
  intros T [D [Q U]]. destruct T as [F E]. destruct (proj2 F o) as [[r|i] X].
  - destruct (core r) eqn:K;[exists r;auto|].
    change (f (room k r)=o) in X. rewrite <-X,(at_degree _ _ _ _ _ (conj F E)) in D.
    change (valence k A b (room k r)=3) in D. rewrite gather in D.
    destruct r,b;try discriminate.
  - change (f (lane i)=o) in X;subst o.
    pose proof (at_degree _ _ _ _ _ (conj F E)) as G.
    rewrite G in D. change (valence k A b (lane i)=3) in D.
    rewrite count_lane in D. destruct (Nat.eqb_spec (num i) k) as [Y|Y];[|discriminate].
    assert (J:adj L g (f (lane i)) (f (room k End1))=true).
    { rewrite E;apply attach_iff;right;cbn;auto. }
    destruct b.
    + apply False_ind,(qualify_two g (f (lane i)) (f (room k End1)) (f (room k End2)) Q).
      * intro C;apply F in C;discriminate.
      * exact J.
      * rewrite E;apply attach_iff;right;cbn;auto.
      * rewrite G;exact (gather k A true End1).
      * rewrite G;exact (gather k A true End2).
      * rewrite E;reflexivity.
    + specialize (U (f (room k End1)) ltac:(apply first_ring in J;lia)).
      rewrite G in U.
      change (2<=valence k A false (room k End1)) in U.
      rewrite gather in U;vm_compute in U;lia.
Qed.
End Check.
