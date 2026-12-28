From Stdlib Require Import Arith PeanoNat ZArith Lia Bool Ring List.
Require Import PolynomialRows SplitRows ThreeCorners Segment ScaledRows WordScale
               MixedTail SmallWeights RawPrefix ReadingLayer.
Require WordLifts FlatRoster.
Import ListNotations.
Open Scope Z_scope.
Require Import HeadDegree DiskBudget Peg Motion Selected.
Require Import LowTape ValueColumn LayerProbe ShortJet.

Definition evenRef := 7699581298329487665230.
Definition oddRef := 11189884633149093189691.
Definition good b g := (b=evenRef /\ g=5%nat) \/ (b=oddRef /\ g=1%nat).

Definition stamp p v i := fits v (atC p i) && negb (fits (S v) (atC p i)).
Lemma stamp_ok m p q v i (near:rows_near m p q) (lo:(v<m)%nat) :
    stamp p v i=true->preciseOrder v (atC q i).
Proof.
  unfold stamp. rewrite andb_true_iff,negb_true_iff. intros [u x]. split.
  - apply (close_div _ _ _ v (near i) ltac:(lia)),fits_ok;auto.
  - intro bad. apply (close_div _ _ _ (S v) (near i) lo) in bad.
    unfold fits,LowTape.cap in x. rewrite Z.land_ones in x by lia.
    change ((atC p i mod bits (S v)=?0)=false) in x. rewrite (proj2 (Z.mod_divide _ _ (nonzero (S v))) bad),Z.eqb_refl in x.
    discriminate.
Qed.

Definition inspect p g :=
    stamp p 281 0 && fits 219 (atC p 1) && stamp p (152+g) 2 && LayerProbe.test 152 3 p.
Definition anchor b g := inspect (measured b 284 36 138 8) g.

Record priceData (q:tape) (g:nat) := {
  fixed : preciseOrder 281 (atC q 0);
  quiet : (bits 219 | atC q 1);
  quadratic : preciseOrder (152+g) (atC q 2);
  cubic : edge 152 3 q
}.

Lemma interim p q g (hi:(g<=5)%nat) (eq:rows_near 284 p q) (ok:inspect p g=true) : priceData q g.
Proof.
  unfold inspect in ok.
  apply andb_true_iff in ok as [ok p3].
  apply andb_true_iff in ok as [ok p2].
  apply andb_true_iff in ok as [p0 p1].
  constructor.
  - exact (stamp_ok _ _ _ 281 O eq ltac:(lia) p0).
  - exact (proj1 (close_div _ _ _ 219 (eq 1%nat) ltac:(lia)) (fits_ok _ _ p1)).
  - exact (stamp_ok _ _ _ (152+g)%nat 2%nat eq ltac:(lia) p2).
  - refine (find_edge 152 3 _ _ (fun j=>lower 153 284 _ _ (eq j)) p3).
    lia.
Qed.

Local Opaque measured headrow.
Definition prices k g := priceData (headrow k 138 8 145) g.
Lemma inspect_ok k g (hi:(g<=5)%nat) (ok:anchor (Z.of_nat k) g=true) : prices k g.
Proof.
  unfold anchor in ok. unfold prices. exact (interim _ _ g hi (measured_ok k 284 36 138 8 ltac:(lia)) ok).
Qed.

Definition right_test b w v j :=
 let m:=(S v) in let c:=(S v/(S w)+1)%nat in
 LayerProbe.test v j (measured b m c (138+bits w) (S w)).
Lemma right_ok b w v j (pass:right_test (Z.of_nat b) w v j=true) :
    edge v j (headrow b (138+bits w) (S w) 145).
Proof.
  unfold right_test in pass.
  eapply (find_edge _ _);[|exact pass].
  apply measured_ok. pose proof (Nat.div_mod (S v) (S w) ltac:(lia)).
  pose proof (Nat.mod_upper_bound (S v) (S w) ltac:(lia)). nia.
Qed.
