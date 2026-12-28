From Stdlib Require Import Arith PeanoNat ZArith Lia Bool Ring List.
Require Import PolynomialRows SplitRows ThreeCorners Segment ScaledRows WordScale
               MixedTail SmallWeights RawPrefix ReadingLayer.
Require WordLifts FlatRoster.
Import ListNotations.
Open Scope Z_scope.
Require Import HeadDegree DiskBudget ShortJet.

(* Translate a polynomial by one before the next doubling of the input. *)
Fixpoint move (p:tape) : tape :=
  match p with
  | []=>[]
  | x::xs=>let q:=move xs in blend [x] (blend q (0::q))
  end.

Lemma move0 p : atC (move p) O=atC p O+atC (move (tl p)) O.
Proof.
  destruct p as [|x xs];[reflexivity|]. cbn [move tl]. rewrite !blend_at.
  change (x+(atC (move xs) O+0)=x+atC (move xs) O);ring.
Qed.
Lemma move1 p j : atC (move p) (S j)=atC (move (tl p)) (S j)+atC (move (tl p)) j.
Proof.
  destruct p as [|x xs];[rewrite !void;reflexivity|]. cbn [move tl]. rewrite !blend_at.
  change (atC [] j+(atC (move xs) (S j)+atC (move xs) j)=
   atC (move xs) (S j)+atC (move xs) j). rewrite void;ring.
Qed.
Lemma blend_move p q j : atC (move (blend p q)) j=atC (move p) j+atC (move q) j.
Proof.
  revert q j. induction p as [|x p ih];intros q j.
  - cbn [blend move]. rewrite void;ring.
  - destruct q as [|y q];[cbn [blend];change (atC (move (x::p)) j=atC (move (x::p)) j+atC [] j);rewrite void;ring|].
    destruct j.
    + rewrite (move0 (blend _ _)),(move0 (x::p)),(move0 (y::q)),blend_at. change (tl (blend (x::p) (y::q))) with (blend p q).
      cbn [tl]. rewrite ih;ring.
    + rewrite (move1 (blend _ _)),(move1 (x::p)),(move1 (y::q)). change (tl (blend (x::p) (y::q))) with (blend p q).
      cbn [tl]. rewrite !ih;ring.
Qed.
Lemma scale_move p c j : atC (move (scaled c p)) j=c*atC (move p) j.
Proof.
  revert j. induction p as [|x p ih];intro j.
  - change (atC [] j=c*atC [] j). rewrite void;ring.
  - destruct j.
    + rewrite (move0 (scaled _ _)),(move0 (x::p)),scale_at. change (tl (scaled c (x::p))) with (scaled c p).
      cbn [tl]. rewrite ih;ring.
    + rewrite (move1 (scaled _ _)),(move1 (x::p)). change (tl (scaled c (x::p))) with (scaled c p).
      cbn [tl]. rewrite !ih;ring.
Qed.

Lemma linear0 a d i p :
  atC (move (liftX a d i p)) O=(a+bits d-Z.of_nat i)*atC (move p) O.
Proof.
  unfold liftX. rewrite blend_move,scale_move,move0 with (p:=0::scaled (bits d) p).
  cbn [tl]. change (atC (0::scaled (bits d) p) O) with 0. rewrite scale_move;ring.
Qed.
Lemma linear1 a d i p j :
  atC (move (liftX a d i p)) (S j)=
    (a+bits d-Z.of_nat i)*atC (move p) (S j)+bits d*atC (move p) j.
Proof.
  unfold liftX. rewrite blend_move,scale_move,move1 with (p:=0::scaled (bits d) p).
  cbn [tl]. rewrite !scale_move;ring.
Qed.

Lemma move_unit j : atC (move [1]) j=atC [1] j.
Proof. destruct j;[reflexivity|]. rewrite move1;cbn [tl move].
  change (atC [] (S j)+atC [] j=atC [] j). rewrite !void;reflexivity.
Qed.
Lemma move_base a d i j : atC (move (base a d i)) j=atC (base (a+bits d) d i) j.
Proof.
  revert j. induction i as [|i ih];intro j;[apply move_unit|].
  cbn [base]. destruct j;[rewrite linear0,first|rewrite linear1,ReadingLayer.next];rewrite !ih;reflexivity.
Qed.
Lemma move_row k a d i j : atC (move (headrow k a d i)) j=atC (headrow k (a+bits d) d i) j.
Proof.
  revert j. induction i as [|i ih];intro j;[apply move_unit|].
  cbn [headrow]. rewrite blend_move,blend_at,scale_move,scale_at,move_base.
  destruct j;[rewrite linear0,first|rewrite linear1,ReadingLayer.next];rewrite !ih;reflexivity.
Qed.

Definition stretch (p r:tape) := forall i,atC r i=bits i*atC p i.
Lemma left k a d n : stretch (headrow k a d n) (headrow k a (S d) n).
Proof.
  intros j. rewrite <-Nat.add_1_r.
  rewrite (row_stepper 1 k a d n j),Nat.mul_1_l. reflexivity.
Qed.
Lemma right k a d n : stretch (move (headrow k a d n)) (headrow k (a+bits d) (S d) n).
Proof. intro i. rewrite move_row. apply left. Qed.
