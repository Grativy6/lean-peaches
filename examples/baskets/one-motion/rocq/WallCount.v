From Stdlib Require Import ZArith Lia.
Open Scope Z_scope.
Definition Zed := Z.
Definition below (a b : Zed) := a<b.
Definition weak (a b : Zed) := a<=b.
Definition bothI (a b : Prop) := a /\ b.
Definition equalI (a b : Zed) := a=b.

Definition xStart : Zed :=
  1688076732.

Definition xStop : Zed :=
  1690286444.

Definition yStart : Zed :=
  -173241302.

Definition yStop : Zed :=
  -172337454.

Definition numX : Zed :=
  2209712.

Definition numY : Zed :=
  903848.

Definition total : Zed :=
  3113560.

Definition slotX (n : Zed) :=
  bothI (weak 0 n) (below n numX).

Definition slotY (n : Zed) :=
  bothI (weak numX n) (below n total).

Definition available (n : Zed) :=
  bothI (weak 0 n) (below n total).

Definition xCut (n : Zed) :=
  xStart + 1 + n.

Definition yCut (n : Zed) :=
  yStart + 1 + (n-numX).

Definition xRank (i : Zed) :=
  i - xStart - 1.

Definition yRank (i : Zed) :=
  i - yStart - 1 + numX.

Definition xInside (i : Zed) :=
  bothI (below (2000000*16389537) (i*19418)) (below (i*239698092) (2000000*202579217873)).

Definition yInside (i : Zed) :=
  bothI (below (2000000*(-8409999)) (i*97090)) (below (i*239698092) (2000000*(-20654479409))).

Definition dimensions : Prop :=
  bothI (equalI (xStop-xStart) numX) (bothI (equalI (yStop-yStart) numY) (equalI (numX+numY) total)).

Theorem count_law : dimensions.
Proof. unfold dimensions,bothI,equalI,total,numX,numY,xStart,xStop,yStart,yStop. lia. Qed.

Theorem x_law (i : Z) : xInside i <-> xStart<i /\ i<=xStop.
Proof. unfold xInside,bothI,below,xStart,xStop. lia. Qed.

Theorem y_law (i : Z) : yInside i <-> yStart<i /\ i<=yStop.
Proof. unfold yInside,bothI,below,yStart,yStop. lia. Qed.

Theorem split_law (n : Z) : available n <-> slotX n \/ slotY n.
Proof. unfold available,slotX,slotY,bothI,weak,below,numX,total. lia. Qed.

Theorem disjoint_law (n : Z) : slotX n -> slotY n -> False.
Proof. unfold slotX,slotY,bothI,weak,below. lia. Qed.

Theorem x_forward (n : Z) : slotX n -> xInside (xCut n) /\ xRank (xCut n)=n.
Proof. unfold slotX,xInside,xCut,xRank,xStart,numX,bothI,weak,below. lia. Qed.

Theorem y_forward (n : Z) : slotY n -> yInside (yCut n) /\ yRank (yCut n)=n.
Proof. unfold slotY,yInside,yCut,yRank,yStart,numX,total,bothI,weak,below. lia. Qed.

Theorem x_backward (i : Z) : xInside i -> slotX (xRank i) /\ xCut (xRank i)=i.
Proof. unfold slotX,xInside,xCut,xRank,xStart,numX,bothI,weak,below. lia. Qed.

Theorem y_backward (i : Z) : yInside i -> slotY (yRank i) /\ yCut (yRank i)=i.
Proof. unfold slotY,yInside,yCut,yRank,yStart,numX,total,bothI,weak,below. lia. Qed.
