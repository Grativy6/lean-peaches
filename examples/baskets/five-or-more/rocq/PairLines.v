From Stdlib Require Import ZArith Lia Ring.
Open Scope Z_scope.
Definition Point := (Z*Z)%type.
Definition Line := (Z*(Z*Z))%type.
Definition point (x y:Z) : Point := (x,y).
Definition line (a b c:Z) : Line := (a,(b,c)).
Definition x (p:Point) := fst p.
Definition y (p:Point) := snd p.
Definition a (l:Line) := fst l.
Definition b (l:Line) := fst (snd l).
Definition c (l:Line) := snd (snd l).
Definition choose (i j:Z) (l r:Line) := if Z.eq_dec i j then l else r.

Definition lineOf (p q : Point) :=
  choose (x p) (x q) (line 1 0 (0-2*x p))
   (line (y p-y q) (x q-x p) (2*(x p*y q-x q*y p))).

Definition through (l : Line) (p : Point) :=
  a l*(2*x p) + b l*(2*y p) + c l.

Definition qA (l r : Line) :=
  a l*a r.

Definition qB (l r : Line) :=
  a l*b r+b l*a r.

Definition qC (l r : Line) :=
  b l*b r.

Definition qD (l r : Line) :=
  a l*c r+c l*a r.

Definition qE (l r : Line) :=
  b l*c r+c l*b r.

Definition qF (l r : Line) :=
  c l*c r.

Definition quadratic (l r : Line) (p : Point) :=
  qA l r*(2*x p)*(2*x p)+qB l r*(2*x p)*(2*y p)+qC l r*(2*y p)*(2*y p) +
    qD l r*(2*x p)+qE l r*(2*y p)+qF l r.

Definition test (l r : Line) :=
  qA l r*qE l r*qE l r - qB l r*qD l r*qE l r + qC l r*qD l r*qD l r +
    (qB l r*qB l r-4*qA l r*qC l r)*qF l r.

Definition Actual (l:Line) := a l<>0 \/ b l<>0.
Definition Live (l r:Line) := qA l r<>0 \/ qB l r<>0 \/ qC l r<>0.

Theorem line_law (p q:Point) :
    Actual (lineOf p q) /\ through (lineOf p q) p=0 /\ through (lineOf p q) q=0.
Proof.
  unfold Actual,through,lineOf,choose. destruct (Z.eq_dec (x p) (x q));cbn [a b c line fst snd];
    split;[lia|split;nia|lia|split;nia].
Qed.

Theorem product_law (l r:Line) (p:Point) :
    quadratic l r p = through l p * through r p.
Proof. unfold quadratic,through,qA,qB,qC,qD,qE,qF. ring. Qed.

Theorem singular_law (l r:Line) : test l r=0.
Proof. unfold test,qA,qB,qC,qD,qE,qF. ring. Qed.

Theorem nonzero_law (l r:Line) (p:Actual l) (q:Actual r) : Live l r.
Proof.
  unfold Actual in p,q. unfold Live,qA,qB,qC.
  destruct (Z.eq_dec (a l) 0), (Z.eq_dec (a r) 0);nia.
Qed.

Theorem four_law (p q r s:Point) :
    exists l m:Line, Live l m /\ test l m = 0 /\ quadratic l m p=0 /\
      quadratic l m q=0 /\ quadratic l m r=0 /\ quadratic l m s=0.
Proof.
  destruct (line_law p q) as [ok [v w]]. destruct (line_law r s) as [ok2 [j k]].
  exists (lineOf p q),(lineOf r s). split. apply nonzero_law;assumption.
  split. apply singular_law. rewrite !product_law,v,w,j,k. repeat split;ring.
Qed.
