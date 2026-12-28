From Stdlib Require Import ZArith Ring Lia Bool.
Open Scope Z_scope.
Definition Num := Z.
Definition ltN := Z.ltb.
Definition leN := Z.leb.
Definition bothB := andb.
Definition Curve := (Z*(Z*(Z*(Z*(Z*Z)))))%type.
Definition conic (a b c d e f : Num) : Curve := (a,(b,(c,(d,(e,f))))).
Definition aa (p : Curve) := fst p.
Definition bb (p : Curve) := fst (snd p).
Definition cc (p : Curve) := fst (snd (snd p)).
Definition dd (p : Curve) := fst (snd (snd (snd p))).
Definition ee (p : Curve) := fst (snd (snd (snd (snd p)))).
Definition ff (p : Curve) := snd (snd (snd (snd (snd p)))).

Definition original : Curve :=
  conic 290 (-1623) (-245) (-198825) 274110 (-131857839).

Definition rival : Curve :=
  conic (-284039262010000) (-1070470000000000) (-25440000000000000)
    5562384214312451800 (-16143578182700000000) (-5778266635398730000881).

Definition value (c : Curve) (x y z : Num) :=
  (aa c*x+bb c*y+dd c*z)*x + (cc c*y+ee c*z)*y + ff c*z*z.

Definition polar (c : Curve) (x y u v z : Num) :=
  2*aa c*x*u + bb c*(x*v+u*y) + 2*cc c*y*v + (dd c*(x+u)+ee c*(y+v)+2*ff c*z)*z.

Definition leftX (a m b v : Num) :=
  2*(a*v+b)+m.

Definition rowY (m v : Num) :=
  m*(2*v+1).

Definition ends (c : Curve) (x y u v z : Num) :=
  bothB (ltN (value c x y z) 0) (bothB (ltN (value c u v z) 0) (ltN (polar c x y u v z) 0)).

Definition starts (c : Curve) (x y u v z : Num) :=
  bothB (ltN 0 (value c x y z)) (bothB (ltN 0 (value c u v z)) (ltN 0 (polar c x y u v z))).

Definition straddles (c : Curve) (x y u v z : Num) :=
  bothB (ends c x y u v z) (starts c (x+2) y (u+2) v z).

Definition strip (k l h a m b : Num) :=
  bothB (ltN l h) (bothB (ltN 0 m) (bothB (ltN 0 a)
    (bothB (leN (838*(2*k*m)) (leftX a m b l))
    (bothB (leN (leftX a m b h+2) (852*(2*k*m)))
    (bothB (straddles original (leftX a m b l) (rowY m l) (leftX a m b h) (rowY m h) (2*k*m))
           (straddles rival (leftX a m b l) (rowY m l) (leftX a m b h) (rowY m h) (2*k*m))))))).

Inductive Cover : Type :=
  | leaf (a m b : Num)
  | join (j : Num) (first last : Cover).

Fixpoint check (k l h : Num) (t:Cover) : bool :=
  match t with
  | leaf a m b => strip k l h a m b
  | join j first last => bothB (check k l j first) (check k (j+1) h last)
  end.

Definition onGrid (k u v:Num) :=
  838*(2*k) <= 2*u+1 /\ 2*u+1 <= 852*(2*k) /\
  (-89)*(2*k) <= 2*v+1 /\ 2*v+1 <= (-84)*(2*k).

Definition aligned (k u v:Num) :=
  (value original (2*u+1) (2*v+1) (2*k) < 0 /\ value rival (2*u+1) (2*v+1) (2*k) < 0) \/
  (0 < value original (2*u+1) (2*v+1) (2*k) /\ 0 < value rival (2*u+1) (2*v+1) (2*k)).

Definition rows (k v:Num) :=
  (-86620651)*k - 1500000 <= 1000000*v /\ 1000000*v <= (-86168726)*k + 500000.
