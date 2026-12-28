From Stdlib Require Import Reals Lra Lia.
Require Import SixSamples Exchange FivePoints.
Open Scope R_scope.
Local Abbreviation Point := (Pt R).
Local Abbreviation Curve := (Poly R).
Local Abbreviation atP := (SixSamples.atP R Rplus Rmult).
Local Abbreviation update := (SixSamples.update R Rplus Rmult).
Local Abbreviation poly := (SixSamples.poly R).
Local Abbreviation x := (SixSamples.x R).
Local Abbreviation y := (SixSamples.y R).
Local Abbreviation pt := (SixSamples.pt R).
Local Abbreviation xp := (SixSamples.xp R Rplus).
Local Abbreviation yp := (SixSamples.yp R Rplus).
Local Abbreviation xm := (SixSamples.xm R Rminus).
Local Abbreviation ym := (SixSamples.ym R Rminus).
Local Abbreviation diag := (SixSamples.diag R Rplus).
Local Abbreviation ax := (SixSamples.ax R 1 Rplus Rmult).
Local Abbreviation ay := (SixSamples.ay R 1 Rplus Rmult).



Definition Room (S : Point -> Prop) :=
  exists p:Point, exists r:R, 0<r /\ forall z:Point,
    x p-r<x z /\ x z<x p+r /\ y p-r<y z /\ y z<y p+r -> S z.

Definition Fits (p q r s t u:Point) :=
  exists a:Curve, ~Vanishes a /\ Values a p q r s t u 0 0 0 0 0 0.

Theorem samples_law (S:Point->Prop) (room:Room S) :
    exists p:Point, exists h:R, 0<h /\ forall z,Sample p h z -> S z.
Proof.
  destruct room as [p [r [hr allow]]].
  exists p,(r/2). split. lra. intros z s. apply allow.
  destruct s as [-> | [-> | [-> | [-> | [-> |  ->]]]]]; unfold SixSamples.xp,SixSamples.xm,
    SixSamples.yp,SixSamples.ym,SixSamples.diag,SixSamples.pt,SixSamples.x,SixSamples.y;
    cbn [fst snd];repeat split;lra.
Qed.

Theorem next_law {p q r s t u:Point} (h:Basis p q r s t u)
    (S:Point->Prop) (room:Room S) : exists z:Point, S z /\ Basis q r s t u z.
Proof.
  destruct (samples_law S room) as [b [m [pos allow]]].
  destruct (exchange_law h b m pos) as [z [s1 h1]].
  exists z. exact (conj (allow _ s1) h1).
Qed.

Theorem six_law (A B C D E F:Point->Prop) (a:Room A) (b:Room B) (c:Room C)
    (d:Room D) (e:Room E) (f:Room F) :
    exists p q r s t u:Point, A p /\ B q /\ C r /\ D s /\ E t /\ F u /\ Basis p q r s t u.
Proof.
  destruct (next_law initial_law A a) as [p [p0 h1]].
  destruct (next_law h1 B b) as [q [q0 h2]].
  destruct (next_law h2 C c) as [r [r0 h3]].
  destruct (next_law h3 D d) as [s [s0 h4]].
  destruct (next_law h4 E e) as [t [t0 h5]].
  destruct (next_law h5 F f) as [u [u0 h6]].
  exists p,q,r,s,t,u. do 6 (split;[assumption|]). exact h6.
Qed.

Theorem obstruct_law (p q r s t u:Point) (h:Unique p q r s t u) : ~Fits p q r s t u.
Proof. intros [f [nz v]]. exact (nz (h f v)). Qed.

Theorem exact_law :
    (forall p q r s t:Point, Pass p q r s t) /\
    forall A B C D E F:Point->Prop, Room A -> Room B -> Room C -> Room D -> Room E -> Room F ->
    exists p q r s t u:Point, A p /\ B q /\ C r /\ D s /\ E t /\ F u /\ ~Fits p q r s t u.
Proof.
  split. exact five_law. intros A B C D E F a b c d e f.
  destruct (six_law A B C D E F a b c d e f)
    as [p [q [r [s [t [u [h [i [j [k [l [m n]]]]]]]]]]]].
  exists p,q,r,s,t,u. do 6 (split;[assumption|]). exact (obstruct_law _ _ _ _ _ _ (proj2 n)).
Qed.
