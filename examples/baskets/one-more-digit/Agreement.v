From Stdlib Require Import ZArith Reals Lra Lia Bool List.
Require Import Guard Sweep BandCases Tilt Limit.
Import ListNotations.
Open Scope R_scope.
Local Abbreviation K := R.
Local Abbreviation Inside := (inside R Rle IZR).
Local Abbreviation Fits := (inBand R Rle IZR).
Local Abbreviation Locus := (Guard.Certified R 0 Rplus Rmult Rminus Rlt).
Local Abbreviation turn := (Guard.turn R Rmult Rminus).
Local Abbreviation lead := (Guard.lead R Rmult Rminus).
Open Scope Z_scope.

Definition testDelta (a b c d e : XY Zed) :=
  deltaQ Z Z.add Z.mul Z.sub (leadI a b c d e) (mix Z Z.mul Z.sub a b c d e) (tailQ Z Z.mul Z.sub a b c d e).

Definition discZ (a b c d e : XY Zed) :=
  testDelta (shiftZ a) (shiftZ b) (shiftZ c) (shiftZ d) (shiftZ e).

Definition admissible (p q r s t u v w m n : XY Zed) :=
  bothI (visits p u) (bothI (visits q v) (bothI (visits r w)
    (bothI (visits s m) (visits t n)))).

Open Scope R_scope.
Definition delta (a b c d e:XY K) :=
  deltaQ R Rplus Rmult Rminus (lead a b c d e) (mix R Rmult Rminus a b c d e) (tailQ R Rmult Rminus a b c d e).
Definition Certain (p q r s t u v w m n:XY Zed) :=
  forall a b c d e:XY K, low p u a -> high q v b -> low r w c -> high s m d -> low t n e ->
    Locus (shift a) (shift b) (shift c) (shift d) (shift e).
Local Abbreviation curve := (conic R Rplus Rmult Rminus).
Definition Elliptic (a b c d e:XY K) :=
  delta a b c d e < 0 /\ 0 < fullDet R Rplus Rmult Rminus a b c d e /\
  curve a b c d e a=0 /\ curve a b c d e b=0 /\ curve a b c d e c=0 /\
  curve a b c d e d=0 /\ curve a b c d e e=0.
Definition Rival (p q r s t u v w m n:XY Zed) :=
  exists a b c d e:XY K, low p u a /\ high q v b /\ low r w c /\ high s m d /\ low t n e /\
    Elliptic (shift a) (shift b) (shift c) (shift d) (shift e).

Theorem cast_height (u v w m n:XY Zed) :
  lead (shift (image u)) (shift (image v)) (shift (image w)) (shift (image m)) (shift (image n))
   = IZR (heightZ u v w m n).
Proof.
  unfold heightZ,shift,shiftZ,image,leadI,Guard.lead,firstW,secondW,Guard.turn,dx,dy,x,y,pairI,zx,zy.
  cbn [fst snd]. repeat first [rewrite minus_IZR|rewrite mult_IZR|rewrite plus_IZR]. reflexivity.
Qed.

Theorem cast_delta (u v w m n:XY Zed) :
  delta (shift (image u)) (shift (image v)) (shift (image w)) (shift (image m)) (shift (image n))
   = IZR (discZ u v w m n).
Proof.
  unfold discZ,testDelta,delta,deltaQ,leadI,mix,along,dk,tailQ,shiftZ,shift,image,Guard.lead,firstW,secondW,Guard.turn,dx,dy,x,y,pairI,zx,zy.
  cbn [fst snd]. repeat first [rewrite minus_IZR|rewrite mult_IZR|rewrite plus_IZR]. reflexivity.
Qed.

Theorem certain_law {p q r s t u v w m n:XY Zed} (ok:steady p q r s t)
    (insideCap:admissible p q r s t u v w m n) (win:(heightZ u v w m n < 0)%Z) :
    Certain p q r s t u v w m n.
Proof.
  destruct insideCap as [i [j [k [l h]]]]. intros a b c d e ha hb hc hd he.
  apply Sweep.signs_law.
  - exact (frame (proj1 ok) (proj1 ha) (proj1 hb) (proj1 hc) (proj1 hd) (proj1 he)).
  - pose proof (cap ok i j k l h ha hb hc hd he) as H. rewrite cast_height in H.
    exact (Rle_lt_trans _ _ _ H (IZR_lt _ _ win)).
Qed.

Theorem rival_law {p q r s t u v w m n:XY Zed} (ok:steady p q r s t)
    (insideCap:admissible p q r s t u v w m n) (loss:(discZ u v w m n < 0)%Z) :
    Rival p q r s t u v w m n.
Proof.
  destruct insideCap as [i [j [k [l h]]]].
  exists (image u),(image v),(image w),(image m),(image n).
  split. exact (conj (at_site i) (conj (Rle_refl _) (Rle_refl _))).
  split. exact (conj (at_site j) (conj (Rle_refl _) (Rle_refl _))).
  split. exact (conj (at_site k) (conj (Rle_refl _) (Rle_refl _))).
  split. exact (conj (at_site l) (conj (Rle_refl _) (Rle_refl _))).
  split. exact (conj (at_site h) (conj (Rle_refl _) (Rle_refl _))).
  split. rewrite cast_delta. exact (IZR_lt _ _ loss).
  split.
  - pose proof (frame (proj1 ok) (at_site i) (at_site j) (at_site k) (at_site l) (at_site h)) as ok0.
    destruct ok0 as [h1 [h2 [h3 [h4 [h5 [h6 [h7 h8]]]]]]].
    pose proof (Rmult_lt_0_compat _ _ h1 h2) as g. pose proof (Rmult_lt_0_compat _ _ h3 h4) as f.
    rewrite (determinant_law R 0 1 Rplus Rmult Rminus Ropp RTheory).
    unfold areaProduct,firstW,secondW. repeat (apply Rmult_lt_0_compat; [|first[assumption|lra]]). assumption.
  - exact (incidence_law R 0 1 Rplus Rmult Rminus Ropp RTheory _ _ _ _ _).
Qed.

Theorem conflict_law {p q r s t u v w m n:XY Zed} (loss:Rival p q r s t u v w m n) :
    ~ Certain p q r s t u v w m n.
Proof.
  destruct loss as [a [b [c [d [e [ha [hb [hc [hd [he [neg _]]]]]]]]]]].
  intro h. destruct (h a b c d e ha hb hc hd he) as [_ [_ [pos _]]]. unfold delta in neg. lra.
Qed.
