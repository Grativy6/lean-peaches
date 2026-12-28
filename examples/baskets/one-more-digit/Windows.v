From Stdlib Require Import ZArith Reals Lra Lia Bool List.
Require Import Guard Sweep BandCases Tilt Limit Agreement Decisions.
Import ListNotations.
Open Scope R_scope.
Local Abbreviation K := R.
Local Abbreviation Inside := (inside R Rle IZR).
Local Abbreviation Fits := (inBand R Rle IZR).
Local Abbreviation Locus := (Guard.Certified R 0 Rplus Rmult Rminus Rlt).
Local Abbreviation turn := (Guard.turn R Rmult Rminus).
Local Abbreviation lead := (Guard.lead R Rmult Rminus).
Open Scope Z_scope.

Definition upWall (k u n : Zed) :=
  bothI (sideI 0 k) (bothI (sideI (u-k) n) (sideI n (u+k+1))).

Definition downWall (k u n : Zed) :=
  bothI (sideI 0 k) (bothI (sideI (u-k-1) n) (sideI n (u+k))).

Definition oldBand (k u : Zed) :=
  iv (u-k) (u+k).

Definition denominator (j : Zed) :=
  1324473818080 * 10000000000000 * 10000000000000 - 620267928 * 10000000000000 * j - 988036 * j * j.

Definition xFromTime (j : Zed) :=
  1117906717836720 * 10000000000000 * 10000000000000 + 938082390840 * 10000000000000 * j + 220085019 * j * j.

Definition yFromTime (j : Zed) :=
  (0-114726784278288) * 10000000000000 * 10000000000000 + 652213807728 * 10000000000000 * j - 119305347 * j * j.

Definition roundedB (j scale nt tick : Zed) :=
  joinB (belowZ ((tick-1) * denominator j) (2 * scale * nt)) (belowZ (2 * scale * nt) ((tick+1) * denominator j)).

Definition scaleB (j scale : Zed) (u : XY Zed) :=
  joinB (roundedB j scale (xFromTime j) (zx u)) (roundedB j scale (yFromTime j) (zy u)).

Definition legalB (k t : Zed) :=
  joinB (belowZ (0-k) t) (atleastZ t k).

Definition wallsB (k signX : Zed) (o f : XY Zed) :=
  joinB (legalB k (signX * (zx f - k * zx o))) (legalB k ((0-signX) * (zy f - k * zy o))).

Definition testedB (j scale k s : Zed) (o f : XY Zed) :=
  joinB (belowZ 0 (denominator j)) (joinB (scaleB j scale o) (joinB (scaleB j (scale*k) f) (wallsB k s o f))).

Definition calB (scale k a b c d e : Zed) (o f : Deck) :=
  joinB (testedB a scale k 1 (pick0 o) (pick0 f))
   (joinB (testedB b scale k (-1) (pick1 o) (pick1 f))
    (joinB (testedB c scale k 1 (pick2 o) (pick2 f))
     (joinB (testedB d scale k (-1) (pick3 o) (pick3 f))
             (testedB e scale k 1 (pick4 o) (pick4 f))))).

Theorem upper_law {k u n : Zed} {r:K} (s:upWall k u n) (h:Fits (unitBox n) r) :
    Fits (oldBand k u) r <-> (n=u+k -> (r<=IZR n)%R).
Proof.
  unfold upWall,bothI,sideI in s.
  change ((IZR (n-1)<=r)%R /\ (r<=IZR (n+1))%R) in h.
  change ((IZR (u-k)<=r)%R /\ (r<=IZR (u+k))%R <-> (n=u+k -> (r<=IZR n)%R)).
  split. intros [_ H] e. rewrite e. exact H.
  intro g. split.
  - eapply Rle_trans. 2:exact (proj1 h). apply IZR_le. lia.
  - destruct (Z.eq_dec n (u+k)) as [e|e]. rewrite <-e. exact (g e).
    eapply Rle_trans. exact (proj2 h). apply IZR_le. lia.
Qed.

Theorem lower_law {k u n : Zed} {r:K} (s:downWall k u n) (h:Fits (unitBox n) r) :
    Fits (oldBand k u) r <-> (n=u-k -> (IZR n<=r)%R).
Proof.
  unfold downWall,bothI,sideI in s.
  change ((IZR (n-1)<=r)%R /\ (r<=IZR (n+1))%R) in h.
  change ((IZR (u-k)<=r)%R /\ (r<=IZR (u+k))%R <-> (n=u-k -> (IZR n<=r)%R)).
  split. intros [H _] e. rewrite e. exact H.
  intro g. split.
  - destruct (Z.eq_dec n (u-k)) as [e|e]. rewrite <-e. exact (g e).
    eapply Rle_trans. 2:exact (proj1 h). apply IZR_le. lia.
  - eapply Rle_trans. exact (proj2 h). apply IZR_le. lia.
Qed.

Theorem align_law (k o n:Zed) (hk:0<k):
  (legalB k (1*(n-k*o))=true <-> upWall k (k*o) n) /\
  (legalB k ((-1)*(n-k*o))=true <-> downWall k (k*o) n).
Proof. unfold legalB,joinB,belowZ,atleastZ,upWall,downWall,bothI,sideI.
 rewrite !Bool.andb_true_iff, !Z.ltb_lt, !Z.leb_le. lia.
Qed.
