From Stdlib Require Import ZArith Reals Lia Lra.
Require Import Guard Reports BandCases OneEllipse ArcBox EverySquare SevenExactly HighClocks.
Open Scope R_scope.
Local Abbreviation K := R.



Definition factor (n:nat) : K := 2*IZR (scale n)/500000000000.
Definition near (x:K) (i:Z) := 2*IZR i-1 <= 1000000000000*x /\ 1000000000000*x<=2*IZR i+1.
Definition ready (r:K) (p:Report) := near (posX r) (fst p) /\ near (posY r) (snd p).

Theorem schedule_law :
    ready t110 p120 /\ ready t111 p121 /\ ready t112 p122 /\ ready t113 p123 /\ ready t114 p124.
Proof.
  unfold ready,near,t110,t111,t112,t113,t114,ratio,p120,p121,p122,p123,p124,
    centerI,posX,posY,numerX,numerY,denom.
  cbn [fst snd]. repeat split;lra.
Qed.

Theorem sample_law (n:nat) (r:K) (lo:0<=r) (hi:r<=1) : exists f:Report, Correct n r f.
Proof.
  assert (nearest:forall v:K,exists i:Z, 2*IZR i-1<=2*IZR (scale n)*v /\ 2*IZR (scale n)*v<=2*IZR i+1).
  { intro v. destruct (archimed (IZR (scale n)*v-1/2)) as [h g].
    exists (up (IZR (scale n)*v-1/2)). split;lra. }
  destruct (nearest (posX r)) as [i [a b]].
  destruct (nearest (posY r)) as [j [c d]].
  exists (i,j). exact (conj lo (conj hi (conj a (conj b (conj c d))))).
Qed.

Theorem scale_law (n:nat) (h:(12<=n)%nat) : 4<=factor n.
Proof.
  assert (z:(10^12<=10^Z.of_nat n)%Z) by (apply Z.pow_le_mono_r;lia).
  change (1000000000000<=scale n)%Z in z.
  apply IZR_le in z. unfold factor. lra.
Qed.

Theorem band_law (n:nat) (hi:(12<=n)%nat) (x z:K) (i j:Z)
    (q:near x i) (p:2*IZR j-1<=2*IZR (scale n)*x /\ 2*IZR (scale n)*x<=2*IZR j+1)
    (cell:inBand R Rle IZR (unitBox (2*j)%Z) z) : inBand R Rle IZR (unitBox i) (z/factor n).
Proof.
  pose proof (scale_law n hi) as s. assert (g:0<factor n) by lra.
  destruct q as [a b]. destruct p as [m k].
  pose proof (Rmult_le_compat_r _ _ _ (Rlt_le _ _ g) a) as l.
  pose proof (Rmult_le_compat_r _ _ _ (Rlt_le _ _ g) b) as u.
  unfold inBand,unitBox,Guard.lo,Guard.hi,iv,addI,subI,unitI in cell |- *. cbn [fst snd] in cell |- *.
  repeat first [rewrite plus_IZR in *|rewrite minus_IZR in *|rewrite mult_IZR in *].
  destruct cell. assert (cancel:z/factor n*factor n=z) by (field;lra).
  split;apply (Rmult_le_reg_r _ _ _ g);rewrite cancel;unfold factor in *;lra.
Qed.

Definition moved (n:nat) (z:XY K) := (fst z/factor n,snd z/factor n).

Theorem mapped_law (n:nat) (top:(12<=n)%nat) (r:K) (p q:Report) (z:XY K)
    (check:Correct n r q) (cal:ready r p) (h:Coordinates q z) :
    inside R Rle IZR p (moved n z).
Proof.
  destruct check as [_ [_ [a [b [c d]]]]].
  exact (conj (band_law n top _ _ _ _ (proj1 cal) (conj a b) (proj1 h))
              (band_law n top _ _ _ _ (proj2 cal) (conj c d) (proj2 h))).
Qed.

Theorem normalize_law (n:nat) (top:(12<=n)%nat) (p:XY K) (a b c d e f:K)
    (obs:OneEllipse.through R Rplus Rmult a b c d e f p = 0) :
    OneEllipse.through R Rplus Rmult a b c (d/factor n) (e/factor n) (f/(factor n)^2) (moved n p)=0.
Proof.
  pose proof (scale_law n top). assert (g:factor n<>0) by lra.
  replace (OneEllipse.through R Rplus Rmult a b c (d/factor n) (e/factor n) (f/(factor n)^2) (moved n p))
    with (OneEllipse.through R Rplus Rmult a b c d e f p/(factor n)^2).
  - rewrite obs. field. exact g.
  - unfold OneEllipse.through,evalQ,moved,Guard.x,Guard.y. cbn [fst snd]. field. exact g.
Qed.

Theorem restore_law (n:nat) (top:(12<=n)%nat) (a b c d e f:K)
    (ok:OneEllipse.Proper R 0 Rplus Rmult Rminus Rlt a b c (d/factor n) (e/factor n) (f/(factor n)^2)) :
    OneEllipse.Proper R 0 Rplus Rmult Rminus Rlt a b c d e f.
Proof.
  split. exact (proj1 ok). intro k. apply (proj2 ok).
  pose proof (scale_law n top). assert (g:factor n<>0) by lra.
  replace (OneEllipse.full R Rplus Rmult Rminus a b c (d/factor n) (e/factor n) (f/(factor n)^2))
    with (OneEllipse.full R Rplus Rmult Rminus a b c d e f/(factor n)^2).
  - rewrite k. field. exact g.
  - unfold OneEllipse.full,detQ. field. exact g.
Qed.

Theorem envelope_law (n:nat) (top:(12<=n)%nat) : Possible n.
Proof.
  assert (times:0<=t110 /\ t110<t111 /\ t111<t112 /\ t112<t113 /\ t113<t114 /\ t114<=1).
  { unfold t110,t111,t112,t113,t114,ratio. repeat split;lra. }
  destruct times as [l [a1 [a2 [a3 [a4 h]]]]].
  destruct (sample_law n t110 l (ltac:(lra))) as [p hp].
  destruct (sample_law n t111 (ltac:(lra)) (ltac:(lra))) as [q hq].
  destruct (sample_law n t112 (ltac:(lra)) (ltac:(lra))) as [r hr].
  destruct (sample_law n t113 (ltac:(lra)) (ltac:(lra))) as [s hs].
  destruct (sample_law n t114 (ltac:(lra)) h) as [t ht].
  exists t110,t111,t112,t113,t114,p,q,r,s,t. do 9 (split;[assumption|]).
  intros a b c d e f nz [z1 [o1 v1]] [z2 [o2 v2]] [z3 [o3 v3]] [z4 [o4 v4]] [z5 [o5 v5]].
  destruct schedule_law as [p1 [p2 [p3 [p4 p5]]]].
  pose proof (BandCases.box_law fine_law (mapped_law n top _ _ _ _ hp p1 o1)
    (mapped_law n top _ _ _ _ hq p2 o2) (mapped_law n top _ _ _ _ hr p3 o3)
    (mapped_law n top _ _ _ _ hs p4 o4) (mapped_law n top _ _ _ _ ht p5 o5)) as cert.
  assert (nz2: OneEllipse.Nonzero R 0 a b c (d/factor n) (e/factor n) (f/(factor n)^2)).
  { pose proof (scale_law n top). assert (g:factor n<>0) by lra.
    intros [za [zb [zc [zd [ze zf]]]]]. apply nz. split. exact za. split. exact zb. split. exact zc.
    split. rewrite <- (Rmult_1_r d). replace (d*1) with (d/factor n*factor n) by (field;lra). rewrite zd. ring.
    split. rewrite <- (Rmult_1_r e). replace (e*1) with (e/factor n*factor n) by (field;lra). rewrite ze. ring.
    rewrite <- (Rmult_1_r f). replace (f*1) with (f/(factor n)^2*(factor n)^2) by (field;lra). rewrite zf. ring. }
  apply (restore_law n top).
  refine (OneEllipse.anchor_law R 0 1 Rplus Rmult Rminus Ropp RTheory Rlt
    Rmult_lt_0_compat _ Rmult_integral_contrapositive_currified _ _ _
    _ _ _ _ _ _ _ _ _ _ _ cert nz2
    (normalize_law _ top _ _ _ _ _ _ _ v1) (normalize_law _ top _ _ _ _ _ _ _ v2)
    (normalize_law _ top _ _ _ _ _ _ _ v3) (normalize_law _ top _ _ _ _ _ _ _ v4)
    (normalize_law _ top _ _ _ _ _ _ _ v5)).
  all:intros;nra.
Qed.

Theorem five_law (n:nat) : Possible n <-> (7<=n)%nat.
Proof.
  split. exact (proj2 (proj2 minimum_law) n). intro h.
  destruct (Nat.eq_dec n 7). subst. exact upper_law.
  destruct (Nat.eq_dec n 8). subst. exact eight_law.
  destruct (Nat.eq_dec n 9). subst. exact nine_law.
  destruct (Nat.eq_dec n 10). subst. exact ten_law.
  destruct (Nat.eq_dec n 11). subst. exact eleven_law.
  apply envelope_law;lia.
Qed.
