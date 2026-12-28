(* Work in hundredths with binary integers. All displayed rounding is upward.
   The four shared address bits are allowed as a bonus in the lower-bound test. *)
From Stdlib Require Import ZArith Arith Lia Bool.
Open Scope Z_scope.

Definition base := 1048572.
Definition need u := (99*u+9)/10.
Definition demand c u := (c*u+99)/100.
Definition bill u v d H := d*(u+3)+H+(v+1)+1.
Definition wrBits d H := d+2*H+2*((Z.log2 d+3)*d)+1.
Definition fixed m d H :=
  (H-1+13*(d+1)+2)*16*m < 2*((H-1)*(d+1)) /\ d<15*m /\
  wrBits d H+2<=base /\ 0<H.
Definition method m d H r :=
  0<=d /\ 0<=m /\
  ( (r=1 /\ fixed m d H) \/
    (exists t, 6<=t /\ m=64*t /\ d=513*t /\ H=3428893*t /\ r=2*t+17)).
Definition quote u v a b :=
  exists m d H r, method m d H r /\
      bill u v d H<=b /\ bill u v d H<=a*Z.max 0 (m-r).
Definition uniformRate c :=
  forall u v,base<=u -> demand c u+4<=v -> quote u v (demand c u+4) (demand c v).

Definition band lo hi m d L :=
  (0<=?m) && (0<=?d) && (0<=?L) &&
  ((L+13*(d+1)+2)*16*m <? 2*(L*(d+1))) && (d<?15*m) &&
  (wrBits d (L+1)+2<=?base) &&
  (100*d*base+100*(3*d+L+3)<=?89*lo*base) &&
  ((10*d+hi)*base+10*(3*d+L+3)<=?99*(m-1)*base).

Lemma rates u : 99*u<=10*need u<99*u+10.
Proof.
  unfold need. pose proof (Z.div_mod (99*u+9) 10 ltac:(lia)).
  pose proof (Z.mod_pos_bound (99*u+9) 10 ltac:(lia)). lia.
Qed.

Lemma widen a b c u (free:0<=b) (first:a*base+b<=c*base)
    (large:base<=u) : a*u+b<=c*u.
Proof.
  unfold base in *. assert (a<=c) by lia.
  pose proof (Z.mul_nonneg_nonneg (c-a) (u-1048572) ltac:(lia) ltac:(lia)).
  nia.
Qed.

Lemma offer u v lo hi m d L (ok:band lo hi m d L=true) (large:base<=u)
   (lower:lo*u<=10*v) (upper:10*v<hi*u) :
   quote u v (need u) (need v).
Proof.
  unfold band in ok. repeat rewrite Bool.andb_true_iff in ok.
  repeat rewrite Z.leb_le in ok. repeat rewrite Z.ltb_lt in ok.
  destruct ok as [[[[[[[pos nonneg] amount] room] short] wr] a] b].
  pose proof (widen (100*d) (100*(3*d+L+3)) (89*lo) u ltac:(lia) a large).
  pose proof (widen (10*d+hi) (10*(3*d+L+3)) (99*(m-1)) u ltac:(lia) b large).
  exists m,d,(L+1),1. split.
  - unfold method,fixed. replace (L+1-1) with L by lia. intuition lia.
  - pose proof (rates u). pose proof (rates v).
    assert (ge:1<=m) by lia.
    pose proof (Z.mul_le_mono_nonneg_r (99*u) (10*need u) (m-1) ltac:(lia) ltac:(lia)).
    rewrite Z.max_r by lia. unfold bill;split;nia.
Qed.

Lemma small_ranges u v (large:base<=u) (low:99*u<=10*v) (hi:v<354*u) :
   quote u v (need u) (need v).
Proof.
  destruct (Z_lt_ge_dec (10*v) (109*u)) as [in_range|after109].
  { exact (offer u v 99 109 11 88 101993 eq_refl large ltac:(lia) in_range). }
  destruct (Z_lt_ge_dec (10*v) (127*u)) as [in_range|after127].
  { exact (offer u v 109 127 12 96 121249 eq_refl large ltac:(lia) in_range). }
  destruct (Z_lt_ge_dec (10*v) (165*u)) as [in_range|after165].
  { exact (offer u v 127 165 14 112 164753 eq_refl large ltac:(lia) in_range). }
  destruct (Z_lt_ge_dec (10*v) (240*u)) as [in_range|after240].
  { exact (offer u v 165 240 18 144 271729 eq_refl large ltac:(lia) in_range). }
  destruct (Z_lt_ge_dec (10*v) (382*u)) as [in_range|after382].
  { exact (offer u v 240 382 26 209 284129 eq_refl large ltac:(lia) in_range). }
  destruct (Z_lt_ge_dec (10*v) (674*u)) as [in_range|after674].
  { exact (offer u v 382 674 42 338 493809 eq_refl large ltac:(lia) in_range). }
  destruct (Z_lt_ge_dec (10*v) (1203*u)) as [in_range|after1203].
  { exact (offer u v 674 1203 73 592 500359 eq_refl large ltac:(lia) in_range). }
  destruct (Z_lt_ge_dec (10*v) (2086*u)) as [in_range|after2086].
  { exact (offer u v 1203 2086 130 1068 498447 eq_refl large ltac:(lia) in_range). }
  destruct (Z_lt_ge_dec (10*v) (3245*u)) as [in_range|after3245].
  { exact (offer u v 2086 3245 221 1853 495534 eq_refl large ltac:(lia) in_range). }
  destruct (Z_lt_ge_dec (10*v) (4173*u)) as [in_range|after4173].
  { exact (offer u v 3245 4173 333 2869 482521 eq_refl large ltac:(lia) in_range). }
  unfold base in large;lia.
Qed.

Lemma wide u v t (large:base<=u) (six:6<=t)
    (low:59*t*u<=v) (hi:v<(t+1)*(59*u)) :
    bill u v (513*t) (3428893*t)<=need v /\
    bill u v (513*t) (3428893*t)<=need u*Z.max 0 (64*t-(2*t+17)).
Proof.
  unfold base in large. unfold bill. rewrite Z.max_r by lia.
  pose proof (rates u). pose proof (rates v).
  pose proof (Z.mul_le_mono_nonneg_r 1048572 u t ltac:(lia) large).
  pose proof (Z.mul_le_mono_nonneg_r 6 t u ltac:(lia) six).
  pose proof (Z.mul_le_mono_nonneg_r (99*u) (10*need u) (62*t-17) ltac:(lia) ltac:(lia)).
  split;nia.
Qed.

Theorem full_quote u v (large:base<=u) (lo:99*u<=10*v) :
    quote u v (need u) (need v).
Proof.
  destruct (Z_lt_ge_dec v (354*u)) as [small|big].
  - exact (small_ranges u v large lo small).
  - unfold base in large.
    pose proof (Z.div_mod v (59*u) ltac:(lia)).
    pose proof (Z.mod_pos_bound v (59*u) ltac:(lia)).
    set (t:=v/(59*u)) in *.
    assert (six:6<=t) by nia.
    exists (64*t),(513*t),(3428893*t),(2*t+17). split.
    + split;[lia|]. split;[lia|right;exists t;auto].
    + apply wide;[exact large|assumption|nia|nia].
Qed.

Lemma cost_min m d H r (ok:method m d H r) : 8*m<=d /\ 1<=r /\ 0<H.
Proof.
  destruct ok as [nonneg [pos [[eq [room [short [wr ht]]]]|[t [early [a [b [z w]]]]]]]].
  - assert (8*m<=d).
    { destruct (Z_le_gt_dec (8*m) d); [assumption|].
      pose proof (Z.mul_le_mono_nonneg_l (d+1) (8*m) (H-1) ltac:(lia) ltac:(lia)).
      nia. } lia.
  - lia.
Qed.
Lemma rounded c u : c*u<=100*demand c u<c*u+100.
Proof.
  unfold demand. pose proof (Z.div_mod (c*u+99) 100 ltac:(lia)).
  pose proof (Z.mod_pos_bound (c*u+99) 100 ltac:(lia));lia.
Qed.

Theorem cheaper c (hi:0<=c<=989) :
    demand c 1048600+4<=10370658 /\
    ~ quote 1048600 10370658 (demand c 1048600+4) (demand c 10370658).
Proof.
  pose proof (rounded c 1048600). pose proof (rounded c 10370658).
  split; [lia|]. intros [m [d [Hgt [r [method0 [low high]]]]]].
  pose proof (cost_min _ _ _ _ method0).
  assert (upper:(demand c 1048600+4)*Z.max 0 (m-r) <= 10370658*Z.max 0 (m-1)).
  { apply Z.mul_le_mono_nonneg;lia. }
  pose proof (proj1 method0). pose proof (proj1 (proj2 method0)).
  unfold bill in low,high. lia.
Qed.

Lemma weaker c z (high:990<=c) (pos:0<=z) : need z<=demand c z.
Proof. pose proof (rounded c z). pose proof (rates z). nia. Qed.

Theorem sharp c (positive:0<=c) : uniformRate c <-> 990<=c.
Proof.
  split.
  - intro rule. destruct (Z_le_gt_dec 990 c);[assumption|].
    destruct (cheaper c ltac:(lia)) as [space denied].
    exfalso;apply denied. apply rule;[unfold base;lia|assumption].
  - intros large u v old far. unfold base in old.
    pose proof (weaker c u large ltac:(lia)).
    pose proof (rates u).
    destruct (full_quote u v old ltac:(lia)) as [m [d [Hgt [r [ok [lo hi]]]]]].
    exists m,d,Hgt,r. split;[assumption|]. split.
    + eapply Z.le_trans;[exact lo|apply weaker;assumption||lia].
    + eapply Z.le_trans;[exact hi|apply Z.mul_le_mono_nonneg_r;lia].
Qed.
