(* The same low-three-digit criterion from eight integer polynomial
   expansions. Work with arbitrary nonnegative binary integers. *)
From Stdlib Require Import ZArith Arith List Lia.
Require Import PolynomialRows SplitRows BothSides OldAddress RowTapes.
Import ListNotations.
Open Scope Z_scope.

Definition branches : list (list Z) :=
   [[0;382608;565031;-827400;1866256;-1928192;1247232;-425984;65536];
    [0;497525;396359;-150360;925456;-1125376;903168;-360448;65536];
    [0;595579;407839;168840;410256;-559104;616448;-294912;65536];
    [0;708081;500771;308280;186256;-186368;387072;-229376;65536];
    [0;849017;631475;385560;145936;35840;215040;-163840;65536];
    [0;1026178;791131;471240;208656;150528;100352;-98304;65536];
    [0;1247880;990659;602280;320656;200704;43008;-32768;65536];
    [0;1526534;1250639;795480;455056;229376;43008;32768;65536]].

Lemma expand r x y (small:0<=r<8) :
    let tape:=nth (Z.to_nat r) branches [] in
    value (r+8*x)-value (r+8*y) =
      32768*((x-y)+2*(eval x tape-eval y tape)).
Proof.
  assert (one:r=0 \/ r=1 \/ r=2 \/ r=3 \/ r=4 \/ r=5 \/ r=6 \/ r=7) by lia.
  destruct one as [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]];
    cbn zeta;
    [replace (Z.to_nat 0) with 0%nat by reflexivity
    |replace (Z.to_nat 1) with 1%nat by reflexivity
    |replace (Z.to_nat 2) with 2%nat by reflexivity
    |replace (Z.to_nat 3) with 3%nat by reflexivity
    |replace (Z.to_nat 4) with 4%nat by reflexivity
    |replace (Z.to_nat 5) with 5%nat by reflexivity
    |replace (Z.to_nat 6) with 6%nat by reflexivity
    |replace (Z.to_nat 7) with 7%nat by reflexivity];
    unfold value,coeff,shift,branches;
    cbn [eval nth Z.to_nat Pos.to_nat Pos.iter_op Nat.add];ring.
Qed.

Lemma at_depth x y d (agree:(8|x-y)) (pos:0<=d) :
    (2^(d+3)|x-y) <-> (2^(d+15)|value x-value y).
Proof.
  set (r:=x mod 8). set (u:=x/8). set (v:=y/8).
  assert (eqx:x=r+8*u).
  { unfold r,u. pose proof (Z.div_mod x 8 ltac:(lia));lia. }
  assert (eqy:y=r+8*v).
  { unfold r,v. rewrite (mod_same x y 8 ltac:(lia) agree).
    pose proof (Z.div_mod y 8 ltac:(lia));lia. }
  assert (ok:0<=r<8) by (apply Z.mod_pos_bound;lia).
  pose proof (expand _ u v ok) as diff;cbn zeta in diff.
  set (cs:=nth (Z.to_nat r) branches []) in *.
  pose proof (divided u v cs) as part.
  replace (value x-value y) with (32768*((1+2*slope u v cs)*(u-v))) by
    (rewrite eqx,eqy,diff,part;ring).
  replace (x-y) with (8*(u-v)) by lia.
  rewrite !Z.pow_add_r by lia. change (2^3) with 8. change (2^15) with 32768.
  split.
  - intros [w h]. exists ((1+2*slope u v cs)*w).
    assert (same:u-v=w*2^d) by lia. rewrite same;ring.
  - intros [w h].
    assert (dvd:(bits (Z.to_nat d)|(2*slope u v cs+1)*(u-v))).
    { exists w. unfold bits. rewrite Z2Nat.id by lia.
      rewrite (Z.add_comm _ 1). nia. }
    apply discard in dvd. unfold bits in dvd. rewrite Z2Nat.id in dvd by lia.
    destruct dvd as [a e]. exists a;rewrite e;ring.
Qed.

Definition enough b := forall x y:Z, 0<=x -> 0<=y -> (2^b|x-y) -> forall d:Z,0<=d ->
    ((2^(d+3)|x-y) <-> (2^(d+15)|value x-value y)).

Theorem exact_price b (nn:0<=b) : enough b <-> 3<=b.
Proof.
  split.
  - intro yes. destruct (Z_le_gt_dec 3 b);[assumption|exfalso].
    assert (low:(2^b|4-0)).
    { replace (4-0) with (2^b*2^(2-b)) by (rewrite <-Z.pow_add_r by lia;
        replace (b+(2-b)) with 2 by lia;reflexivity). apply Z.divide_factor_l. }
    assert (high:(2^(0+15)|value 4-value 0)) by
      (apply Z.mod_divide;vm_compute;[discriminate|reflexivity]).
    pose proof (proj2 (yes 4 0 ltac:(lia) ltac:(lia) low 0 ltac:(lia)) high) as bad.
    apply Z.mod_divide in bad;[vm_compute in bad;discriminate|lia].
  - intros hi x y _ _ same d pos. apply at_depth;[|assumption].
    eapply Z.divide_trans;[|exact same].
    replace b with (3+(b-3)) by lia. rewrite Z.pow_add_r by lia. apply Z.divide_factor_l.
Qed.

Lemma inherits n m d (pos:0<=d) (near:(2^(d+3)|n-m)) :
    (2^(d+15+64)|(2^64*value n-1)-(2^64*value m-1)).
Proof.
  assert (agree:(8|n-m)).
  { eapply Z.divide_trans;[|exact near]. rewrite Z.pow_add_r by lia. apply Z.divide_factor_r. }
  destruct ((proj1 (at_depth _ _ d agree pos)) near) as [b hb].
  rewrite Z.pow_add_r by lia. exists b.
  replace (2^64*value n-1-(2^64*value m-1)) with (2^64*(value n-value m)) by ring.
  rewrite hb;ring.
Qed.

Lemma measured (data:addresses) n (live:later n) :
    2^105<=Z.of_nat n /\ In (word (Z.of_nat n)) rows.
Proof.
  destruct (data n live) as [m [big [len [near inc]]]].
  split.
  - eapply Z.le_trans;[exact big|]. refine (above_mod _ _ _ _ (Nat2Z.is_nonneg n) near).
    split;[clear -big;lia|exact len].
  - assert (pos:0<2^8285) by (clear;apply Z.pow_pos_nonneg;lia).
    assert (nn:0<=8206) by (clear;lia).
    pose proof (inherits (Z.of_nat n) m 8206 nn near) as did.
    change (8206+15+64) with 8285 in did.
    unfold word in *. rewrite (mod_same _ _ _ pos did);exact inc.
Qed.
