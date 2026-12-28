(* From a sharp low-digit obstruction to a sharp budget on widths. *)
From Stdlib Require Import Arith ZArith List Lia.
Require Import ReadShort RowTapes.
Open Scope Z_scope.

Definition cleared d stop :=
  forall j x i, 0<=j<2 -> In x rows -> 0<=i<stop -> ~agrees x (tag j) d i.

Lemma scan_all : cleared 18 8278.
Proof. intros j x i small inc early;exact (safe_ok _ (every _ inc) _ _ small early). Qed.

Lemma raw11_in : In raw11 rows.
Proof. cbn [rows In]. tauto. Qed.
Lemma raw14_in : In raw14 rows.
Proof. cbn [rows In]. tauto. Qed.

Theorem price d (nn:0<=d) : cleared d 8278 <-> 18<=d.
Proof.
  split.
  - intro ok. destruct (Z_le_gt_dec 18 d);[assumption|exfalso].
    apply (ok 1 raw11 3888 ltac:(lia) raw11_in ltac:(lia)).
    eapply less;[|exact almost];lia.
  - intros big j x i small inc early match0.
    apply (scan_all _ _ _ small inc early). eapply less;[|exact match0];lia.
Qed.

Lemma narrow d (big:7<=d) : agrees raw14 (tag 0) d 8278.
Proof.
  pose proof fits as seven.
  unfold agrees,span in *. replace (Z.min d (Z.max 0 (8285-8278))) with 7 by lia.
  exact seven.
Qed.

Theorem endpoint stop : cleared 18 stop <-> stop<=8278.
Proof.
  split.
  - intro ok. destruct (Z_le_gt_dec stop 8278);[assumption|exfalso].
    exact (ok 0 raw14 8278 ltac:(lia) raw14_in ltac:(lia) (narrow 18 ltac:(lia))).
  - intros below j x i small inc earlier;apply (scan_all j x i small inc);lia.
Qed.

Definition D := 268435520.
Definition settled u := forall s j i x:Z, 0<=s -> 0<=j<2 -> 0<=i -> In x rows ->
  s+64=D+i -> j+2*s+44<16*u -> ~agrees x (tag j) 18 i.

Theorem precise u : settled u <-> u<=33555469.
Proof.
  unfold settled,D. split.
  - intro ok. destruct (Z_le_gt_dec u 33555469);[assumption|exfalso].
    apply (ok 268443734 0 8278 raw14 ltac:(lia) ltac:(lia) ltac:(lia)
      raw14_in ltac:(lia) ltac:(lia)).
    apply narrow;lia.
  - intros small s j i x pos good nonneg inc date bill. apply (scan_all j x i good inc);lia.
Qed.

Lemma move n d m (room:0<=d) (remaining:0<=m) :
    (n mod 2^(d+m))/2^d=(n/2^d) mod 2^m.
Proof.
  pose proof (Z.pow_pos_nonneg 2 d ltac:(lia) room) as Dp.
  pose proof (Z.pow_pos_nonneg 2 m ltac:(lia) remaining) as Mp.
  assert (same:n/2^d/2^m=n/(2^d*2^m)) by (apply Z.div_div;lia).
  rewrite Z.pow_add_r by lia. rewrite (Z.mod_eq n) by nia.
  replace (n-2^d*2^m*(n/(2^d*2^m))) with
     (n+(-(2^m*(n/(2^d*2^m))))*2^d) by ring.
  rewrite Z.div_add by lia. rewrite (Z.mod_eq (n/2^d)) by lia. rewrite same;ring.
Qed.

Lemma aligns n i r (pos:0<=i<8285) (same:n/2^i mod 2^18=r) :
    agrees (n mod 2^8285) r 18 i.
Proof.
  unfold agrees. set (k:=span 18 i).
  assert (ok:0<=k<=18 /\ k<=8285-i) by (unfold k,span;lia).
  replace 8285 with (i+(8285-i)) at 1 by lia.
  rewrite move by lia.
  assert (div:(2^k|2^(8285-i))).
  { replace (8285-i) with (8285-i-k+k) by ring. rewrite Z.pow_add_r by lia. apply Z.divide_factor_r. }
  rewrite Z.mod_mod_divide by exact div.
  apply (monotone k 18);[lia|]. rewrite <-same,Z.mod_mod by (vm_compute;discriminate);reflexivity.
Qed.
