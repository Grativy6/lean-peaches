(* The discarded part of the seventh tail can be any multiple of L.
   This proof keeps an arbitrary integer t in that position. *)
From Stdlib Require Import ZArith Lia.
Require Import DialTable.
Open Scope Z_scope.

Definition fourth l u t :=
  -77+161754*u^2+93626640*(u^2)^2+l*t.
Definition cost l u t :=
  15+449*u^2+l*u*(2684+35126*u^2)+l^2*fourth l u t.

Lemma bounds l u j (large:65536<=l) (pos:0<u) (short:15*u<l)
    (eq:base l u=l^2*j) : 0<j<=46111.
Proof.
  unfold base in eq.
  assert (square:(15*u)^2<l^2) by nia.
  assert (cross:l*(15*u)<l^2) by nia.
  assert (room:6735*225 < 209*l^2) by nia.
  assert (lo:0<l^2*j) by nia.
  assert (hi:l^2*j<l^2*46112) by nia.
  split;nia.
Qed.

Lemma extract l u t (live:0<l) (paid:(l^2*1024 | cost l u t)) :
  (l | 15+449*u^2) /\
  exists j, base l u=l^2*j /\
      (1024 | (449+35126*l*u)*j+449^2*fourth l u t-678226*35126*u^2).
Proof.
  destruct paid as [v eq].
  set (z:=1024*l*v-u*(2684+35126*u^2)-l*fourth l u t).
  assert (f:15+449*u^2=z*l).
  { unfold z. unfold cost in eq.
    replace (15+449*u^2) with
      (v*(l^2*1024)-l*u*(2684+35126*u^2)-l^2*fourth l u t) by lia.
    ring. }
  split;[exists z;exact f|].
  set (j:=449*1024*v-35126*u*z-449*fourth l u t).
  assert (price:base l u=l^2*j).
  { replace (base l u) with
      (449*cost l u t-35126*l*u*(15+449*u^2)-449*l^2*fourth l u t)
      by (unfold cost,base;ring).
    rewrite eq,f. unfold j. ring. }
  exists j. split;[assumption|].
  exists (449^2*v).
  apply (Z.mul_reg_l _ _ (l^2) ltac:(nia)).
  replace (l^2*(449^2*v*1024)) with (449^2*cost l u t) by (rewrite eq;ring).
  unfold cost.
  replace (l^2*((449+35126*l*u)*j+449^2*fourth l u t-678226*35126*u^2)) with
    ((449+35126*l*u)*(l^2*j)+l^2*(449^2*fourth l u t-678226*35126*u^2)) by ring.
  rewrite <-price. unfold base;ring.
Qed.

Lemma value l u t j (wide:(65536|l)) (low:(l|15+449*u^2))
    (hit:(1024 | (449+35126*l*u)*j+449^2*fourth l u t-678226*35126*u^2)) :
    j mod 1024=79.
Proof.
  destruct wide as [w eq]. destruct low as [v first].
  assert (square:u^2=561+1024*(64*577*v*w-253*u^2-9)).
  { rewrite eq in first;nia. }
  set (q:=64*577*v*w-253*u^2-9). fold q in square.
  assert (form:fourth l u t =
    -77+161754*(561+1024*q)+93626640*(561+1024*q)^2+(w*65536)*t).
  { unfold fourth. rewrite <-eq,<-square. reflexivity. }
  destruct hit as [v0 pay].
  rewrite form,square,eq in pay.
  assert (j=79+1024*(j/1024) + (j mod 1024-79)) by
    (pose proof (Z.div_mod j 1024 ltac:(lia));lia).
  pose proof (Z.mod_pos_bound j 1024 ltac:(lia)).
  ring_simplify in pay. lia.
Qed.

Lemma grows n : Z.of_nat n<scale n.
Proof.
  unfold scale. induction n.
  - now cbn.
  - rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. lia.
Qed.

Theorem no_charge n u t (late:(16<=n)%nat) (pos:0<u) (short:15*u<scale n) :
    ~ (scale n^2*1024 | cost (scale n) u t).
Proof.
  intro paid.
  assert (wide:(65536 | scale n)).
  { exists (scale (n-16)). unfold scale.
    replace 65536 with (2^16) by reflexivity.
    rewrite <-Z.pow_add_r by lia. f_equal;lia. }
  assert (large:65536<=scale n).
  { change (2^16<=2^Z.of_nat n). apply Z.pow_le_mono_r;lia. }
  destruct (extract (scale n) u t ltac:(lia) paid)
     as [low [j [eq hit]]].
  destruct (bounds _ _ _ large pos short eq) as [lo hi].
  apply (ten n u j lo hi (value _ _ _ _ wide low hit)).
  unfold agrees. rewrite eq,Z.sub_diag. apply Z.divide_0_r.
Qed.
