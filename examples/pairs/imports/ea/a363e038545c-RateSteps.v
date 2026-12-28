(* The prices are in integer tenths and thirty-seconds. Neither input
   to the counting argument is used for the sharp tariff theorem. *)
From Stdlib Require Import Arith ZArith Lia List Bool.
Open Scope Z_scope.

Definition head k := let l:=Z.log2 k in (48*l+128)*k+6*l+24.
Definition cut k := ((Z.log2 k+4)*k+4)*(2*k-1).
Definition debit k u := (8*k+17)*u+10*cut k.
Definition cost k u := (debit k u+9)/10.
Definition offer c k u := (c*(k*u)+31)/32.
Definition grade k :=
  if k <? 20 then 31 else if k <? 31 then 30 else if k <? 64 then 29
  else if k <? 33554432 then 28 else 27.
Definition margin x y c :=
  (10*c*x-32*(8*x+17))*((48*y+128)*x+6*y+24) - 320*((y+4)*x+4)*(2*x-1).

Lemma min28 x y (p:64<=x) (q:6<=y) : 0<=margin x y 28.
Proof.
  set (a:=x-64). set (b:=y-6).
  assert (aa:0<=a) by (unfold a;lia). assert (bb:0<=b) by (unfold b;lia).
  replace (margin x y 28) with
    (3584*a^2+234528*a+298368+b*(512*a^2+39888*a+452416)) by (unfold margin,a,b;ring).
  assert (0<=b*(512*a^2+39888*a+452416)) by (apply Z.mul_nonneg_nonneg;nia).
  nia.
Qed.

Lemma min27 x y (p:33554432<=x) (q:25<=y) : 0<=margin x y 27.
Proof.
  set (a:=x-33554432). set (b:=y-25).
  assert (aa:0<=a) by (unfold a;lia). assert (bb:0<=b) by (unfold b;lia).
  replace (margin x y 27) with
    (32*a^2+2146770372*a+36004863447831360+
     b*(32*a^2+2147457940*a+36027934401622848)) by (unfold margin,a,b;ring).
  assert (0<=b*(32*a^2+2147457940*a+36027934401622848)) by
    (apply Z.mul_nonneg_nonneg;nia).
  nia.
Qed.

Lemma below x y (p:0<=x) (q:0<=y) :
    (y<=24->margin x y 27< -310) /\ margin x y 26< -310.
Proof.
  split.
  - intro u. replace (margin x y 27) with
      (-((24-y)*32*x^2+(25708*y+70576)*x+3264*y+11776)) by (unfold margin;ring).
    assert (0<=(24-y)*32*x^2) by (apply Z.mul_nonneg_nonneg;nia). nia.
  - replace (margin x y 26) with
      (-((448*y+2048)*x^2+(25768*y+70816)*x+3264*y+11776)) by (unfold margin;ring).
    assert (0<=(448*y+2048)*x^2) by (apply Z.mul_nonneg_nonneg;nia). nia.
Qed.

Definition trial (n:nat) :=
  let x:=Z.of_nat n in let y:=Z.log2 x in
  (0 <=? margin x y (grade x)) && (margin x y (grade x-1) <? -310).
Lemma table : forallb trial (seq 16 48) = true.
Proof. vm_compute. reflexivity. Qed.

Theorem steps k (p:16<=k) :
    0<=margin k (Z.log2 k) (grade k) /\ margin k (Z.log2 k) (grade k-1)< -310.
Proof.
  destruct (Z_lt_ge_dec k 64) as [s|s].
  - assert (m:In (Z.to_nat k) (seq 16 48)) by (apply in_seq;lia).
    pose proof (proj1 (forallb_forall _ _) table _ m) as a.
    unfold trial in a. rewrite Z2Nat.id in a by lia.
    rewrite andb_true_iff, Z.leb_le, Z.ltb_lt in a. exact a.
  - assert (l:6<=Z.log2 k) by (apply (proj1 (Z.log2_le_pow2 k 6 ltac:(lia)));change (64<=k);lia).
    destruct (below k (Z.log2 k) ltac:(lia) ltac:(lia)) as [lo hi].
    unfold grade. destruct (Z.ltb_spec k 20), (Z.ltb_spec k 31), (Z.ltb_spec k 64);try lia.
    destruct (Z.ltb_spec k 33554432).
    + split;[apply min28;lia|]. apply lo.
      assert (Z.log2 k<25) by (apply (proj1 (Z.log2_lt_pow2 k 25 ltac:(lia)));change (k<33554432);lia).
      lia.
    + split;[apply min27;[lia|]|exact hi].
      apply (proj1 (Z.log2_le_pow2 k 25 ltac:(lia))). change (33554432<=k);lia.
Qed.

Lemma rate k (p:16<=k) : 27<=grade k<=31 /\ 32*(8*k+17)<=10*(grade k*k).
Proof.
  unfold grade. destruct (Z.ltb_spec k 20);[lia|].
  destruct (Z.ltb_spec k 31);[lia|]. destruct (Z.ltb_spec k 64);[lia|].
  destruct (Z.ltb_spec k 33554432);lia.
Qed.

Lemma enough k u (p:16<=k) (l:head k<=u) : cost k u<=offer (grade k) k u.
Proof.
  pose proof (proj1 (steps k p)) as a.
  pose proof (Z.mul_le_mono_nonneg_r _ _ (u-head k) ltac:(lia) (proj2 (rate k p))) as r.
  assert (32*debit k u<=10*(grade k*(k*u))) by
    (unfold margin in a;unfold head in r;unfold debit,cut;nia).
  unfold cost,offer.
  remember (debit k u) as z in *.
  remember (grade k*(k*u)) as w in *.
  pose proof (Z.mul_div_le (z+9) 10 ltac:(lia)).
  pose proof (Z.div_mod (w+31) 32 ltac:(lia)).
  pose proof (Z.mod_pos_bound (w+31) 32 ltac:(lia)). lia.
Qed.

Definition uniform k c := forall u, head k<=u -> cost k u<=offer c k u.

Lemma nonnegative k (p:16<=k) :
    128*k<=head k /\ 0<=cut k.
Proof. pose proof (Z.log2_nonneg k). unfold head,cut;nia. Qed.

Theorem cost_iff k c (p:16<=k) : uniform k c <-> grade k<=c.
Proof.
  destruct (nonnegative k p).
  split.
  - intro ok. specialize (ok _ (Z.le_refl _)).
    destruct (Z_lt_ge_dec c (grade k)) as [lo|hi];[|lia].
    pose proof (proj2 (steps k p)) as a.
    assert (10*((grade k-1)*(k*head k)+31)<32*debit k (head k)) by
      (unfold margin in a;unfold head,debit,cut;nia).
    pose proof (Z.mul_le_mono_nonneg_r c (grade k-1) (k*head k) ltac:(nia) ltac:(lia)).
    unfold offer,cost in ok.
    set (z:=debit k (head k)) in *.
    set (w:=c*(k*head k)) in *.
    pose proof (Z.mul_div_le (w+31) 32 ltac:(lia)).
    pose proof (Z.div_mod (z+9) 10 ltac:(lia)).
    pose proof (Z.mod_pos_bound (z+9) 10 ltac:(lia)). lia.
  - intros big u top. eapply Z.le_trans;[apply enough;assumption|].
    unfold offer. apply Z.div_le_mono;[lia|]. apply Z.add_le_mono_r.
    apply Z.mul_le_mono_nonneg_r;nia.
Qed.
