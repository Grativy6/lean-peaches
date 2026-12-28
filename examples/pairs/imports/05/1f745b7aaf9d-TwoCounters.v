(* Thin triangular readings on two exponents. The last term may be
   perfectly visible even when it cannot be divided out modulo 2^q. *)
From Stdlib Require Import ZArith Arith Lia.
Require Import PolynomialRows SplitRows.
Open Scope Z_scope.

Definition fits (q:nat) (g p w:Z) :=
  ~(bits q|p) /\ (g=1 \/ (2|w) \/ ~(bits (q-1)|p)).
Definition same (q:nat) (g p w:Z) (x y l m:nat) :=
  (bits q|p*(Z.of_nat l-Z.of_nat m)) /\
  (bits q|g*(Z.of_nat x-Z.of_nat y)+w*(Z.of_nat l-Z.of_nat m)).
Definition reads (q:nat) g p w :=
  forall x y l m,same q g p w x y l m ->
     (x mod 2=y mod 2 /\ l mod 2=m mod 2)%nat.

Lemma parity x y (d:(2|Z.of_nat x-Z.of_nat y)) :
    (x mod 2=y mod 2)%nat.
Proof.
  destruct d as [a eq]. apply Nat2Z.inj. rewrite !Nat2Z.inj_mod.
  change (Z.of_nat 2) with 2.
  replace (Z.of_nat x) with (Z.of_nat y+a*2) by lia.
  apply Z.mod_add;lia.
Qed.

Lemma forward q g p w (enough:(2<=q)%nat) (gain:g=1 \/ g=2) (ok:fits q g p w) :
    reads q g p w.
Proof.
  intros x y l m [last row]. destruct ok as [yes low].
  destruct (far _ _ yes) as [nz le].
  pose proof (strip p _ 1 q nz ltac:(lia) last) as h.
  change (2|Z.of_nat l-Z.of_nat m) in h.
  split;[apply parity|apply parity;exact h].
  set (a:=Z.of_nat x-Z.of_nat y) in *.
  set (b:=Z.of_nat l-Z.of_nat m) in *.
  destruct gain as [-> | ->].
  - replace a with (1*a+w*b-w*b) by ring. apply Z.divide_sub_r.
    + exact (lower 1 q _ ltac:(lia) row).
    + apply Z.divide_mul_r;exact h.
  - assert (mul:(4|w*b)).
    { destruct low as [bad|[[u hu]|strong]].
      - lia.
      - destruct h as [v hv]. exists (u*v);rewrite hu,hv;ring.
      - destruct (far _ _ strong) as [_ hi].
        apply Z.divide_mul_r. exact (strip p b 2 q nz ltac:(lia) last). }
    pose proof (lower 2 q _ ltac:(lia) row) as hh.
    change (4|2*a+w*b) in hh.
    destruct hh as [u hu]. destruct mul as [v hv].
    exists (u-v);lia.
Qed.

Theorem criterion q g p w (enough:(2<=q)%nat) (gain:g=1 \/ g=2) (nonneg:0<=w) :
    reads q g p w <-> fits q g p w.
Proof.
  split;[intro test|exact (forward _ _ _ _ enough gain)].
  assert (clean:forall z,0<=z -> w=g*z -> ~(bits q|p)).
  { intros z pos eq zero. pose proof (test (Z.to_nat z) 0%nat 0%nat 1%nat) as h.
    assert (yes:same q g p w (Z.to_nat z) 0%nat 0%nat 1%nat).
    { unfold same;split;[apply Z.divide_mul_l;assumption|].
      rewrite Z2Nat.id by lia.
      replace (g*(z-Z.of_nat O)+w*(Z.of_nat O-Z.of_nat 1)) with 0 by (rewrite eq;cbn;ring).
      apply Z.divide_0_r. }
    specialize (h yes). cbn in h;lia. }
  destruct gain as [-> | ->].
  - split;[apply (clean w);lia|left;reflexivity].
  - destruct (Z.eq_dec (w mod 2) 0) as [even|odd].
    + apply Z.mod_divide in even;[|lia]. destruct even as [z eq].
      split;[apply (clean z);lia|right;left;exists z;exact eq].
    + assert (more:~(bits (q-1)|p)).
      { intros [z eq].
        assert (dv:(bits q|p*(Z.of_nat 0-Z.of_nat 2))).
        { exists (-z). replace (bits q) with (2*bits (q-1))
             by (rewrite <-twice;replace (S (q-1)) with q by lia;reflexivity).
          rewrite eq;change (z*bits (q-1)*(0-2)= -z*(2*bits (q-1)));ring. }
        assert (yes:same q 2 p w (Z.to_nat w) 0 0 2).
        { unfold same;split;[assumption|]. rewrite Z2Nat.id by lia.
          change (bits q|2*(w-0)+w*(0-2)). replace (2*(w-0)+w*(0-2)) with 0 by ring.
          apply Z.divide_0_r. }
        pose proof (proj1 (test _ _ _ _ yes)) as eqm.
        apply odd. apply (f_equal Z.of_nat) in eqm. rewrite Nat2Z.inj_mod,Z2Nat.id in eqm by lia. exact eqm. }
      split;[intro bad;apply more;apply (lower _ q);[lia|exact bad]|tauto].
Qed.

Definition collision (q:nat) (g:Z) :=
  exists (J:Type) (R:(J->nat)->(J->nat)->Prop),
    (exists x y i,R x y /\ x i<>y i) /\
    (forall x y,R x y -> (forall i,(x i mod 2=y i mod 2)%nat) ->
        R (fun j=>(x j/2)%nat) (fun j=>(y j/2)%nat)) /\
    forall x y,R x y -> forall i,exists j t p w,
        (i=j \/ i=t) /\ 0<=p /\ 0<=w /\ fits q g p w /\
          same q g p w (x j) (y j) (x t) (y t).

Theorem impossible q g (enough:(2<=q)%nat) (gain:g=1 \/ g=2) : ~collision q g.
Proof.
  intros [J [R [[x [y [i [eq ne]]]] [desc read]]]].
  assert (step:forall n a b,R a b -> (a i+b i<=n)%nat -> a i=b i).
  { induction n as [|n ih];intros a b e bound;[lia|].
    assert (low:forall u,(a u mod 2=b u mod 2)%nat).
    { intro u. destruct (read a b e u) as [j [t [p [w [pick [_ [_ [good observe]]]]]]]].
      pose proof (forward _ _ _ _ enough gain good _ _ _ _ observe).
      destruct pick;subst;tauto. }
    specialize (ih _ _ (desc a b e low)). cbn beta in ih.
    pose proof (Nat.div_mod (a i) 2 ltac:(lia)). pose proof (Nat.div_mod (b i) 2 ltac:(lia)).
    specialize (ih ltac:(lia)).
    specialize (low i). cbn beta in ih;lia. }
  apply ne. exact (step (x i+y i)%nat x y eq (Nat.le_refl _)).
Qed.
