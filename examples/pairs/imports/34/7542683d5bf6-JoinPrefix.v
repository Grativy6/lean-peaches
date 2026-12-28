From Stdlib Require Import List ZArith Arith Bool Lia.
Require Import ResidueRow TurnsScreen LiftLabels LabelProgram AllExponents.
Import ListNotations.
Require Import CutoffSteps.
Local Open Scope nat_scope.

(* One exponent, then one row. This avoids evaluating the very large
   witnesses as unary naturals. *)
Definition isPrime p :=
  (1 <? p) && forallb (fun d=>negb (p mod d =? 0)) (seq 2 (p-2)).
Lemma prime_test p : isPrime p=true <-> D.prime p.
Proof.
  unfold isPrime;rewrite andb_true_iff,Nat.ltb_lt,forallb_forall;split.
  - intros [a h]. split;[easy|]. intros d u.
    destruct (Nat.eq_dec d 1);[auto|]. destruct (Nat.eq_dec d p);[auto|].
    pose proof (Nat.divide_pos_le d p ltac:(lia) u).
    assert (d<>0) by (destruct u;nia).
    specialize (h d ltac:(apply in_seq;lia)).
    rewrite negb_true_iff,Nat.eqb_neq in h. apply Nat.Lcm0.mod_divide in u;easy.
  - intros [a u];split;[easy|]. intros d h;apply in_seq in h.
    rewrite negb_true_iff,Nat.eqb_neq. intro z;apply Nat.Lcm0.mod_divide in z.
    specialize (u d z);lia.
Qed.
Lemma prime_dec p : {D.prime p}+{~D.prime p}.
Proof.
  destruct (isPrime p) eqn:E.
  - left;apply prime_test;easy.
  - right;rewrite <-prime_test;congruence.
Qed.

Fixpoint family k := match k with
 | 0=>1 | S j => S j*family j end.
Lemma regular k : 0<family k.
Proof. induction k;cbn [family];nia. Qed.
Lemma in_small k d : 0<d<=k -> Nat.divide d (family k).
Proof.
  induction k as [|k IH];intro a;[lia|].
  cbn [family]. destruct (Nat.eq_dec d (S k)) as [->|e].
  - apply Nat.divide_factor_l.
  - apply Nat.divide_mul_r,IH;lia.
Qed.
Lemma outside k q (pr:D.prime q) (hi:k<q) : ~ Nat.divide q (family k).
Proof.
  induction k as [|k IH];[apply F.noUnit;easy|].
  intro D0;destruct (D.splitPrime _ _ _ pr D0) as [a|a].
  - pose proof (Nat.divide_pos_le q (S k) ltac:(lia) a);lia.
  - apply IH;easy || lia.
Qed.

Lemma coprime q k (pr:D.prime q) (miss:~Nat.divide q k) : Nat.gcd k q=1.
Proof.
  destruct (proj2 pr _ (Nat.gcd_divide_r k q)) as [e|e];[easy|].
  pose proof (Nat.gcd_divide_l k q) as v;rewrite e in v;easy.
Qed.

Lemma join_row n x q (pr:D.prime q) :
    exists y, y mod q=x mod q /\ forall d,0<d<q -> y mod d=n mod d.
Proof.
  set (K:=family (q-1)). pose proof (proj1 pr).
  assert (yes:Nat.gcd K q=1) by (apply coprime;[easy|apply outside;easy || lia]).
  destruct (Nat.gcd_bezout_pos K q (regular _)) as [u [v E]];rewrite yes in E.
  destruct (Nat.gcd_bezout_pos q K ltac:(lia)) as [w [r A]];rewrite Nat.gcd_comm,yes in A.
  exists (x*(u*K)+n*(w*q));split.
  - replace (x*(u*K)+n*(w*q)) with (x+(x*v+n*w)*q) by (rewrite E;ring).
    apply Nat.Div0.mod_add.
  - intros d low. destruct (in_small (q-1) d ltac:(lia)) as [c C];fold K in C.
    replace (x*(u*K)+n*(w*q)) with (n+((x*u+n*r)*c)*d) by (rewrite A,C;ring).
    apply Nat.Div0.mod_add.
Qed.
Lemma transport q n m (pr:D.prime q) (large:16<q) (e:n mod q=m mod q) :
    R.ways n 16 mod q=R.ways m 16 mod q.
Proof. rewrite (row_digit _ n _ pr large),(row_digit _ m _ pr large),e;easy. Qed.

Theorem assemble Q b
   (h:forall p,D.prime p -> 16<p -> p<=Q -> exists x,R.ways x 16 mod p=2^b mod p) :
   exists n,fits Q n b.
Proof.
  induction Q as [|Q IH];[exists 0;intros p a lt hi;lia|].
  destruct (IH ltac:(intros;apply h;easy || lia)) as [n ok].
  destruct (le_dec (S Q) 16) as [tiny|large].
  - exists n;intros p a lt hi;lia.
  - destruct (prime_dec (S Q)) as [pr|np].
    + destruct (h _ pr ltac:(lia) ltac:(lia)) as [x E].
      destruct (join_row n x _ pr) as [y [u v]]. exists y.
      intros p a lt hi. destruct (Nat.eq_dec p (S Q)) as [->|ne].
      * rewrite (transport _ _ _ pr lt u);exact E.
      * rewrite (transport p y n a lt (v p ltac:(lia)));apply ok;easy || lia.
    + exists n;intros p a lt hi. apply ok;[easy|easy|]. destruct (Nat.eq_dec p (S Q));[subst;easy|lia].
Qed.
Lemma returns q (pr:D.prime q) (a:2<q) :
    2^(q-1) mod q = 1.
Proof.
  assert (row:forall k,k<q->R.ways q k mod q=1).
  { induction k as [|k IH];intro hi.
    - change (1 mod q=1);apply Nat.mod_small;lia.
    - cbn [R.ways];rewrite Nat.Div0.add_mod,IH by lia.
      pose proof (proj2 (Nat.Lcm0.mod_divide _ _)
        (F.primeGap q (S k) pr ltac:(lia))) as z.
      rewrite z,Nat.add_0_r,Nat.mod_small;lia. }
  assert (pow:2^q mod q=2).
  { pose proof (R.all q) as E;unfold OddArithmetic.power in E.
    replace (2^q) with (R.ways q q) by easy.
    replace (R.ways q q) with (R.ways q (q-1)+F.bin q q) by
      (destruct q;[lia|simpl Nat.sub;rewrite Nat.sub_0_r;easy]).
    rewrite F.edge,Nat.Div0.add_mod,row by lia.
    rewrite (Nat.mod_small 1 q),(Nat.mod_small (1+1) q) by lia;easy. }
  assert (H:Nat.divide q (2^q-2)).
  { exists (2^q/q);pose proof (Nat.div_mod (2^q) q ltac:(lia));nia. }
  replace (2^q-2) with (2*(2^(q-1)-1)) in H by
    (assert (Y:2^q=2*2^(q-1)) by (rewrite <-Nat.pow_succ_r';f_equal;lia);nia).
  destruct (D.splitPrime _ _ _ pr H) as [d|[v e]].
  - pose proof (Nat.divide_pos_le q 2 ltac:(lia) d);lia.
  - assert (k:1<2^(q-1)) by (apply Nat.pow_gt_1;lia).
    replace (2^(q-1)) with (1+v*q) by lia.
    rewrite Nat.Div0.mod_add,Nat.mod_small;lia.
Qed.
