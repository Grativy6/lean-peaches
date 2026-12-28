From Stdlib Require Import ZArith Lia List Bool Arith MSets.MSetPositive.
Require FlatRoster DeeperRows RowScale.
Import ListNotations.
Require Import ResidueRow.
Local Open Scope Z_scope.

Definition wraps q m := 2^m mod q=1.
Definition seen m b := exists n:nat, forall p:nat,D.prime p -> (16<p)%nat ->
    wraps (Z.of_nat p) m -> val (Z.of_nat p) n 16=2^b mod (Z.of_nat p).

Lemma power_one q x t (lo:1<q) (h:x mod q=1) (a:0<=t) : x^t mod q=1.
Proof.
  replace t with (Z.of_nat (Z.to_nat t)) by (apply Z2Nat.id;lia).
  generalize (Z.to_nat t). intro k. induction k.
  - rewrite Z.pow_0_r;apply Z.mod_small;lia.
  - rewrite Nat2Z.inj_succ,Z.pow_succ_r,Z.mul_mod by lia.
    rewrite h,IHk. apply Z.mod_small;lia.

Qed.
Lemma cycle_more q d m (lo:1<q) (small:0<d) (pos:0<=m)
   (div:m mod d=0) (u:wraps q d) : wraps q m.
Proof.
  unfold wraps in *.
  replace m with (d*(m/d)) at 1 by (pose proof (Z.div_mod m d ltac:(lia));lia).
  rewrite Z.pow_mul_r by (try apply Z.div_pos;lia).
  apply power_one;[easy|easy|apply Z.div_pos;lia].
Qed.
Lemma shifted q d b (high:1<q) (size:0<d) (pos:0<=b)
    (loop:wraps q d) : 2^b mod q=2^(b mod d) mod q.
Proof.
  pose proof (Z.mod_pos_bound b d size).
  pose proof (Z.div_pos b d pos size).
  replace b with (b mod d+d*(b/d)) at 1 by (pose proof (Z.div_mod b d ltac:(lia));lia).
  rewrite Z.pow_add_r,Z.pow_mul_r,Z.mul_mod by lia.
  rewrite (power_one q _ (b/d) high loop ltac:(lia)),Z.mul_1_r,Z.mod_mod by lia;easy.
Qed.

(* Enumerate the possible exponent labels once for this prime. *)
Fixpoint orbit (fuel:nat) (q i x:Z) (rows kept:P.t) : Z*P.t :=
 match fuel with
 | O=>(x,kept)
 | S j=>
   let more := if P.mem (key x) rows then P.add (key i) kept else kept in
   orbit j q (Z.succ i) (add q x x) rows more end.
Definition dial q d := orbit (Z.to_nat d) q 0 1 (image q) P.empty.

Lemma roll q i (pos:0<q) (hi:0<=i) :
   add q (2^i mod q) (2^i mod q)=2^Z.succ i mod q.
Proof. rewrite adds,Z.pow_succ_r by lia. f_equal;ring. Qed.
Lemma elapsed k q i rows kept (pos:0<q) (a:0<=i) :
   fst (orbit k q i (2^i mod q) rows kept)=2^(i+Z.of_nat k) mod q.
Proof.
  revert i a kept. induction k;intros i h kept.
  - cbn [orbit fst]. rewrite Nat2Z.inj_0,Z.add_0_r;easy.
  - cbn [orbit]. rewrite roll by lia. rewrite IHk by lia.
    rewrite Nat2Z.inj_succ;replace (i+Z.succ (Z.of_nat k)) with (Z.succ i+Z.of_nat k) by lia;easy.
Qed.
Lemma loop_test q d (lo:1<q) (size:0<d) :
    fst (dial q d)=1 -> wraps q d.
Proof.
  pose proof (elapsed (Z.to_nat d) q 0 (image q) P.empty ltac:(lia) ltac:(lia)) as H.
  rewrite Z.pow_0_r,(Z.mod_small 1 q),Z.add_0_l,Z2Nat.id in H by lia.
  unfold wraps. rewrite <-H;easy.
Qed.
Lemma included k q i x rows kept r :
    P.In r kept -> P.In r (snd (orbit k q i x rows kept)).
Proof.
  revert i x kept;induction k;intros i x kept h;[easy|].
  cbn [orbit];apply IHk. destruct (P.mem _ _);[apply P.add_spec;auto|exact h].
Qed.
Lemma retained k q i rows kept r (lo:1<q) (a:0<=i)
    (range:i<=r<i+Z.of_nat k) (good:P.In (key (2^r mod q)) rows) :
    P.In (key r) (snd (orbit k q i (2^i mod q) rows kept)).
Proof.
  revert i a range kept. induction k;intros i h cap kept.
  - rewrite Nat2Z.inj_0 in cap;lia.
  - rewrite Nat2Z.inj_succ in cap. cbn [orbit].
    destruct (Z.eq_dec r i) as [->|e].
    + rewrite (proj2 (P.mem_spec _ _) good). apply included,P.add_spec;auto.
    + rewrite roll by lia;apply IHk;lia.
Qed.

Theorem admitted_point q d b (lo:16<q) (live:0<d)
    (pr:D.prime (Z.to_nat q)) (pos:0<=b)
    (eq:exists n, val q n 16=2^b mod q) (loop:wraps q d) :
   P.mem (key (b mod d)) (snd (dial q d))=true.
Proof.
  apply P.mem_spec. unfold dial.
  replace 1 with (2^0 mod q) at 1 by (rewrite Z.pow_0_r;apply Z.mod_small;lia).
  apply retained;[lia|lia|rewrite Z2Nat.id by lia;pose proof (Z.mod_pos_bound b d live);lia|].
  destruct eq as [n E]. rewrite <- (shifted q d b ltac:(lia) live pos loop),<-E.
  pose proof (complete (Z.to_nat q) n pr ltac:(lia)) as H.
  rewrite Z2Nat.id in H by lia;exact H.
Qed.
