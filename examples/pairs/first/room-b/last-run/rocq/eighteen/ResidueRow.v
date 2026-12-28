From Stdlib Require Import ZArith Lia List Bool Arith MSets.MSetPositive.
Require FlatRoster DeeperRows RowScale.
Import ListNotations.

Module P := PositiveSet.
Module D := DeeperRows.
Module F := FlatRoster.
Module R := RowScale.

Lemma column p n i (prime:D.prime p) (h:i<p) :
    F.bin n i mod p = F.bin (n mod p) i mod p.
Proof.
  pose proof (proj1 prime).
  pose proof (F.blocks _ prime (n/p) (n mod p) (Nat.mod_upper_bound _ p ltac:(lia)) 0 i h) as E.
  replace (n/p*p+n mod p) with n in E by (pose proof (Nat.div_mod n p ltac:(lia));nia).
  rewrite Nat.mul_0_l,Nat.add_0_l,F.left,Nat.mul_1_l in E. exact E.
Qed.
Lemma row_digit p n k (prime:D.prime p) (h:k<p) :
    R.ways n k mod p = R.ways (n mod p) k mod p.
Proof.
  induction k as [|k IH];[easy|]. cbn [R.ways].
  rewrite (Nat.Div0.add_mod (R.ways n k)),(Nat.Div0.add_mod (R.ways (n mod p) k)),IH by lia.
  now rewrite (column _ n _ prime h).
Qed.

Local Open Scope Z_scope.
Definition key (x:Z) := Z.to_pos (x+1).
Definition add q a b := let t:=a+b in if t <? q then t else t-q.
Lemma adds q a b (h:0<q) :
   add q (a mod q) (b mod q)=(a+b) mod q.
Proof.
  unfold add;rewrite (Z.add_mod a b q) by lia.
  pose proof (Z.mod_pos_bound a q h). pose proof (Z.mod_pos_bound b q h).
  destruct (Z.ltb_spec (a mod q+b mod q) q) as [sm|hi].
  - symmetry;apply Z.mod_small;lia.
  - set (x:=a mod q+b mod q).
    replace (x mod q) with ((x-q+1*q) mod q) by (f_equal;ring).
    rewrite Z_mod_plus_full,Z.mod_small by (unfold x;lia);easy.
Qed.

(* Descending partial sums, from the requested allowance down to zero. *)
Definition val q n k := Z.of_nat (R.ways n k) mod q.
Fixpoint state q n k := match k with
 | O => [val q n O]
 | S j=> val q n k :: state q n j end.
Fixpoint advance q xs := match xs with
 | []=>[]
 | x::ys=>match ys with
          | []=>[x]
          | y::_=>add q x y :: advance q ys end end.
Lemma lead q n k : hd 0 (state q n k)=val q n k.
Proof. destruct k;reflexivity. Qed.
Lemma together q n k (h:0<q) :
    add q (val q n (S k)) (val q n k)=val q (S n) (S k).
Proof.
  unfold val;rewrite R.legal,Nat2Z.inj_add,adds by lia.
  rewrite Z.add_comm;easy.
Qed.
Lemma advances q n k (h:0<q) : advance q (state q n k)=state q (S n) k.
Proof.
  induction k as [|k IH];[easy|].
  destruct k as [|k].
  - change (add q (val q n 1) (val q n O)::advance q (state q n 0)=
       val q (S n) 1::state q (S n) 0). rewrite IH,together by lia;easy.
  - change (add q (val q n (S (S k))) (val q n (S k))::advance q (state q n (S k))=
       val q (S n) (S (S k))::state q (S n) (S k)). rewrite IH,together by lia;easy.
Qed.

Fixpoint collect (left:nat) (q:Z) (xs:list Z) (a:P.t) : P.t :=
  match left with
  | O=>a
  | S j=>collect j q (advance q xs) (P.add (key (hd 0 xs)) a) end.
Lemma keeps left q xs a y : P.In y a -> P.In y (collect left q xs a).
Proof.
  revert xs a;induction left;intros xs a h;[easy|].
  apply IHleft,P.add_spec;auto.
Qed.
Lemma stores left q n k a t (h:0<q) (l:(n<=t<n+left)%nat) :
   P.In (key (val q t k)) (collect left q (state q n k) a).
Proof.
  revert n a l;induction left as [|j IH];intros n a l;[lia|].
  cbn [collect];rewrite lead.
  destruct (Nat.eq_dec n t) as [->|e].
  - apply keeps,P.add_spec;auto.
  - rewrite advances by lia. apply IH;lia.
Qed.

Definition image q := collect (Z.to_nat q) q (state q 0 16) P.empty.
Theorem complete p n (pr:D.prime p) (lo:(16<p)%nat) :
    P.In (key (val (Z.of_nat p) n 16)) (image (Z.of_nat p)).
Proof.
  unfold image. rewrite Nat2Z.id.
  replace (val (Z.of_nat p) n 16) with (val (Z.of_nat p) (n mod p)%nat 16).
  - apply stores;[lia|pose proof (Nat.mod_upper_bound n p ltac:(lia));lia].
  - unfold val;rewrite <- !Nat2Z.inj_mod. f_equal;exact (eq_sym (row_digit _ _ _ pr lo)).
Qed.
