From Stdlib Require Import Arith List Lia Permutation.
Require Import Covers16 Pieces16 Good16 All16 Rates16.
Import ListNotations.

Definition paid p v i j k zs :=
   (i=0 \/ 4*bill p a4=v) /\ (j=0 \/ 4*bill p b4=v) /\ (k=0 \/ 4*bill p c4=v) /\
   forall x,In x zs -> 2*bill p (eight x)=v.

Lemma price_tag i x v : i*v=4*(i*x) -> i=0 \/ 4*x=v.
Proof. intro h. destruct i;[now left|right]. nia. Qed.

Lemma paid_extra p v : Quote p v -> forall zs,usable zs ->
    length zs*v=2*bill (fun x=>bill p (eight x)) zs ->
    forall x,In x zs -> 2*bill p (eight x)=v.
Proof.
  intros q zs. induction zs as [|x s ih];intros g h z m;[contradiction|].
  assert (t:usable s) by (intros y u;exact (g y (or_intror u))).
  pose proof (extra_bill p v q s t).
  pose proof (priceE p v q x (g x (or_introl eq_refl))).
  cbn [length bill] in h. rewrite Nat.mul_succ_l in h.
  destruct m as [<-|m];[lia|apply (ih t);[lia|assumption]].
Qed.

Theorem paid_if p v i j k zs :
  Quote p v -> regular i j k zs -> bill p (pieces i j k zs)=v -> paid p v i j k zs.
Proof.
  intros q [g s] h. rewrite pieces_cost in h.
  pose proof (extra_bill _ _ q zs g).
  pose proof (pay_piece i _ _ (priceA _ _ q)). pose proof (pay_piece j _ _ (priceB _ _ q)).
  pose proof (pay_piece k _ _ (priceC _ _ q)).
  pose proof (f_equal (fun n=>n*v) s) as t. cbn beta in t.
  rewrite !Nat.mul_add_distr_r,<- Nat.mul_assoc in t.
  repeat split.
  - apply price_tag. lia.
  - apply price_tag. lia.
  - apply price_tag. lia.
  - exact (paid_extra p v q zs g ltac:(lia)).
Qed.

Lemma extra_congr zs (p f:nat->nat) : (forall x,In x zs -> p x=f x) -> bill p zs=bill f zs.
Proof.
  induction zs as [|x s ih];intro a;[reflexivity|].
  cbn [bill]. rewrite (a x (or_introl eq_refl)),ih;[reflexivity|intros y m;exact (a y (or_intror m))].
Qed.

Lemma sum_flat k xs : bill (fun _=>k) xs=length xs*k.
Proof. induction xs;cbn [bill length];[reflexivity|rewrite IHxs;ring]. Qed.

Theorem all_paid p v i j k zs : regular i j k zs -> paid p v i j k zs ->
   bill p (pieces i j k zs)=v.
Proof.
  intros [_ g] [[h|h] [[l|l] [[r|r] e]]];
   pose proof (extra_congr zs (fun x=>2*bill p (eight x)) (fun _=>v) e) as w;
   assert (eq:bill (fun x=>2*bill p (eight x)) zs=2*bill (fun x=>bill p (eight x)) zs)
     by (clear;induction zs;cbn [bill];lia);
   rewrite eq,sum_flat in w;rewrite pieces_cost;nia.
Qed.
