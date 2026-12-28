(* Exact coefficient lists in increasing order. A monic polynomial is
   presented by all its coefficients except the final 1. *)
From Stdlib Require Import Arith ZArith List Lia.
Require Import LiftBits WordRows LocalSamples Denominators.
Import ListNotations.
Open Scope Z_scope.

Definition pol := list Z.
Definition mon (f:pol) : pol := f++[1].
Definition zero (f:pol) : pol := repeat 0 (length f).
Fixpoint add (u v:pol) : pol :=
  match u,v with
  | [],_=>v
  | _,[]=>u
  | x::xs,y::ys=>(x+y)::add xs ys
  end.
Definition minus (u v:pol) := add u (times (-1) v).
Fixpoint mulp (u v:pol) : pol :=
  match u with
  | []=>[]
  | a::s=>add (times a v) (0::mulp s v)
  end.
Fixpoint powp (u:pol) n :=
  match n with O=>[1] | S k=>mulp u (powp u k) end.

Definition step (f:pol) a (s:pol) := add (a::removelast s) (times (-last s 0) f).
Fixpoint red (f p:pol) : pol :=
  match p with
  | []=>zero f
  | a::s=>step f a (red f s)
  end.

Lemma ev_cons a l x : val (a::l) x=a+x*val l x.
Proof. reflexivity. Qed.
Lemma ev_nil x : val [] x=0.
Proof. reflexivity. Qed.
Lemma ev_const c x : val [c] x=c.
Proof. rewrite ev_cons,ev_nil;ring. Qed.
Lemma ev_zero f x : val (zero f) x=0.
Proof. unfold zero. induction (length f);[reflexivity|]. cbn [repeat]. rewrite ev_cons,IHn;ring. Qed.
Lemma ev_add p q x : val (add p q) x=val p x+val q x.
Proof.
  revert q. induction p as [|a p ih];intros [|b q];cbn [add];rewrite ?ev_nil;try ring.
  rewrite !ev_cons,ih. ring.
Qed.
Lemma len_add p q : length (add p q)=Nat.max (length p) (length q).
Proof. revert q. induction p;destruct q;cbn;try reflexivity;now rewrite IHp. Qed.
Lemma ev_minus p q x : val (minus p q) x=val p x-val q x.
Proof. unfold minus. rewrite ev_add,at_times;ring. Qed.
Lemma ev_mul p q x : val (mulp p q) x=val p x*val q x.
Proof.
  induction p as [|a p ih];cbn [mulp].
  - rewrite !ev_nil;ring.
  - rewrite ev_add,at_times,!ev_cons,ih;ring.
Qed.
Lemma ev_pow p n x : val (powp p n) x=val p x^Z.of_nat n.
Proof.
  induction n as [|n ih];[cbn [powp];rewrite ev_const;reflexivity|].
  cbn [powp]. rewrite ev_mul,ih,Nat2Z.inj_succ,Z.pow_succ_r by lia. reflexivity.
Qed.

Lemma add_end p q x y (len:length p=length q) :
    add (p++[x]) (q++[y])=add p q++[x+y].
Proof.
  revert q len. induction p as [|a p ih];intros [|b q] m;cbn in *;try discriminate;try reflexivity.
  now rewrite ih by lia.
Qed.
Lemma ev_end p a x :
    val (p++[a]) x=val p x+x^Z.of_nat (length p)*a.
Proof.
  induction p as [|u p ih];cbn [app length].
  - rewrite ev_const,ev_nil. change (Z.of_nat 0) with 0. ring.
  - rewrite !ev_cons,ih,Nat2Z.inj_succ,Z.pow_succ_r by lia. ring.
Qed.
Lemma len_step f a s (pos:(0<length f)%nat) (len:length s=length f) :
    length (step f a s)=length f.
Proof.
  assert (ne:s<>[]) by (intro h;subst;cbn in *;lia).
  pose proof (f_equal (@length Z) (@app_removelast_last Z s 0 ne)) as v.
  rewrite length_app in v. unfold step,times. rewrite len_add,length_map. cbn [length] in *. lia.
Qed.
Lemma length_red f p (pos:(0<length f)%nat) : length (red f p)=length f.
Proof. induction p;[apply repeat_length|]. now apply len_step. Qed.

Lemma flatten f a s (pos:(0<length f)%nat) (len:length s=length f) :
    step f a s++[0]=add (a::s) (times (-last s 0) (mon f)).
Proof.
  assert (ne:s<>[]) by (intro g;subst;cbn in *;lia).
  pose proof (@app_removelast_last Z s 0 ne) as e.
  unfold step,times,mon. rewrite e at 3.
  change (add (a::removelast s) (map (Z.mul (-last s 0)) f)++[0]=
     add ((a::removelast s)++[last s 0]) (map (Z.mul (-last s 0)) (f++[1]))).
  rewrite map_app. cbn [map]. rewrite add_end.
  - replace (last s 0+ -last s 0*1) with 0 by ring; reflexivity.
  - rewrite length_map. apply (f_equal (@length Z)) in e. rewrite length_app in e. cbn in *;lia.
Qed.

Lemma step_eq f a s x (pos:(0<length f)%nat) (len:length s=length f) :
    val (step f a s) x=a+x*val s x-last s 0*val (mon f) x.
Proof.
  pose proof (f_equal (fun z=>val z x) (flatten f a s pos len)) as t.
  cbv beta in t. rewrite ev_end,ev_add,ev_cons,at_times in t. nia.
Qed.

Theorem reduced f p x (pos:(0<length f)%nat) :
    (val (mon f) x | val (red f p) x-val p x).
Proof.
  induction p as [|a s [q h]];cbn [red].
  - rewrite ev_zero,ev_nil;apply Z.divide_0_r.
  - rewrite step_eq,ev_cons by (auto using length_red).
    exists (x*q-last (red f s) 0).
    replace (val (red f s) x) with (val s x+q*val (mon f) x) by lia. ring.
Qed.
