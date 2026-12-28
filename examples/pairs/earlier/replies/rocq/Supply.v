From Stdlib Require Import Arith ZArith Lia List Permutation.
Require Import Twins Prices Inventory Feeds EveryChange Messages.
Import ListNotations.
Open Scope Z_scope.
Definition interior c(A:Row):=forall w,In w A-> -Z.of_nat c<w<Z.of_nat c.
Definition padding c(A:Row):=flat_map(fun w=> [-Z.of_nat c;w])A.
Definition supply c(A:Row):Row:=
 Z.of_nat c::Z.of_nat c::(-Z.of_nat c)::(-Z.of_nat c)::Z.of_nat c::padding c A.
Definition chosen c(A:Row) w:Row:=
 Z.of_nat c::Z.of_nat c::(-Z.of_nat c)::w::(-Z.of_nat c)::Z.of_nat c::
 (-Z.of_nat c)::padding c(erase A w).
Definition bill c r:=net c(edit(book c r)1%nat 4%nat).
Definition support c A w:=
 exists r,Permutation r(supply c A) /\ value c r 2%nat=2*Z.of_nat c /\
 Scene (2*Z.of_nat c)(2*Z.of_nat c)c 1%nat 4%nat r w.

Theorem uses c A w(hw:In w A):Permutation(chosen c A w)(supply c A).
Proof.
 assert(fromPool:Permutation (-Z.of_nat c::w::padding c(erase A w))(padding c A)).
 { change(Permutation(padding c(w::erase A w))(padding c A)).
   unfold padding;apply Permutation_flat_map;now apply pulled. }
 unfold chosen,supply. apply perm_skip,perm_skip,perm_skip.
 apply Permutation_trans with ([-Z.of_nat c;Z.of_nat c;-Z.of_nat c]++w::padding c(erase A w)).
 - apply(Permutation_middle [-Z.of_nat c;Z.of_nat c;-Z.of_nat c]).
 - apply perm_skip,perm_skip;exact fromPool.
Qed.
Lemma field c A x:In x(supply c A)->x=Z.of_nat c \/ x= -Z.of_nat c \/ In x A.
Proof.
 cbn[supply In];intros[e|[e|[e|[e|[e|tail]]]]];try(solve[left;lia|right;left;lia]).
 unfold padding in tail;apply in_flat_map in tail as[y[m eq]];cbn[In]in eq;intuition congruence.
Qed.
Theorem ceiling c A t(range:interior c A):value c(padding c A)t<=0.
Proof.
 revert t;induction A as[|x A ih];intro t.
 - pose proof(later c [] t);destruct t;cbn[firstn sum]in *;exact H.
 - pose proof(range _ (or_introl eq_refl)).
   assert(ok:interior c A)by(intros y m;apply range;now right).
   change(value c(-Z.of_nat c::x::padding c A)t<=0).
   destruct t as[|t];[rewrite zero;lia|rewrite next].
   destruct t as[|t];[rewrite zero;lia|rewrite next]. specialize(ih ok t);lia.
Qed.

Theorem header c a x y m p q(tail:Row):
 let r:=a::x::y::m::p::q::tail in
 value c r 1%nat=a /\ value c r 2%nat=a+x /\ value c r 3%nat=a+x+y /\
 value c r 4%nat=a+x+y+m /\ value c r 5%nat=a+x+y+m+p /\
 value c r 6%nat=a+x+y+m+p+q /\ bill c r 2%nat=a+y /\ bill c r 5%nat=a+x+y+m+q.
Proof.
 cbv zeta;unfold value,bill,edit,net,swap,gain,swap,gain,book,gross.
 cbn[map firstn sum Nat.eqb];lia.
Qed.
Theorem notElsewhere c r t(i:t<>2%nat)(j:t<>5%nat):bill c r t=value c r t.
Proof. unfold bill,edit,value;rewrite !unchanged_net by assumption;reflexivity. Qed.
