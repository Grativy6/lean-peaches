From Stdlib Require Import Arith ZArith Lia List Permutation.
Require Import Twins Prices Inventory.
Import ListNotations.
Open Scope Z_scope.

Definition gross c(r:Row):=map(fun x=>x+Z.of_nat c)r.
Definition book c(r:Row):Feed:=fun t=>sum(firstn t(gross c r)).
Definition value c r:=net c(book c r).
Definition sound c(r:Row):=forall x,In x r-> -Z.of_nat c<=x.
Definition row x r m s z(tail:Row):=1::x::(-r)::m::(-s)::z::tail.
Definition turned x r m s z(tail:Row):=1::(-r)::x::m::z::(-s)::tail.

Lemma zero c ns:value c ns 0%nat=0.
Proof. unfold value,net,book;cbn[firstn sum];lia. Qed.
Lemma next c x ns t:value c(x::ns)(S t)=x+value c ns t.
Proof.
 unfold value,net,book,gross;cbn[firstn sum map].
 rewrite Nat2Z.inj_succ;nia.
Qed.
Lemma genuine c ns(h:sound c ns):Valid(book c ns).
Proof.
 split;[reflexivity|].
 induction ns as[|x ns ih].
 - intros[|t];reflexivity.
 - pose proof(h x(or_introl eq_refl))as le.
   assert(good:sound c ns)by(intros y m;apply h;now right).
   intros[|t].
   + unfold book,gross;cbn[map firstn sum];lia.
   + specialize(ih good t). unfold book,gross in *. cbn[map firstn sum]in *;lia.
Qed.

Theorem later c ns t:value c ns t<=sum(firstn t ns).
Proof.
 revert t;induction ns as[|x ns ih];intro t.
 - unfold value,net,book,gross. destruct t;cbn[map firstn sum];nia.
 - destruct t as[|t];[rewrite zero;reflexivity|].
   rewrite next. cbn[firstn sum]. specialize(ih t);lia.
Qed.

Theorem twoEdits c x r m s z tail t:
 edit(book c(row x r m s z tail))1%nat 4%nat t=book c(turned x r m s z tail)t.
Proof.
 unfold edit,row,turned,swap,gain,swap,gain,book,gross.
 do 6(destruct t as[|t];[cbn[Nat.eqb firstn map sum];lia|]).
 cbn[Nat.eqb firstn map sum];lia.
Qed.

Theorem validBoth c x r m s z tail(h:sound c(row x r m s z tail)):
 Valid(book c(row x r m s z tail)) /\ Valid(edit(book c(row x r m s z tail))1%nat 4%nat).
Proof. split;[now apply genuine|apply valid_swap,valid_swap,genuine;assumption]. Qed.

Theorem editsStock x r m s z tail:
 Permutation (turned x r m s z tail)(row x r m s z tail).
Proof.
 unfold row,turned. apply perm_skip.
 eapply Permutation_trans;[apply perm_swap|].
 apply perm_skip,perm_skip,perm_skip,perm_swap.
Qed.
