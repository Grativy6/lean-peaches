From Stdlib Require Import Arith ZArith Lia List Permutation.
Require Import Twins Prices Inventory Feeds EveryChange Messages Supply.
Import ListNotations.
Open Scope Z_scope.

Lemma bounds c A(range:interior c A)x(mem:In x(supply c A)):
 -Z.of_nat c<=x<=Z.of_nat c.
Proof. destruct(field _ _ _ mem)as[e|[e|m]];[lia|lia|specialize(range x m);lia]. Qed.

Theorem witness c A w(range:interior c A)(hw:In w A):support c A w.
Proof.
 set(r:=chosen c A w).
 assert(perm:Permutation r(supply c A))by(unfold r;now apply uses).
 assert(ok:Valid(book c r)).
 { apply genuine;intros x mem.
   exact(proj1(bounds _ _ range _ (Permutation_in x perm mem))). }
 pose proof(range _ hw)as lim.
 assert(h:value c r 1%nat=Z.of_nat c /\ value c r 2%nat=2*Z.of_nat c /\
    value c r 3%nat=Z.of_nat c /\ value c r 4%nat=Z.of_nat c+w /\
    value c r 5%nat=w /\ value c r 6%nat=Z.of_nat c+w /\ bill c r 2%nat=0 /\
    bill c r 5%nat=2*Z.of_nat c+w).
 { pose proof(header c(Z.of_nat c)(Z.of_nat c)(-Z.of_nat c)w(-Z.of_nat c)(Z.of_nat c)
       (-Z.of_nat c::padding c(erase A w)))as p.
   cbv zeta in p. unfold r,chosen;lia. }
 assert(endAt:forall t,(6<=t)%nat->value c r t<=Z.of_nat c+w).
 { intros t hi.
   assert(good:interior c(erase A w)).
   { intros y m;apply range;exact(keep _ _ _ m). }
   assert(le:forall i,value c(-Z.of_nat c::padding c(erase A w))i<=0).
   { intros[|i];[rewrite zero;lia|rewrite next]. pose proof(ceiling _ _ i good);lia. }
   replace t with(S(S(S(S(S(S(t-6)))))))by lia.
   unfold r,chosen;rewrite next,next,next,next,next,next. specialize(le(t-6)%nat);lia. }
 pose proof(zero c r).
 assert(regular:forall t,t<>2%nat->t<>5%nat->
    value c r t<2*Z.of_nat c /\ value c r t<2*Z.of_nat c+w).
 { intros t i j;destruct(Nat.le_gt_cases 6 t).
   - specialize(endAt t ltac:(lia));lia.
   - do 6(destruct t as[|t];[lia|]);lia. }
 assert(a:Best(value c r)2%nat).
 { intros t i. destruct(Nat.eq_dec t 5)as[->|j];[lia|]. specialize(regular t i j);lia. }
 assert(b:Best(bill c r)5%nat).
 { intros t j. destruct(Nat.eq_dec t 2)as[->|i];[lia|].
   rewrite notElsewhere by assumption. specialize(regular t i j);lia. }
 assert(recorded:log(value c r)(bill c r)1%nat 4%nat (2*Z.of_nat c)(2*Z.of_nat c)).
 { intro t. change(bill c r t-value c r t=
    if Nat.eqb t 2 then -(2*Z.of_nat c)else if Nat.eqb t 5 then 2*Z.of_nat c else 0).
   destruct(Nat.eqb_spec t 2)as[->|i];[lia|]. destruct(Nat.eqb_spec t 5)as[->|j];[lia|].
   rewrite notElsewhere by assumption;lia. }
 exists r. split;[assumption|split;[lia|]]. split;[unfold apart;lia|].
 split;[exact ok|split;[exact a|split;[exact b|split;[exact recorded|]]]].
 change(bill c r 5%nat-value c r 2%nat=w);lia.
Qed.

Theorem only c A w(pos:(0<c)%nat)(range:interior c A)(live:A<>[])(h:support c A w):In w A.
Proof.
 destruct h as[r[perm[_ run]]].
 assert(many:(6<=length r)%nat).
 { rewrite(Permutation_length perm). destruct A as[|v A];[contradiction|].
   cbn[supply padding flat_map app length];lia. }
 destruct r as[|a[|x[|y[|m[|p[|q tail]]]]]];try(cbn[length]in many;lia).
 set(R:=a::x::y::m::p::q::tail)in *.
 pose proof(header c a x y m p q tail)as data;cbv zeta in data.
 assert(caps:forall j,In j R-> -Z.of_nat c<=j<=Z.of_nat c).
 { intros j hit;exact(bounds _ _ range _ (Permutation_in j perm hit)). }
 pose proof(caps x ltac:(unfold R;cbn[In];tauto)).
 pose proof(caps y ltac:(unfold R;cbn[In];tauto)).
 pose proof(caps p ltac:(unfold R;cbn[In];tauto)).
 pose proof(caps q ltac:(unfold R;cbn[In];tauto)).
 assert(hit:possible(2*Z.of_nat c)(2*Z.of_nat c)w)
    by(exists c,1%nat,4%nat,(book c R);exact run).
 pose proof(proj1(sharp _ _ _)hit)as interval;unfold within in interval.
 replace (2*Z.of_nat c/2)with(Z.of_nat c)in interval
   by(rewrite Z.mul_comm,Z.div_mul;lia).
 destruct run as[_[_[_[_[rec top]]]]].
 change(log(value c R)(bill c R)1%nat 4%nat(2*Z.of_nat c)(2*Z.of_nat c))in rec.
 change(bill c R 5%nat-value c R 2%nat=w)in top.
 assert(two:bill c R 2%nat-value c R 2%nat= -(2*Z.of_nat c))by exact(rec 2%nat).
 assert(five:bill c R 5%nat-value c R 5%nat=2*Z.of_nat c)by exact(rec 5%nat).
 unfold R in top,two,five. assert(eq:m=w)by lia.
 assert(mid:In m(supply c A)).
 { apply(Permutation_in m perm);unfold R;cbn[In];tauto. }
 rewrite eq in mid;destruct(field _ _ _ mid)as[e|[e|yes]];[lia|lia|assumption].
Qed.
Theorem arbitrary c A w(pos:(0<c)%nat)(range:interior c A)(live:A<>[]):
 support c A w<->In w A.
Proof. split;[now apply only|now apply witness]. Qed.
