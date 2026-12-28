From Stdlib Require Import Arith ZArith Lia List Permutation.
Require Import Twins Prices.
Import ListNotations.
Open Scope Z_scope.
Definition Row:=list Z.
Fixpoint sum(r:Row):Z:=match r with []=>0|x::s=>x+sum s end.
Fixpoint pool(k:nat):Row:=
 match k with 0%nat=>[0]
 |S i=> (-(Z.of_nat i+1))::(pool i++[Z.of_nat i+1])end.
Fixpoint erase(r:Row)(x:Z):Row:=
 match r with []=>[]|y::s=>if Z.eqb y x then s else y::erase s x end.
Definition rest k z:=erase(pool k)z.
Fixpoint rising(r:Row):Prop:=
 match r with []=>True|y::s=>(forall z,In z s->y<=z) /\ rising s end.
Lemma sumAppend r s:sum(r++s)=sum r+sum s.
Proof. induction r as[|x r ih];cbn[app sum];lia. Qed.
Theorem sameSum (r s:Row)(p:Permutation r s):sum r=sum s.
Proof. induction p;cbn[sum]in *;lia. Qed.
Theorem allowed k z:In z(pool k)<-> -Z.of_nat k<=z<=Z.of_nat k.
Proof.
 induction k as[|k ih].
 - cbn[pool In];lia.
 - cbn[pool In];rewrite in_app_iff,ih;cbn[In];lia.
Qed.
Theorem balanced k:sum(pool k)=0.
Proof.
 induction k as[|k ih];[reflexivity|]. cbn[pool sum];rewrite sumAppend,ih;cbn[sum];lia.
Qed.
Lemma snoc r z(rise:rising r)(h:forall y,In y r->y<=z):rising(r++[z]).
Proof.
 induction r as[|x r ih];[cbn;tauto|]. destruct rise as[le good].
 cbn[app rising];split.
 - intros y m;apply in_app_or in m as[u|[e|[]]].
   + now apply le.
   + subst;apply h;now left.
 - apply ih;[assumption|intros;apply h;now right].
Qed.
Theorem sortedPool k:rising(pool k).
Proof.
 induction k as[|k ih];[cbn;tauto|]. cbn[pool rising];split.
 - intros y m;apply in_app_or in m as[u|[e|[]]];[apply allowed in u|];lia.
 - apply snoc;[assumption|]. intros y m;apply allowed in m;lia.
Qed.
Lemma pulled r z(h:In z r):Permutation(z::erase r z)r.
Proof.
 induction r as[|x r ih];[contradiction|]. cbn[erase].
 destruct(Z.eqb_spec x z)as[->|ne];[apply Permutation_refl|].
 destruct h as[e|m];[contradiction|].
 eapply Permutation_trans;[apply perm_swap|];apply perm_skip;now apply ih.
Qed.
Lemma keep r z(y:Z)(m:In y(erase r z)):In y r.
Proof.
 induction r as[|x r ih];[contradiction|]. cbn[erase]in m.
 destruct(Z.eqb x z);[now right|]. destruct m;[now left|right;now apply ih].
Qed.
Lemma ordered r z(h:rising r):rising(erase r z).
Proof.
 induction r as[|x r ih];[exact I|]. destruct h as[le good].
 cbn[erase];destruct(Z.eqb x z);[exact good|]. split;[|now apply ih].
 intros y m;apply le;exact(keep _ _ _ m).
Qed.
Theorem remainder k z(ok:In z(pool k)):
 rising(rest k z) /\ z+sum(rest k z)=0 /\ Permutation(z::rest k z)(pool k).
Proof.
 pose proof(pulled _ _ ok)as p. split;[apply ordered;apply sortedPool|].
 split;[|exact p]. pose proof(sameSum _ _ p)as h;rewrite balanced in h;exact h.
Qed.
Lemma positiveEnd r t(h:forall x,In x r->0<=x):sum(firstn t r)<=sum r.
Proof.
 revert t. induction r as[|x r ih];intro t.
 - destruct t;cbn;lia.
 - assert(le:0<=x)by(apply h;now left).
   assert(low:forall y,In y r->0<=y)by(intros;apply h;now right).
   destruct t as[|t].
   + specialize(ih low 0%nat);cbn in ih;cbn[firstn sum];lia.
   + specialize(ih low t);cbn[firstn sum];lia.
Qed.
Theorem endBest r t(h:rising r):sum(firstn t r)<=0 \/ sum(firstn t r)<=sum r.
Proof.
 revert t. induction r as[|x r ih];intros t.
 - destruct t;cbn;lia.
 - destruct h as[le good].
   destruct(Z.le_gt_cases x 0)as[low|high].
   + destruct t as[|t];[left;cbn;lia|]. specialize(ih good t);cbn[firstn sum];lia.
   + right;apply positiveEnd. intros y [e|m];[lia|specialize(le y m);lia].
Qed.
