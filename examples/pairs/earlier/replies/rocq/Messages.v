From Stdlib Require Import Arith ZArith Lia List Permutation.
Require Meter.
Require Import Twins Prices Inventory Feeds Sharp EveryChange.
Open Scope Z_scope.

Definition Scene d h c i j r w:=
 let f:=book c r in
 apart i j /\ Valid f /\ Best(net c f)(S i) /\ Best(net c(edit f i j))(S j) /\
 log(net c f)(net c(edit f i j))i j d h /\
 outcome(net c f)(net c(edit f i j))i j=w.
Definition Encoder:=nat->nat->nat->Row->nat.
Definition usable d h m(tag:Encoder):=
 (forall c i j r w,Scene d h c i j r w->(tag c i j r<m)%nat) /\
 forall c i j r s w z,Scene d h c i j r w->Scene d h c i j s z->
 Permutation(gross c r)(gross c s)->value c r(S i)=value c s(S i)->
 tag c i j r=tag c i j s->w=z.
Definition priced d h m:=exists tag,usable d h m tag.
Definition count d h:=Z.to_nat(d/2+h/2-1).
Definition rank d w:=Z.to_nat(w+d/2-1).
Definition changeAt h c i j r:=value c r(S j)+h-value c r(S i).
Definition send d h:Encoder:=fun c i j r=>rank d(changeAt h c i j r).
Definition decode d(x:nat):=Z.of_nat x+1-d/2.

Theorem predict d h c i j r w(ok:Scene d h c i j r w):changeAt h c i j r=w.
Proof.
 destruct ok as[sep[_[_[_[seen hwin]]]]].
 pose proof(seen(S j))as e. unfold apart in sep.
 rewrite(proj2(Nat.eqb_neq(S j)(S i))ltac:(lia)),Nat.eqb_refl in e.
 unfold changeAt,value;unfold outcome in hwin;lia.
Qed.
Theorem roundTrip d h c i j r w(ok:Scene d h c i j r w):
 (send d h c i j r<count d h)%nat /\ decode d(send d h c i j r)=w.
Proof.
 assert(p:possible d h w)by(exists c,i,j,(book c r);exact ok).
 pose proof(proj1(sharp d h w)p)as bound.
 unfold send;rewrite(predict _ _ _ _ _ _ _ ok);unfold within in bound.
 unfold decode,rank,count;lia.
Qed.
Theorem enough d h m(cap:(count d h<=m)%nat):usable d h m(send d h).
Proof.
 split.
 - intros c i j r w ok. pose proof(proj1(roundTrip _ _ _ _ _ _ _ ok));lia.
 - intros c i j r s w z one two _ _ same.
   pose proof(proj2(roundTrip _ _ _ _ _ _ _ one))as e.
   rewrite same,(proj2(roundTrip _ _ _ _ _ _ _ two))in e;now symmetry.
Qed.
Definition ticket d h t:=original d h(decode d t).
Lemma legal d h i(ld:2<=d)(lh:2<=h)(lt:(i<count d h)%nat):
 within d h(decode d i).
Proof. unfold count in lt;unfold within,decode;lia. Qed.
Theorem realized d h w(ld:2<=d)(lh:2<=h)(ok:within d h w):
 Scene d h(toll d h)1%nat 4%nat(original d h w)w.
Proof.
 destruct(winners _ _ _ ld lh ok)as[a b].
 split;[unfold apart;lia|split;[exact(proj1(feasible _ _ _ ld lh ok))|]].
 split;[exact a|split;[exact b|split;[exact(exactLog _ _ _)|]]].
 change(new d h w 5%nat-old d h w 2%nat=w).
 pose proof(scores d h w);lia.
Qed.

Theorem separate d h m tag i j(ld:2<=d)(lh:2<=h)(reads:usable d h m tag)
 (li:(i<count d h)%nat)(lj:(j<count d h)%nat)
 (same:tag(toll d h)1%nat 4%nat(ticket d h i)=tag(toll d h)1%nat 4%nat(ticket d h j)):i=j.
Proof.
 pose proof(legal _ _ _ ld lh li)as a;pose proof(legal _ _ _ ld lh lj)as b.
 pose proof(Permutation_trans(proj1(inventory _ _ _ ld lh a))
                (Permutation_sym(proj1(inventory _ _ _ ld lh b))))as common.
 assert(score:value(toll d h)(ticket d h i)2%nat=value(toll d h)(ticket d h j)2%nat).
 { change(old d h(decode d i)2%nat=old d h(decode d j)2%nat).
   pose proof(scores d h(decode d i)). pose proof(scores d h(decode d j));lia. }
 pose proof(proj2 reads _ _ _ _ _ _ _ (realized _ _ _ ld lh a)
     (realized _ _ _ ld lh b)common score same)as eq.
 unfold decode in eq;lia.
Qed.
Theorem needed d h m(ld:2<=d)(lh:2<=h)(claim:priced d h m):(count d h<=m)%nat.
Proof.
 destruct claim as[tag ok].
 apply(Meter.capacity _ _ (fun i=>tag(toll d h)1%nat 4%nat(ticket d h i))).
 - intros i li;exact(proj1 ok _ _ _ _ _ (realized _ _ _ ld lh(legal _ _ _ ld lh li))).
 - intros i j li lj same. exact(separate _ _ _ _ _ _ ld lh ok li lj same).
Qed.
Theorem price d h m(ld:2<=d)(lh:2<=h):priced d h m<->(count d h<=m)%nat.
Proof. split;[now apply needed|intro cap;exists(send d h);now apply enough]. Qed.
