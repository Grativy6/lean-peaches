From Stdlib Require Import Arith ZArith Bool List Lia.
Require Import Twins Prices Inventory Feeds EveryChange Neighbors.
Import ListNotations.
Open Scope Z_scope.
Definition shortCost d h:=Z.to_nat(d+h).
Definition trio d h w:=book(shortCost d h)[d+w;w-h;w].
Definition left d h w:=net(shortCost d h)(trio d h w).
Definition right d h w:=net(shortCost d h)(edit(trio d h w)1%nat 0%nat).

Theorem display d h w:left d h w 0%nat=0 /\ left d h w 1%nat=d+w /\
 left d h w 2%nat=d+2*w-h /\ right d h w 1%nat=w /\ right d h w 2%nat=d+2*w.
Proof.
 unfold left,right,net,trio,edit,swap,gain,swap,gain,book,gross.
 cbn[Nat.eqb firstn map sum];lia.
Qed.

Theorem fixedTail d h w t:left d h w(t+3)%nat=d+3*w-h-Z.of_nat(shortCost d h)*Z.of_nat t.
Proof.
 replace (t+3)%nat with(S(S(S t)))by lia.
 unfold left,net,trio,book,gross. cbn[firstn map sum].
 assert(e:firstn t ([]:Row)=[])by(destruct t;reflexivity).
 rewrite e,!Nat2Z.inj_succ;cbn[sum];nia.
Qed.

Theorem touchHit d h w(ld:1<=d)(lh:1<=h)(ok:wide d h w):touching d h w.
Proof.
 assert(good:Valid(trio d h w)).
 { apply genuine;intros x hit. cbn[In]in hit;unfold wide in ok;unfold shortCost;lia. }
 pose proof(display d h w)as data.
 assert(same:forall t,t<>1%nat->t<>2%nat->right d h w t=left d h w t).
 { intros t a b;unfold right,left,edit;rewrite !unchanged_net by assumption;reflexivity. }
 assert(receipt:log(left d h w)(right d h w)0%nat 1%nat d h).
 { intro t. change(right d h w t-left d h w t=
      if Nat.eqb t 1 then -d else if Nat.eqb t 2 then h else 0).
   destruct(Nat.eqb_spec t 1)as[->|ne];[lia|].
   destruct(Nat.eqb_spec t 2)as[->|other];[lia|].
   rewrite same by assumption;lia. }
 assert(move:outcome(left d h w)(right d h w)0%nat 1%nat=w).
 { change(right d h w 2%nat-left d h w 1%nat=w);lia. }
 unfold wide in ok.
 assert(endAt:forall t,(3<=t)%nat->
   left d h w t<left d h w 1%nat /\ left d h w t<right d h w 2%nat).
 { intros t ge. pose proof(fixedTail d h w(t-3)%nat)as e.
   replace (t-3+3)%nat with t in e by lia.
   assert(0<=Z.of_nat(shortCost d h)*Z.of_nat(t-3))by nia;lia. }
 pose proof(same 0%nat ltac:(lia)ltac:(lia))as base.
 exists(shortCost d h),0%nat,1%nat,(trio d h w).
 split;[unfold touch;auto|]. split;[exact good|].
 split;[|split;[|split;[exact receipt|exact move]]].
 - change(Best(left d h w)1%nat). intros t ne.
   destruct(Nat.le_gt_cases 3 t)as[ge|lt];[exact(proj1(endAt t ge))|].
   do 3(destruct t as[|t];[lia|]);lia.
 - change(Best(right d h w)2%nat). intros t ne.
   destruct(Nat.le_gt_cases 3 t)as[ge|lt].
   + rewrite same by lia;exact(proj2(endAt t ge)).
   + do 3(destruct t as[|t];[lia|]);lia.
Qed.
Theorem touchPrice d h w(ld:1<=d)(lh:1<=h):touching d h w<->wide d h w.
Proof.
 split;[|now apply touchHit]. intros[c[i[j[f[p[_[a[b[l <-]]]]]]]]].
 exact(touchBound _ _ _ _ _ _ p a b l).
Qed.
Theorem exception:touching 3 3 (-1) /\ ~possible 3 3 (-1).
Proof.
 rewrite(touchPrice 3 3 (-1)ltac:(lia)ltac:(lia)),sharp.
 unfold wide,within. replace(3/2)with 1 by reflexivity;lia.
Qed.
