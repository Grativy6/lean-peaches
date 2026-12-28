From Stdlib Require Import Arith ZArith Lia List Permutation.
Require Import Twins Prices Inventory Feeds Sharp.
Open Scope Z_scope.

Theorem winners d h w(ld:2<=d)(lh:2<=h)(ok:within d h w):
 Best(old d h w)2%nat /\ Best(new d h w)5%nat.
Proof.
 pose proof(scores d h w)as t0. pose proof(halves d). pose proof(halves h).
 assert(lastPair:forall t,(6<=t)%nat->
   old d h w t<old d h w 2%nat /\ old d h w t<new d h w 5%nat).
 { intros t bound. pose proof(tailScore d h w (t-6)%nat)as e.
   replace (6+(t-6))%nat with t in e by lia.
   assert(rise:rising(extra d h w) /\ fill d h w+sum(extra d h w)=0).
   { destruct(remainder _ _ (member _ _ _ ld lh ok))as[p [q _]];split;assumption. }
   destruct rise as[r eq].
   pose proof(endBest _ (t-6)%nat r).
   pose proof(later (toll d h)(extra d h w)(t-6)%nat).
   unfold within in ok. unfold fill in eq. unfold high in eq,e,t0;lia. }
 assert(common:forall t,t<>2%nat->t<>5%nat->new d h w t=old d h w t).
 { intros t x y. pose proof(exactLog d h w t)as e.
   rewrite(proj2(Nat.eqb_neq _ _)x),(proj2(Nat.eqb_neq _ _)y)in e;lia. }
 unfold within in ok;unfold high in t0.
 split;intros t tne.
 - destruct(Nat.le_gt_cases 6 t)as[hi|lo];[exact(proj1(lastPair t hi))|].
   do 6(destruct t as[|t];[try contradiction;lia|]);lia.
 - destruct(Nat.eq_dec t 2)as[->|early];[lia|]. rewrite(common t early tne).
   destruct(Nat.le_gt_cases 6 t)as[hi|lo];[exact(proj2(lastPair t hi))|].
   do 6(destruct t as[|t];[try contradiction;lia|]);lia.
Qed.

Definition possible d h w:=
 exists (c i j:nat)(f:Feed),apart i j /\ Valid f /\
 Best(net c f)(S i) /\ Best(net c(edit f i j))(S j) /\
 log(net c f)(net c(edit f i j))i j d h /\
 outcome(net c f)(net c(edit f i j))i j=w.

Theorem realize d h w(ld:2<=d)(lh:2<=h)(ok:within d h w):possible d h w.
Proof.
 destruct(winners _ _ _ ld lh ok)as[l r].
 assert(diff:outcome(old d h w)(new d h w)1%nat 4%nat=w).
 { change(new d h w 5%nat-old d h w 2%nat=w).
   pose proof(scores d h w);lia. }
 exists(toll d h),1%nat,4%nat,(start d h w).
 split;[unfold apart;lia|split;[exact(proj1(feasible _ _ _ ld lh ok))|]].
 split;[exact l|split;[exact r|split;[exact(exactLog _ _ _)|exact diff]]].
Qed.
Theorem sharp d h w:possible d h w<->2<=d /\ 2<=h /\ within d h w.
Proof.
 split.
 - intros[c[i[j[f[sep[_[a[b[row <-]]]]]]]]].
   pose proof(fromLog _ _ _ _ _ _ sep a b row)as w.
   destruct(limit _ _ _ _ sep a b)as[lo[hi _]].
   pose proof(row(S i))as x. pose proof(row(S j))as y.
   unfold apart in sep;rewrite Nat.eqb_refl in x.
   rewrite(proj2(Nat.eqb_neq(S j)(S i))ltac:(lia)),Nat.eqb_refl in y.
   unfold dropAt in lo,hi. split;[lia|split;[lia|assumption]].
 - intros[a[b ok]];now apply realize.
Qed.
Theorem three w:possible 4 4 w<->w= -1 \/ w=0 \/ w=1.
Proof.
 rewrite sharp;unfold within. replace(4/2)with 2 by reflexivity;lia.
Qed.
