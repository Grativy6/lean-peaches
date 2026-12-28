From Stdlib Require Import Arith Lia List Bool.
Require Import FirstOffer Offers Tally Weight.
Import ListNotations.

Definition ticket L x y q z:=
 if (z=?x)||(z=?y) then 0 else one (step L(starts L x y)z)q.

Lemma thirdUnique n r L x y z v (ok:correct n r L)(hx:x<n)(hy:y<n)
 (mer:joined L x y)(hz:z<n)(zx:z<>x)(zy:z<>y)
 (hv:v<n)(vx:v<>x)(vy:v<>y)(e:step L(starts L x y)z=step L(starts L x y)v):z=v.
Proof.
 pose proof(triple _ _ _ _ _ _ ok hx hy hz zx zy mer) as t.
 rewrite e in t.
 pose proof(proj2(t z hz)(or_introl eq_refl))as hit.
 pose proof(proj1(triple _ _ _ _ _ _ ok hx hy hv vx vy mer z hz) hit).
 cbn [In]in H. intuition congruence.
Qed.

Theorem payouts n r L x y (ok:correct n r L) (hx:x<n)(hy:y<n)(ne:x<>y)
 (mer:joined L x y) q:
 pay n L q x y=3*one(starts L x y)q+sum n(ticket L x y q).
Proof.
 pose proof(proj1(twoView _ _ _ _ _ (pairView _ _ _ _ _ ok hx hy)hx hy ne))as pairCost.
 destruct(visit n L q x y)eqn:hit.
 - destruct(proj1(see _ _ _ _ _)hit)as [z [hz [zx [zy atQ]]]].
   pose proof(proj1(threeView _ _ _ _ _ _
     (triple _ _ _ _ _ _ ok hx hy hz zx zy mer)hx hy hz ne zx zy)) as p.
   rewrite atQ in p. assert(diff:starts L x y<>q)by congruence.
   assert(single:forall v,v<n->ticket L x y q v=one z v).
   { intros v hv. unfold ticket,one.
     destruct(Nat.eqb_spec v x), (Nat.eqb_spec v y);cbn [orb];
       destruct(Nat.eq_dec z v);try congruence.
     all:destruct(Nat.eq_dec (step L(starts L x y)v)q);try congruence.
     exfalso. assert(z=v)by(apply(thirdUnique n r L x y z v ok);try congruence;assumption).
     contradiction. }
   rewrite(Tally.same _ _ _ single),(unit _ _ hz).
   unfold joined in mer. unfold pay,one. rewrite hit.
   rewrite <-mer. destruct(Nat.eq_dec x y),(Nat.eq_dec (starts L x y)q),
     (Nat.eqb_spec (starts L x y)q),(Nat.eqb_spec(starts L x y)(starts L x y));
       try congruence;reflexivity.
 - assert(silent:forall v,v<n->ticket L x y q v=0).
   { intros v hv. unfold ticket,one.
     destruct(Nat.eqb_spec v x),(Nat.eqb_spec v y);cbn [orb];try reflexivity.
     destruct(Nat.eq_dec (step L(starts L x y)v)q);[|reflexivity].
     assert(z:visit n L q x y=true)by(apply see;exists v;auto). congruence. }
   rewrite(Tally.same _ _ _ silent),constant.
   unfold joined in mer. unfold pay,one. rewrite hit,<-mer.
   destruct(Nat.eq_dec x y),(Nat.eq_dec (starts L x y)q),(Nat.eqb_spec (starts L x y)q);
    try congruence;rewrite ?andb_false_r;reflexivity.
Qed.
Lemma pairFit n m L x y (fit:bounded n m L)(hx:x<n)(hy:y<n):starts L x y<m.
Proof. exact(fits_after _ _ _ fit _ (TwoTurns.valid_cons _ _ _ hy (head_valid _ _ hx))). Qed.

Theorem totalPair n m r L x y (ok:correct n r L)(fit:bounded n m L)(hx:x<n)(hy:y<n):
 sum m (fun q=>pay n L q x y)=
 if Nat.eq_dec x y then 6 else if Nat.eq_dec (starts L x y)(starts L y x)then n+1 else 6.
Proof.
 destruct(Nat.eq_dec x y)as [<-|ne].
 - assert(e:forall q,q<m->pay n L q x x=6*one(after L[x])q)
    by(intros;unfold pay;destruct(Nat.eq_dec x x);congruence).
   rewrite(Tally.same _ _ _ e),mul,(unit _ _ (fits_after _ _ _ fit _ (head_valid _ _ hx))).
   reflexivity.
 - pose proof(pairFit _ _ _ _ _ fit hx hy)as l. pose proof(pairFit _ _ _ _ _ fit hy hx)as right.
   destruct(Nat.eq_dec(starts L x y)(starts L y x))as [mer|apart].
   + assert(eqs:forall q,q<m->pay n L q x y=3*one(starts L x y)q+sum n(ticket L x y q))
       by(intros;apply(payouts _ _ _ _ _ ok);assumption).
     rewrite(Tally.same _ _ _ eqs),add,mul,(unit _ _ l),commute.
     assert(targets:forall z,z<n->sum m(fun q=>ticket L x y q z)+(one x z+one y z)=1).
     { intros z hz. pose proof(proj2 fit _ _ l hz)as bound.
       unfold ticket. destruct(Nat.eqb_spec z x),(Nat.eqb_spec z y);cbn [orb];
         try rewrite constant;try (rewrite (Tally.same m (fun q=>one (step L(starts L x y)z) q) (one (step L(starts L x y)z)) ltac:(intros;reflexivity)),(unit _ _ bound));unfold one;
         destruct(Nat.eq_dec x z),(Nat.eq_dec y z);try congruence;lia. }
     pose proof(Tally.same _ _ _ targets)as count.
     rewrite !add,(unit _ _ hx),(unit _ _ hy),constant in count. lia.
   + assert(eqs:forall q,q<m->pay n L q x y=3*one(starts L x y)q+3*one(starts L y x)q).
     { intros q _. unfold pay,one. destruct(Nat.eq_dec x y);[contradiction|].
       destruct(Nat.eq_dec (starts L x y)q),(Nat.eq_dec (starts L y x)q),
        (Nat.eqb_spec (starts L x y)q),(Nat.eqb_spec (starts L y x)q),
        (Nat.eqb_spec (starts L x y)(starts L y x));try congruence;reflexivity. }
     now rewrite(Tally.same _ _ _ eqs),add,!mul,(unit _ _ l),(unit _ _ right).
Qed.

Theorem bill n m r L (ok:correct n r L)(fit:bounded n m L) k
 (due:forall i,i<n->forall j,j<n->i<>j->joined L i j->k<=n+1)
 (small:k<=6):
 6+6*n+k*(n*(n-1))<=sum m(load n L).
Proof.
 assert(fee:forall i,i<n->forall j,j<n->
   (if Nat.eq_dec i j then 6 else k)<=sum m(fun q=>pay n L q i j)).
 { intros i hi j hj. rewrite(totalPair _ _ _ _ _ _ ok fit hi hj).
   destruct(Nat.eq_dec i j);[lia|].
   destruct(Nat.eq_dec (starts L i j)(starts L j i));[apply(due i hi j hj);assumption|lia]. }
 pose proof(sMono _ _ _ fee)as all. rewrite offCost in all.
 unfold load. rewrite add,mul,(unit _ _ (proj1 fit)),transfer. lia.
Qed.
