From Stdlib Require Import Arith Bool Lia.
Require Import StrictOrder RankBand FixedLinks.
Record Clock (n:nat):={
 times:nat->nat;
 timeOrder:forall i j,i<=j->j<n->times i<=times j
}.
Arguments times {n} _ _.
Arguments timeOrder {n} _ _ _ _ _.

Lemma count g m t:below m g t<=m.
Proof.
 unfold below,bit;induction m as[|m ih];[reflexivity|].
 cbn[total];destruct(g m<?t);lia.
Qed.
Lemma more g m t k(le:t<=k):below m g t<=below m g k.
Proof.
 unfold below,bit;induction m as[|m ih];[reflexivity|].
 cbn[total];destruct(Nat.ltb_spec(g m)t),(Nat.ltb_spec(g m)k);lia.
Qed.

Theorem early n(e:Clock n)j(lt:j<n)t:j<below n(times e)t<->times e j<t.
Proof.
 assert(all:forall m,m<=j->times e j<t->below m(times e)t=m).
 { intro m;induction m as[|m ih];[reflexivity|]. intros le yes.
   assert(p:times e m<t)by(pose proof(timeOrder e m j ltac:(lia)lt);lia).
   change(below m(times e)t+bit(times e m<?t)=S m).
   rewrite ih by lia. unfold bit;rewrite(proj2(Nat.ltb_lt _ _)p);lia. }
 assert(aux:forall m,m<=n->j<m->(j<below m(times e)t<->times e j<t)).
 { intro m;induction m as[|m ih];intros l h;[lia|].
   change(j<below m(times e)t+bit(times e m<?t)<->times e j<t).
   destruct(Nat.eq_dec j m)as[equal|ne].
   - subst m. pose proof(count(times e)j t). unfold bit.
     destruct(Nat.ltb_spec(times e j)t)as[yes|no];[rewrite all by lia;lia|lia].
   - pose proof(timeOrder e j m ltac:(lia)l).
     specialize(ih ltac:(lia)ltac:(lia)). unfold bit.
     destruct(Nat.ltb_spec(times e m)t);lia. }
 apply aux;lia.
Qed.

Definition endpoint {n}(p e:Clock n)(d:nat):Order n.
Proof.
 refine({|rank:=fun i=>below n(times e)(times p i+d)|}).
 - intros;apply count.
 - intros i j l h;apply more;pose proof(timeOrder p _ _ l h);lia.
Defined.
Lemma aligned n(p e:Clock n):before(endpoint p e 0)(endpoint p e 1).
Proof. intros i _;cbn[endpoint rank];apply more;lia. Qed.

Definition refines {n}(p e:Clock n)(r:Order n):=
 forall i j,i<n->j<n->
 (times e j<times p i->j<rank r i) /\ (times p i<times e j->rank r i<=j).

Theorem bridge n(p e:Clock n)(r:Order n):
 refines p e r<->inside(endpoint p e 0)(endpoint p e 1)r.
Proof.
 split.
 - intro ok;split;intros i hi;cbn[endpoint rank].
   + destruct(Nat.lt_ge_cases(rank r i)n)as[yes|no].
     * pose proof(early _ e _ yes(times p i+0)). specialize(ok i _ hi yes);lia.
     * pose proof(count(times e)n(times p i+0));lia.
   + destruct(Nat.lt_ge_cases(below n(times e)(times p i+1))n)as[yes|no].
     * pose proof(early _ e _ yes(times p i+1)). specialize(ok i _ hi yes);lia.
     * pose proof(bound r _ hi);lia.
 - intros[l u] i j hi hj. specialize(l i hi);specialize(u i hi);cbn[endpoint rank]in l,u.
   pose proof(early _ e _ hj(times p i+0)).
   pose proof(early _ e _ hj(times p i+1));lia.
Qed.
Definition attainable {n}(p e:Clock n)k:=exists r,refines p e r /\ Possible r k.
Theorem clockRange n(p e:Clock n)k:
 attainable p e k <-> band(endpoint p e 0)(endpoint p e 1)k.
Proof.
 rewrite <-(criterion _ _ _ (aligned _ p e)k).
 split;intros[r[h ok]];exists r;split;try assumption;
 [apply(proj1(bridge _ _ _ _)h)|apply(proj2(bridge _ _ _ _)h)].
Qed.

Definition ties {n}(p e:Clock n)f:=
 total n(fun i=>bit(times p i=?times e(f i))).
Theorem onClock n(p e:Clock n)i j(li:i<n)(lj:j<n):
 (rank(endpoint p e 0)i<=j /\ j<rank(endpoint p e 1)i)<->times p i=times e j.
Proof.
 pose proof(early _ e j lj(times p i+0)). pose proof(early _ e j lj(times p i+1)).
 cbn[endpoint rank];lia.
Qed.

Theorem difference n(p e:Clock n)f(ok:Matching n f):
 score(endpoint p e 0)f=score(endpoint p e 1)f+ties p e f.
Proof.
 rewrite(fullChange _ _ _ (aligned _ p e)f).
 assert(aux:forall m,m<=n->total m(change(endpoint p e 0)(endpoint p e 1)f)=
       total m(fun i=>bit(times p i=?times e(f i)))).
 { intro m;induction m as[|i ih];[reflexivity|]. intro cap.
   cbn[total];rewrite ih by lia;f_equal.
   pose proof(onClock _ p e i(f i)cap(proj1 ok i cap))as test.
   unfold change;f_equal. apply Bool.eq_true_iff_eq.
   rewrite andb_true_iff,Nat.leb_le,Nat.ltb_lt,Nat.eqb_eq;exact test. }
 rewrite aux by lia;reflexivity.
Qed.

Definition clear {n}(p e:Clock n):=forall i j,i<n->j<n->times p i<>times e j.
Theorem exactly n(p e:Clock n):
 stable(endpoint p e 0)(endpoint p e 1)<->clear p e.
Proof.
 rewrite (rigid _ _ _ (aligned _ p e));split.
 - intros all i j hi hj eq. apply(onClock _ _ _ _ _ hi hj)in eq;specialize(all i hi);lia.
 - intros no i hi. pose proof(aligned _ p e i hi)as le.
   destruct(Nat.eq_dec(rank(endpoint p e 0)i)(rank(endpoint p e 1)i));[assumption|].
   assert(lt:rank(endpoint p e 0)i<n)by(pose proof(bound(endpoint p e 1)i hi);lia).
   exfalso;apply(no i _ hi lt);apply(onClock _ _ _ _ _ hi lt);lia.
Qed.
