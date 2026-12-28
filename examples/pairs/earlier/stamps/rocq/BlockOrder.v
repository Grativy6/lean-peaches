From Stdlib Require Import Arith Lia List Bool.
Require Import StrictOrder RankBand FixedLinks ClockOrder.
Definition Choice:=nat->bool.
Definition leftR {n}(p e:Clock n):=rank(endpoint p e 0).
Definition rightR {n}(p e:Clock n):=rank(endpoint p e 1).
Definition groupRank {n}(p e:Clock n)(choice:Choice)i:=
 if choice(times p i)then leftR p e i else rightR p e i.

Lemma bounds n(p e:Clock n)(choice:Choice)i(hi:i<n):
 leftR p e i<=groupRank p e choice i /\ groupRank p e choice i<=rightR p e i.
Proof.
 assert(h:leftR p e i<=rightR p e i)by exact(aligned _ p e i hi).
 unfold groupRank;destruct(choice(times p i));lia.
Qed.
Lemma groupSorted n(p e:Clock n)(choice:Choice)i j(le:i<=j)(hi:j<n):
 groupRank p e choice i<=groupRank p e choice j.
Proof.
 pose proof(timeOrder p _ _ le hi)as h.
 destruct(Nat.eq_dec(times p i)(times p j))as[eq|ne].
 - unfold groupRank,leftR,rightR;cbn[endpoint rank];rewrite eq;lia.
 - assert(sep:rightR p e i<=leftR p e j).
   { unfold rightR,leftR;cbn[endpoint rank];apply more;lia. }
   pose proof(bounds _ p e choice i ltac:(lia)).
   pose proof(bounds _ p e choice j hi);lia.
Qed.
Definition grouped {n}(p e:Clock n)(choice:Choice):Order n.
Proof.
 refine({|rank:=groupRank p e choice|}).
 - intros i hi;exact(Nat.le_trans _ _ _(proj2(bounds _ p e choice i hi))(bound(endpoint p e 1)_ hi)).
 - intros;now apply groupSorted.
Defined.

Definition atomic {n}(p e:Clock n)k:=exists choice,Possible(grouped p e choice)k.
Definition missing {n}(p e:Clock n)k:=attainable p e k /\ ~atomic p e k.
Definition conflict {n}(p e:Clock n)k:=exists i j,
 i<n /\ j<n /\ times p i=times p j /\ n+i<rightR p e i+k /\ leftR p e j+k<=j.
Definition large {n}(p e:Clock n):=exists i j,
 i<n /\ j<n /\ times p i=times p j /\ n+i+leftR p e j<rightR p e i+j.

Theorem permits n(p e:Clock n)k(h:atomic p e k):attainable p e k.
Proof.
 destruct h as[c yes]. exists(grouped p e c). split;[|exact yes].
 apply bridge;split;intros i hi;[exact(proj1(bounds _ p e c i hi))|exact(proj2(bounds _ p e c i hi))].
Qed.
Theorem gap n(p e:Clock n)k(h:conflict p e k):missing p e k.
Proof.
 destruct h as[i[j[li[lj[same[high low]]]]]].
 split.
 - apply clockRange. assert(lim:rightR p e i<=n)by exact(bound (endpoint p e 1) i li).
   split;[lia|]. intros z lz;split.
   + change(z+1<=rightR p e z+k). destruct(Nat.lt_ge_cases z i)as[l|l];[lia|].
     assert(rightR p e i<=rightR p e z)by exact(sorted (endpoint p e 1) i z l lz);lia.
   + change(leftR p e z+k<=n+z). destruct(Nat.le_gt_cases z j)as[l|l].
     * assert(leftR p e z<=leftR p e j)by exact(sorted (endpoint p e 0) z j l lj);lia.
     * assert(leftR p e z<=n)by exact(bound (endpoint p e 0) z lz);lia.
 - intros[choice yes]. apply possible_iff,pointwise in yes as[_ all].
   assert(left:j+1<=groupRank p e choice j+k)by exact(proj1(all _ lj)).
   assert(right:groupRank p e choice i+k<=n+i)by exact(proj2(all _ li)).
   unfold groupRank in left,right;rewrite same in right.
   destruct(choice(times p j));lia.
Qed.

Definition needs {n}(p e:Clock n)k u:=
 exists i,i<n /\ times p i=u /\ n+i<rightR p e i+k.
Definition choose {n}(p e:Clock n)k:Choice:=fun u=>
 existsb(fun i=>(times p i=?u)&&(n+i<?rightR p e i+k))(seq 0 n).
Theorem choiceSpec n(p e:Clock n)k u:choose p e k u=true<->needs p e k u.
Proof.
 unfold choose,needs. rewrite existsb_exists.
 split;intros[i h];exists i;[rewrite in_seq,andb_true_iff,Nat.eqb_eq,Nat.ltb_lt in h|
 rewrite in_seq,andb_true_iff,Nat.eqb_eq,Nat.ltb_lt];lia.
Qed.
Theorem noGap n(p e:Clock n)k(fits:attainable p e k)(safe:~conflict p e k):
 Possible(grouped p e(choose p e k))k.
Proof.
 apply clockRange in fits as[cap valid]. apply possible_iff,pointwise.
 split;[assumption|]. intros j lj.
 assert(bandAt:j+1<=rightR p e j+k /\ leftR p e j+k<=n+j)by exact(valid j lj).
 change (j+1<=groupRank p e(choose p e k)j+k /\ groupRank p e(choose p e k)j+k<=n+j).
 unfold groupRank. destruct(choose p e k(times p j))eqn:yes.
 - apply choiceSpec in yes as[i[li[eq hi]]]. split;[|lia].
   destruct(Nat.le_gt_cases(leftR p e j+k)j)as[l|l];[|lia].
   exfalso;apply safe;exists i,j;auto.
 - split;[lia|].
   destruct(Nat.le_gt_cases(rightR p e j+k)(n+j))as[l|l];[lia|].
   assert(bad:choose p e k(times p j)=true).
   { apply choiceSpec;exists j;auto. } congruence.
Qed.
Lemma decideConflict n(p e:Clock n)k:conflict p e k \/ ~conflict p e k.
Proof.
 set(z:=fun j=>choose p e k(times p j)&&(leftR p e j+k<=?j)).
 assert(eq:existsb z(seq 0 n)=true<->conflict p e k).
 { rewrite existsb_exists;unfold z,conflict. split.
   - intros[j[g h]]. apply in_seq in g. apply andb_true_iff in h as[q l].
     apply choiceSpec in q as[i[a[b c]]]. apply Nat.leb_le in l.
     exists i,j;repeat split;auto;lia.
   - intros[i[j[a[b[c[d f]]]]]]. exists j;split;[apply in_seq;lia|].
     apply andb_true_iff;split;[apply choiceSpec;exists i;auto|now apply Nat.leb_le]. }
 destruct(existsb z(seq 0 n));[left;apply eq;reflexivity|right;intro h;apply eq in h;discriminate].
Qed.
Theorem lost n(p e:Clock n)k:missing p e k<->conflict p e k.
Proof.
 split;[|apply gap]. intros[ok none];destruct(decideConflict _ p e k)as[h|no];[assumption|].
 exfalso;apply none;exists(choose p e k);now apply noGap.
Qed.
Theorem size n(p e:Clock n):(exists k,missing p e k)<->large p e.
Proof.
 split.
 - intros[k h]. apply lost in h as[i[j[l[r[s[u v]]]]]].
   exists i,j;repeat split;auto;lia.
 - intros[i[j[l[r[s h]]]]].
   assert(rightR p e i<=n)by exact(bound (endpoint p e 1) i l).
   exists(j-leftR p e j);apply gap;exists i,j;repeat split;auto;lia.
Qed.
