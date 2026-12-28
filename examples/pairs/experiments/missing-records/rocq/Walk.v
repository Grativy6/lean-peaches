From Stdlib Require Import Arith Lia Bool List.
Require Import FirstOffer Turns Ranks Reach Offers Pulse Openings Quota.
Import ListNotations.

Definition Path:=nat->nat.
Definition simple n m (f:Path):=
 (forall i,i<=m->f i<n) /\ forall i j,i<j->j<=m->f i<>f j.
Fixpoint braid (f:Path) j m:list nat:=match m with
 | 0=>[]
 | S k=>f (j+1)::f(j+1)::f j::f j::f(j+1)::braid f (j+1) k end.
Definition walk m (f:Path):Episode:=(f 0,braid f 0 m).

Lemma twiceLive x y t:live true(x::x::y::t)y.
Proof.
 assert(top:run true 2(x::y::t)x=2)by(cbn [run];unfold Turns.update;destruct(Nat.eq_dec x x);congruence).
 exact(stays 2 (run true 2(x::y::t)) x y ltac:(lia)ltac:(lia)ltac:(lia)(penultimate _ _ _ _)).
Qed.
Lemma five n x y h l (hx:x<n)(hy:y<n)(fresh:~In x(y::h))
 (tail:continues n(x::y::y::x::x::y::h)l):
 continues n(y::h)(x::x::y::y::x::l).
Proof.
 cbn [continues]. repeat split;try assumption;try apply newest;try apply twiceLive.
 now apply allowedNew.
Qed.
Lemma safeWalk n f count j (simplePath:simple n(j+count)f) t
 (free:forall i,j<i->i<=j+count->~In(f i)t):
 continues n (f j::t) (braid f j count).
Proof.
 revert j simplePath t free. induction count as [|m ih];intros j simplePath t free;[exact I|].
 pose proof(proj1 simplePath j ltac:(lia))as hy.
 pose proof(proj1 simplePath (j+1)ltac:(lia))as hx.
 pose proof(proj2 simplePath j(j+1)ltac:(lia)ltac:(lia))as ne.
 pose proof(free (j+1)ltac:(lia)ltac:(lia))as notSeen.
 cbn [braid]. apply five;try assumption;[cbn [In];intuition congruence|].
 apply ih;[replace (j+1+m)with (j+S m)by lia;exact simplePath|].
 intros i lo hi. specialize(free i ltac:(lia)ltac:(lia)).
 pose proof(proj2 simplePath j i ltac:(lia)ltac:(lia)).
 pose proof(proj2 simplePath (j+1) i lo ltac:(lia)).
 cbn [In]. intuition congruence.
Qed.
Theorem legalWalk n m f (ok:simple n m f):legal n(walk m f).
Proof.
 split;[apply(proj1 ok);lia|].
 exact(safeWalk n f m 0 ok []ltac:(intros;cbn;tauto)).
Qed.
Lemma sizeBraid f j m:length(braid f j m)=5*m.
Proof.
 revert j. induction m as [|m ih];intro j;[reflexivity|].
 cbn [braid length]. rewrite ih. lia.
Qed.
Theorem sizeWalk m f:size(walk m f)=5*m+1.
Proof. unfold size,walk. cbn [snd]. now rewrite sizeBraid. Qed.
Lemma probePair x y z (ne:y<>z) l:
 taps x y false(z::z::y::y::z::l)=(y,z)::(z,y)::taps y z false l.
Proof.
 cbn [taps]. rewrite !Nat.eqb_refl,!andb_false_r.
 destruct(Nat.eqb_spec z y),(Nat.eqb_spec y z);try congruence;reflexivity.
Qed.
Definition seen x y (es:list Edge):=In(x,y)es /\ In(y,x)es.
Theorem atBraid n f c k start x (ok:simple n(start+c)f)
 (lo:start<=k)(hi:k<start+c):
 seen (f k)(f(k+1))(taps x(f start)false(braid f start c)).
Proof.
 revert start x ok lo hi. induction c as [|c ih];intros start x ok lo hi;[lia|].
 cbn [braid]. rewrite probePair by(apply(proj2 ok);lia).
 destruct(Nat.eq_dec start k)as [->|ne].
 - unfold seen. cbn [In];auto.
 - specialize(ih(start+1)(f start)ltac:(replace(start+1+c)with(start+S c)by lia;assumption)
     ltac:(lia)ltac:(lia)). unfold seen in *. cbn [In];tauto.
Qed.
Theorem edgeOf n m f j (ok:simple n m f)(low:j<m):
 seen (f j)(f(j+1))(tested(walk m f)).
Proof. exact(atBraid n f m j 0 (f 0)ok ltac:(lia) low). Qed.
Theorem liftEdge x y s S (mem:In s S)(entry:seen x y(tested s)):
 seen x y(allTests S).
Proof. split;apply in_flat_map;exists s;destruct entry;auto. Qed.
Theorem flip x y es (h:seen x y es):seen y x es.
Proof. unfold seen in *. tauto. Qed.
Theorem times k F m:
 total(map(fun i=>walk m(F i))(seq 0 k))=k*(5*m+1).
Proof.
 assert(every:forall l:list nat,total(map(fun i=>walk m(F i))l)=length l*(5*m+1)).
 { induction l as [|i t ih];[reflexivity|].
   cbn [map total length]. rewrite sizeWalk,ih. lia. }
 rewrite every,length_seq. reflexivity.
Qed.
