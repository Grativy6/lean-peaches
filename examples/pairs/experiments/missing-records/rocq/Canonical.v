From Stdlib Require Import Arith Lia List Bool.
Require Import FirstOffer Turns Reach Offers Tally Weight Ticket Saturation Price.
Import ListNotations.

Definition loc L x y:=if Nat.eq_dec x y then after L[y]else starts L x y.
Definition full n L:=forall q,q<1+n*n->q=start L \/ exists i j,i<n /\ j<n /\ q=loc L i j.

Theorem complete n r L (ok:correct n r L) (fit:bounded n(1+n*n)L)
 (enough:5<=n):full n L.
Proof.
 pose proof(paidUp n r L (1+n*n)ok (Nat.le_antisymm _ _
    (bound _ _ _ _ ok fit)(arithmetic _ _ _ _ ok fit enough)))as all.
 intros q hq. destruct(Nat.eq_dec q(start L))as [e|no];[now left|right].
 destruct(Ranks.search n(fun i=>exists j,j<n /\ q=loc L i j))as [[i [hi [j [hj e]]]]|none].
 - intro i. apply Ranks.search. intro j. apply Nat.eq_dec.
 - exists i,j. auto.
 - assert(notin:forall i,i<n->forall j,j<n->loc L i j<>q).
   { intros i hi j hj eq. apply none. exists i. split;[assumption|]. exists j. auto. }
   assert(zero:forall i,i<n->forall j,j<n->pay n L q i j=0).
   { intros i hi j hj.
     pose proof(notin i hi j hj)as l. pose proof(notin j hj i hi)as v.
     unfold pay,one. unfold loc in l,v.
     destruct(Nat.eq_dec i j)as [<-|ne].
     - destruct(Nat.eq_dec(after L[i])q);[congruence|reflexivity].
     - destruct(Nat.eq_dec j i);[congruence|].
       pose proof(optimal _ _ _ ok fit enough i hi j hj ne)as diff.
       unfold joined in diff.
       destruct(Nat.eqb_spec(starts L i j)q),(Nat.eqb_spec(starts L j i)q),
        (Nat.eqb_spec(starts L i j)(starts L j i));try congruence;reflexivity. }
   assert(sq:square n(pay n L q)=0).
   { assert(a:forall i,i<n->sum n(pay n L q i)=0).
     { intros i hi. rewrite(Tally.same _ _ _ (zero i hi)),constant. lia. }
     unfold square. rewrite(Tally.same _ _ _ a),constant. lia. }
   specialize(all q hq). unfold load,one in all. destruct(Nat.eq_dec(start L)q);lia.
Qed.

Lemma profile n r L x y i (ok:correct n r L)(hx:x<n)(hy:y<n)(hi:i<n):
 mark L(loc L x y)i=1<->i=x \/ i=y.
Proof.
 unfold loc. destruct(Nat.eq_dec x y)as [<-|e].
 - rewrite(singleView _ _ _ _ ok hx _ hi). cbn [In]. intuition congruence.
 - rewrite(pairView _ _ _ _ _ ok hx hy _ hi). cbn [In]. intuition congruence.
Qed.
Lemma pairFound n r L q x y (ok:correct n r L)(all:full n L)(hq:q<1+n*n)
 (hx:x<n)(hy:y<n)(ne:x<>y)(a:mark L q x=1)(b:mark L q y=1):
 q=loc L x y \/ q=loc L y x.
Proof.
 destruct(all q hq)as [e|[u [v [hu [hv e]]]]];subst q.
 - apply(startView _ _ _ ok x hx)in a;contradiction.
 - rewrite(profile _ _ _ _ _ _ ok hu hv hx)in a.
   rewrite(profile _ _ _ _ _ _ ok hu hv hy)in b. destruct a,b;try congruence;auto.
Qed.
Lemma alone n r L q y (ok:correct n r L)(all:full n L)(hq:q<1+n*n)
 (hy:y<n)(yes:mark L q y=1)
 (only:forall j,j<n->mark L q j=1->j=y):q=loc L y y.
Proof.
 destruct(all q hq)as [e|[u [v [hu [hv e]]]]];subst q.
 - apply(startView _ _ _ ok y hy)in yes;contradiction.
 - pose proof(only u hu(proj2(profile _ _ _ _ _ _ ok hu hv hu)(or_introl eq_refl)))as a.
   pose proof(only v hv(proj2(profile _ _ _ _ _ _ ok hu hv hv)(or_intror eq_refl)))as b.
   now rewrite a,b.
Qed.
Theorem uniquePair n r L x y u v (ok:correct n r L)(fit:bounded n(1+n*n)L)(enough:5<=n)
 (hx:x<n)(hy:y<n)(hu:u<n)(hv:v<n)
 (same:loc L x y=loc L u v):x=u /\ y=v.
Proof.
 assert(e:forall i,i<n->(i=x \/ i=y <-> i=u \/ i=v)).
 { intros i hi. rewrite <-(profile _ _ _ _ _ _ ok hx hy hi),same,(profile _ _ _ _ _ _ ok hu hv hi).
   reflexivity. }
 pose proof(proj1(e _ hx)(or_introl eq_refl)) as h.
 pose proof(proj1(e _ hy)(or_intror eq_refl)) as j.
 pose proof(proj2(e _ hu)(or_introl eq_refl)) as k.
 pose proof(proj2(e _ hv)(or_intror eq_refl)) as l.
 assert(no:x<>y->loc L x y<>loc L y x).
 { intro ne. unfold loc. destruct(Nat.eq_dec x y),(Nat.eq_dec y x);try congruence.
   exact(optimal _ _ _ ok fit enough x hx y hy ne). }
 destruct(Nat.eq_dec x y)as [eq|ne].
 - split;destruct k,l;congruence.
 - specialize(no ne). split;destruct h,j;congruence.
Qed.
Lemma fourth n x y z (hx:x<n)(hy:y<n)(hz:z<n)(enough:4<=n):
 exists u,u<n /\ u<>x /\ u<>y /\ u<>z.
Proof.
 destruct(Ranks.search n (fun u=>u<>x /\ u<>y /\ u<>z))as [yes|no].
 - intro u. destruct(Nat.eq_dec u x),(Nat.eq_dec u y),(Nat.eq_dec u z);intuition.
 - assumption.
 - assert(each:forall u,u<n->1<=one x u+one y u+one z u).
   { intros u hu. assert(e:u=x \/ u=y \/ u=z).
     { destruct(Nat.eq_dec u x),(Nat.eq_dec u y),(Nat.eq_dec u z);try solve[auto].
       exfalso. apply no. exists u. auto. }
     unfold one. destruct(Nat.eq_dec x u),(Nat.eq_dec y u),(Nat.eq_dec z u);lia. }
   pose proof(mono _ _ _ each). rewrite constant,!add,(unit _ _ hx),(unit _ _ hy),(unit _ _ hz)in H. lia.
Qed.
Theorem latestPair n r L q x y t u (ok:correct n r L)(all:full n L)(fit:bounded n(1+n*n)L)
 (hq:q<1+n*n)(hx:x<n)(hy:y<n)(ne:x<>y)
 (a:mark L q x=1)(b:mark L q y=1)
 (v:valid n(y::t))(good:lawful r 2(y::t))
 (eq:after L(y::t)=q)(hu:u<n)(ux:u<>x)(uy:u<>y)(fresh:~In u t):
 q=loc L x y.
Proof.
 destruct(pairFound _ _ _ _ _ _ ok all hq hx hy ne a b)as [done|wrong];[assumption|].
 assert(rev:after L[x;y]=q).
 { rewrite wrong. unfold loc. destruct(Nat.eq_dec y x);[congruence|reflexivity]. }
 pose proof(TwoTurns.valid_cons _ _ _ hu v)as va.
 assert(go:live r(y::t)u)by(apply allowedNew;cbn;intuition congruence).
 pose proof(push _ _ _ _ _ _ ok v good hu go (eq_refl:hd_error(y::t)=Some y))as old.
 pose proof(push _ _ _ _ _ _ ok(TwoTurns.valid_cons _ _ _ hx(head_valid _ _ hy))
    (pair_safe r y x)hu ltac:(apply allowedNew;cbn;intuition congruence)
    (eq_refl:hd_error[x;y]=Some x))as other.
 pose proof(proj2(canTell _ _ _ _ _ ok va(conj good go)hu(newest _ _ _))(or_introl eq_refl))as cur.
 rewrite eq in old. rewrite rev in other. change(mark L(step L(after L(y::t))u)u=1)in cur. rewrite eq in cur.
 destruct(pairFound _ _ _ _ _ _ ok all (proj2 fit _ _ hq hu) hx hy ne other old)as [p|p].
 - rewrite p,(profile _ _ _ _ _ _ ok hx hy hu)in cur. intuition.
 - rewrite p,(profile _ _ _ _ _ _ ok hy hx hu)in cur. intuition.
Qed.
