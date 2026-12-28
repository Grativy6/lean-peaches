From Stdlib Require Import Arith Lia List Bool.
Require Import FirstOffer Turns Reach Offers Tally Weight Ticket Saturation Listener Price Canonical.
Import ListNotations.

Definition choice L:Policy:=fun x y=>Nat.eqb (mark L(step L(loc L x y)y)x)1.

Definition rules n L (keep:Policy):=
 (forall x,x<n->mark L(start L)x=0 /\ step L(start L)x=loc L x x) /\
 (forall x y z,x<n->y<n->z<n->
   (mark L(loc L x y)z=1<->z=x \/ z=y) /\
   step L(loc L x y)z=(if (z=?y)&&keep x y then loc L x y else loc L y z)).

Definition named n L:=
 full n L /\ (forall x y,x<n->y<n->loc L x y<>start L) /\
 forall x y u v,x<n->y<n->u<n->v<n->loc L x y=loc L u v->x=u /\ y=v.

Lemma initial n r L x (ok:correct n r L)(hx:x<n):mark L(start L)x=0.
Proof.
 pose proof(startView _ _ _ ok x hx)as h. cbn [In]in h.
 pose proof(binary L(start L)x). lia.
Qed.
Theorem naming n r L (ok:correct n r L)(fit:bounded n(1+n*n)L)(big:5<=n):named n L.
Proof.
 split;[exact(complete _ _ _ ok fit big)|]. split.
 - intros i j hi hj e. pose proof(proj2(profile _ _ _ _ _ _ ok hi hj hi)(or_introl eq_refl))as u.
   rewrite e,(initial _ _ _ _ ok hi)in u. discriminate.
 - intros x y u v hx hy hu hv e. exact(uniquePair _ _ _ _ _ _ _ ok fit big hx hy hu hv e).
Qed.
Definition prev x y:=if Nat.eq_dec x y then [y]else[y;x].
Lemma hist L x y:after L(prev x y)=loc L x y.
Proof. unfold prev,loc. destruct(Nat.eq_dec x y);reflexivity. Qed.
Lemma may r x y z:lawful r 2(prev x y) /\ live r(prev x y)z.
Proof.
 unfold prev. destruct(Nat.eq_dec x y)as [->|xy].
 - split;[apply head_safe|]. destruct(Nat.eq_dec z y)as [->|ne];[apply newest|].
   apply allowedNew. cbn;intuition congruence.
 - split;[apply pair_safe|]. destruct(Nat.eq_dec z y)as [->|ne];[apply newest|].
   destruct(Nat.eq_dec z x)as [->|diff];[apply penultimate|].
   apply allowedNew. cbn;intuition congruence.
Qed.

Theorem forcePolicy n r L (ok:correct n r L):permits n r(choice L).
Proof.
 intros -> i j hi hj ne.
 pose proof(TwoTurns.valid_cons _ _ _ hj (TwoTurns.valid_cons _ _ _ hj(head_valid _ _ hi)))as v.
 assert(g:lawful true 2[j;j;i])by(split;[apply pair_safe|apply newest]).
 pose proof(proj2(canTell _ _ _ _ _ ok v g hi (again _ _ ne))ltac:(cbn;auto))as a.
 unfold choice,loc. apply Nat.eqb_eq. destruct(Nat.eq_dec i j);[contradiction|exact a].
Qed.

Theorem forcedStep n r L x y z (ok:correct n r L)(fit:bounded n(1+n*n)L)(big:5<=n)
 (hx:x<n)(hy:y<n)(hz:z<n):
 step L(loc L x y)z=(if (z=?y)&&choice L x y then loc L x y else loc L y z).
Proof.
 pose proof(complete n r L ok fit big)as all.
 assert(v:valid n(prev x y)).
 { unfold prev. destruct(Nat.eq_dec x y);[now apply head_valid|apply TwoTurns.valid_cons;[assumption|now apply head_valid]]. }
 assert(old:hd_error(prev x y)=Some y)by(unfold prev;destruct(Nat.eq_dec x y);reflexivity).
 destruct(may r x y z)as [p g].
 assert(legal:lawful r 2(z::prev x y))by(split;assumption).
 assert(afterEq:after L(z::prev x y)=step L(loc L x y)z)by(cbn [after];now rewrite hist).
 pose proof(TwoTurns.valid_cons _ _ _ hz v)as inside.
 pose proof(fits_after _ _ _ fit _ inside)as bound. rewrite afterEq in bound.
 pose proof(proj2(canTell _ _ _ _ _ ok inside legal hz (newest _ _ _))(or_introl eq_refl))as cur.
 rewrite afterEq in cur.
 pose proof(push _ _ _ _ _ _ ok v p hz g old)as prior. rewrite hist in prior.
 destruct(fourth _ _ _ _ hx hy hz ltac:(lia))as [u [hu [ux [uy uz]]]].
 assert(fresh:~In u(prev x y))by(unfold prev;destruct(Nat.eq_dec x y);cbn;intuition congruence).
 destruct(Nat.eqb_spec z y)as [->|neq].
 - cbn [andb]. unfold choice.
   destruct(Nat.eqb_spec(mark L(step L(loc L x y)y)x)1)as [h|no].
   + destruct(Nat.eq_dec x y)as [->|ne].
     * apply(alone _ _ _ _ _ ok all bound hy cur).
       intros i hi yes. rewrite <-afterEq in yes.
       pose proof(present _ _ _ _ _ ok inside legal hi yes).
       unfold prev in H. destruct(Nat.eq_dec y y);cbn [In]in H;intuition congruence.
     * exact(latestPair _ _ _ _ _ _ _ _ ok all fit bound hx hy ne h cur inside legal afterEq hu ux uy fresh).
   + apply(alone _ _ _ _ _ ok all bound hy cur).
     intros i hi yes. assert(diff:i<>x)by congruence.
     rewrite <-afterEq in yes. pose proof(present _ _ _ _ _ ok inside legal hi yes).
     unfold prev in H. destruct(Nat.eq_dec x y);cbn [In]in H;intuition congruence.
 - exact(latestPair _ _ _ _ _ _ _ _ ok all fit bound hy hz(not_eq_sym neq)prior cur inside legal afterEq hu uy uz fresh).
Qed.

Theorem classify n r L (ok:correct n r L)(fit:bounded n(1+n*n)L)(big:5<=n):
 named n L /\ permits n r(choice L) /\ rules n L(choice L).
Proof.
 split;[exact(naming _ _ _ ok fit big)|]. split;[exact(forcePolicy _ _ _ ok)|]. split.
 - intros i hi. split;[exact(initial _ _ _ _ ok hi)|].
   unfold loc. destruct(Nat.eq_dec i i);[reflexivity|contradiction].
 - intros x y z hx hy hz. split;[exact(profile _ _ _ _ _ _ ok hx hy hz)|].
   exact(forcedStep _ _ _ _ _ _ ok fit big hx hy hz).
Qed.

Theorem visibleChoice n x y keep (hx:x<n)(hy:y<n)(ne:x<>y):
 choice (listener n keep)x y=keep x y.
Proof.
 unfold choice,loc. destruct(Nat.eq_dec x y);[contradiction|].
 rewrite(reachedPair n x y keep hx hy ne),(turn _ _ _ hx hy),Nat.eqb_refl.
 pose proof(table n x y hx hy keep x)as yes.
 pose proof(table n y y hy hy keep x)as no.
 unfold mark. cbn [andb]. destruct(keep x y).
 - destruct(charge(listener n keep)(slot n x y)x);[tauto|reflexivity].
 - destruct(charge(listener n keep)(slot n y y)x);[reflexivity|intuition congruence].
Qed.
