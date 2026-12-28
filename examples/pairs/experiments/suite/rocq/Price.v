From Stdlib Require Import Arith List Lia Bool.
Require Import FirstOffer Turns Reach Offers Saturation Listener.
Import ListNotations.

Theorem unrestricted n m r (room:2^n<=m):serves n m r.
Proof.
 destruct(proj2(state_law n m)room)as [L [fit ok]].
 exists L. split;[exact fit|]. intros h v _ i hi _.
 exact(ok h v i hi (or_introl eq_refl)).
Qed.

Theorem exactPrice n m r:serves n m r<->price n<=m.
Proof.
 split.
 - intros [L [fit ok]]. exact(lower _ _ _ _ ok fit).
 - unfold price. intro room. destruct(Nat.leb_spec0 n 4).
   + now apply unrestricted.
   + exists(listener n keepAll). split;[now apply fitMachine|].
     apply correctListener. intros _ i j hi hj ne. reflexivity.
Qed.

Lemma reachedPair n x y keep (hx:x<n)(hy:y<n)(ne:x<>y):
 starts(listener n keep)x y=slot n x y.
Proof.
 change(step(listener n keep)(slot n x x)y=slot n x y).
 rewrite(turn _ _ _ hx hx). destruct(Nat.eqb_spec y x);[congruence|reflexivity].
Qed.
Lemma again x y (ne:x<>y):live true[y;y;x]x.
Proof.
 unfold live. cbn [run]. unfold update,init.
 destruct(Nat.eq_dec x y),(Nat.eq_dec x x),(Nat.eq_dec y y),(Nat.eq_dec y x);
  try congruence;vm_compute;lia.
Qed.
Theorem allowedChoices n r keep:correct n r(listener n keep)<->permits n r keep.
Proof.
 split;[|now apply correctListener].
 intros ok active x y hx hy ne. subst r.
 pose proof(TwoTurns.valid_cons _ _ _ hy(TwoTurns.valid_cons _ _ _ hy(head_valid _ _ hx)))as v.
 assert(g:lawful true 2[y;y;x])by(split;[apply pair_safe|apply newest]).
 pose proof(ok _ v g _ hx (again _ _ ne))as ans.
 destruct(keep x y)eqn:h;[reflexivity|].
 assert(go:after(listener n keep)[y;y;x]=slot n y y).
 { change(step(listener n keep)(starts(listener n keep)x y)y=slot n y y).
   now rewrite(reachedPair _ _ _ _ hx hy ne),(turn _ _ _ hx hy),h,andb_false_r. }
 rewrite go,(table _ _ _ hy hy)in ans. cbn [In]in ans. tauto.
Qed.
