From Stdlib Require Import Arith Bool List Lia.
Require DeskRoutes.
Require Import Play Sections Arrows Sheet Bounds Between.
Import ListNotations.

Definition consistent r:=exists w,fits r w.
Definition fixedEnd n r:=consistent r /\ forall v w,fits r v->fits r w->
 DeskRoutes.track v n=DeskRoutes.track w n.
Definition mixedEnd n r:=exists v w,fits r v /\ fits r w /\ DeskRoutes.track v n<>DeskRoutes.track w n.
Definition oneLine n r:=consistent r /\ forall v w,fits r v->fits r w->forall i,i<n->v i=w i.
Definition sameCuts n a b:=forall i,i<=n->before a i=before b i.
Definition permits n r:=consistent r /\ forall w,fits r w->
 DeskRoutes.clean DeskRoutes.Port(DeskRoutes.add DeskRoutes.Port (DeskRoutes.rail n w)(DeskRoutes.top n)DeskRoutes.entry).
Definition blocked n r:=consistent r /\ forall w,fits r w->DeskRoutes.ReturnRail n w.

Lemma sameEnd n v w(h:before v n=before w n):DeskRoutes.track v n=DeskRoutes.track w n.
Proof.
 assert(eq:num(DeskRoutes.track v n)=num(DeskRoutes.track w n))by(now rewrite <- !parity,h).
 destruct(DeskRoutes.track v n),(DeskRoutes.track w n);cbn [num]in eq;congruence.
Qed.
Lemma adjacent n v w(d:before v n+1=before w n):DeskRoutes.track v n<>DeskRoutes.track w n.
Proof.
 intro h. pose proof(parity v n)as one. pose proof(parity w n)as t.
 rewrite h in one. pose proof(two(before v n)). pose proof(two(before w n)). lia.
Qed.

Theorem mixed n r a b(ok:located n r)(ticket:capTicket n r a b):
 mixedEnd n r <->before a n<before b n.
Proof.
 split.
 - intros[v [w [x [y ne]]]].
   pose proof(proj1(finalRange _ _ _ _ ok ticket _)(ex_intro _ v(conj x eq_refl)))as l.
   pose proof(proj1(finalRange _ _ _ _ ok ticket _)(ex_intro _ w(conj y eq_refl)))as u.
   assert(before v n<>before w n)by(intro p;apply ne;apply sameEnd;assumption). lia.
 - intro lo. destruct(proj2(finalRange _ _ _ _ ok ticket(before a n+1))ltac:(lia))as[u [h p]].
   exists a,u. split;[exact(proj1 ticket)|]. split;[assumption|apply adjacent;lia].
Qed.
Theorem fixed n r a b(ok:located n r)(ticket:capTicket n r a b):
 fixedEnd n r <->before a n=before b n.
Proof.
 split.
 - intros[_ always].
   pose proof(proj1(finalRange _ _ _ _ ok ticket _)(ex_intro _ a(conj(proj1 ticket)eq_refl))).
   destruct(Nat.lt_ge_cases(before a n)(before b n))as[gap|le];[|lia].
   apply(mixed _ _ _ _ ok ticket)in gap as[v [w [x [y ne]]]].
   exfalso. now apply ne,always.
 - intro eq. split;[exists a;exact(proj1 ticket)|]. intros v w x y.
   pose proof(proj1(finalRange _ _ _ _ ok ticket _)(ex_intro _ v(conj x eq_refl))).
   pose proof(proj1(finalRange _ _ _ _ ok ticket _)(ex_intro _ w(conj y eq_refl))).
   apply sameEnd;lia.
Qed.
Lemma sameSwitches n a b:sameCuts n a b<->forall i,i<n->a i=b i.
Proof.
 split.
 - intros h i hi. pose proof(h i ltac:(lia))as x. specialize(h(S i)hi).
   cbn [before]in h. unfold num in h. destruct(a i),(b i);try reflexivity;lia.
 - intros h i hi. induction i as[|i ih];[reflexivity|]. cbn [before].
   rewrite ih by lia. now rewrite(h i hi).
Qed.
Theorem unique n r a b(ok:located n r)(proof:certificate n r a b):oneLine n r<->sameCuts n a b.
Proof.
 split.
 - intros[_ h]. apply sameSwitches. exact(h _ _ (proj1(proj1 proof))(proj1(proj2 proof))).
 - intro eq. split;[exists a;exact(proj1(proj1 proof))|].
   intros v w x y. apply sameSwitches. intros i hi.
   pose proof(pinned _ _ _ _ _ _ ok proof x hi). pose proof(pinned _ _ _ _ _ _ ok proof y hi).
   specialize(eq i hi). lia.
Qed.

Theorem oldQuestion n r a b(ok:located n r)(ticket:capTicket n r a b):
 (permits n r<->before a n=before b n /\ DeskRoutes.track a n=true) /\
 (blocked n r<->before a n=before b n /\ DeskRoutes.track a n=false).
Proof.
 assert(live:consistent r)by(exists a;exact(proj1 ticket)).
 assert(one:forall bit,(forall w,fits r w->DeskRoutes.track w n=bit)<->
     before a n=before b n /\ DeskRoutes.track a n=bit).
 { intro bit. split.
   - intro h. split;[|exact(h _ (proj1 ticket))].
     apply(fixed _ _ _ _ ok ticket). split;[assumption|intros v w x y;now rewrite(h _ x),(h _ y)].
   - intros[eq hit]w h. rewrite <-(proj2(proj2(fixed _ _ _ _ ok ticket)eq)_ _(proj1 ticket)h);exact hit. }
 split;split.
 - intros[_ yes]. apply one. intros w h. apply inserted;apply yes;assumption.
 - intro h. split;[exact live|]. intros w hw. apply inserted. exact(proj2(one true)h w hw).
 - intros[_ no]. apply one. intros w h. exact(proj1(proj2(DeskRoutes.rail_law n w))(no _ h)).
 - intro h. split;[exact live|]. intros w hw.
   exact(proj2(proj2(DeskRoutes.rail_law n w))(proj2(one false)h w hw)).
Qed.

Theorem exhaustive n r(ok:located n r):
 impossible(graph n r) \/ permits n r \/ blocked n r \/ mixedEnd n r.
Proof.
 destruct(inspect n r ok)as[bad|[x [y proof]]];[now left|].
 right. pose proof(reduce _ _ _ _ proof)as t.
 pose proof(pinned _ _ _ _ _ _ ok proof (proj1(proj1 proof))(Nat.le_refl n)).
 destruct(Nat.lt_ge_cases(before x n)(before y n))as[e|e].
 - right;right. exact(proj2(mixed _ _ _ _ ok t)e).
 - destruct(DeskRoutes.track x n)eqn:p.
   + left. apply(proj1(oldQuestion _ _ _ _ ok t));split;[lia|assumption].
   + right;left. apply(proj2(oldQuestion _ _ _ _ ok t));split;[lia|assumption].
Qed.
