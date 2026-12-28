From Stdlib Require Import Arith Bool List Lia.
Require Import Arrows.
Require Play Sections Descent.
Import ListNotations.

Definition Report:=list(nat*(nat*(nat*nat))).
Definition located n (r:Report):=forall i j l u,In(i,(j,(l,u)))r->i<=j /\ j<=n.
Definition fits (r:Report)(w:Play.Setting):=
 forall i j l u,In(i,(j,(l,u)))r->l<=Sections.tally i j w /\Sections.tally i j w<=u.

Fixpoint links n:Graph:=match n with
 |0=>[] |S i=>(i,(S i,(1,0)))::(S i,(i,(0,0)))::links i end.
Fixpoint fromRows(r:Report):Graph:=match r with
 |[]=>[] |(i,(j,(l,u)))::t=>(i,(j,(u,0)))::(j,(i,(0,l)))::fromRows t end.
Definition graph n r:=links n++fromRows r.
Lemma inLinks n i(less:i<n):In(i,(S i,(1,0)))(links n) /\ In(S i,(i,(0,0)))(links n).
Proof.
 induction n as[|n ih];[lia|]. cbn [links In].
 destruct(Nat.eq_dec i n)as[->|a];[tauto|specialize(ih ltac:(lia));tauto].
Qed.
Lemma safeLinks n:legal n(links n).
Proof.
 induction n as[|n ih];[intros i j p q hit;contradiction|].
 intros i j p q [x|[x|x]];[injection x;lia|injection x;lia|specialize(ih _ _ _ _ x);lia].
Qed.
Lemma safeGraph n r(whereAt:located n r):legal n(graph n r).
Proof.
 assert(inside:legal n(fromRows r)).
 { induction r as[|[x [y [l u]]]r ih];[intros i j p q hit;contradiction|].
   pose proof(whereAt _ _ _ _(or_introl eq_refl)).
   intros i j p q [z|[z|z]];[injection z;lia|injection z;lia|].
   specialize(ih ltac:(intros k t a b m;apply(whereAt k t a b);now right)). exact(ih _ _ _ _ z). }
 intros i j p q h. apply in_app_iff in h as[hit|hit];[exact(safeLinks n _ _ _ _ hit)|exact(inside _ _ _ _ hit)].
Qed.
Lemma forward r n i(hi:i<=n):Route(graph n r)0 i i 0.
Proof.
 induction i as[|i ih];[apply here|].
 assert(edge:In(i,(S i,(1,0)))(graph n r))by
   (apply in_or_app;left;exact(proj1(inLinks _ _ hi))).
 pose proof(add _ _ _ _ _ _ _ _ (ih ltac:(lia))edge)as path.
 rewrite Nat.add_1_r in path;exact path.
Qed.
Lemma backward r n i(hi:i<=n):Route(graph n r)i 0 0 0.
Proof.
 induction i as[|i ih];[apply here|].
 assert(edge:In(S i,(i,(0,0)))(graph n r))by
   (apply in_or_app;left;exact(proj2(inLinks _ _ hi))).
 pose proof(add _ _ _ _ _ _ _ _ (here _ _)edge)as step.
 exact(join _ _ _ _ _ _ _ _ step(ih ltac:(lia))).
Qed.
Theorem bothSearches n r(ok:located n r):
 impossible(graph n r) \/ exists a b,optimal n(graph n r)a /\ optimal n(Arrows.rev(graph n r))b.
Proof.
 pose proof(safeGraph _ _ ok)as inBound.
 assert(out:Descent.home n(graph n r)).
 { intros j hi. exists 0,0. split;[apply backward;assumption|lia]. }
 assert(back:Descent.home n(Arrows.rev(graph n r))).
 { intros j hi. exists j,0. split;[apply reverseRoute;apply forward;assumption|lia]. }
 assert(upper:exactAt n(graph n r)(fun j=>n+j)).
 { intros j hi. exists j,0. split;[apply forward;assumption|lia]. }
 assert(lower:exactAt n(Arrows.rev(graph n r))(fun _=>n)).
 { intros j hi. exists 0,0. split;[apply reverseRoute;apply backward;assumption|lia]. }
 destruct(Descent.solve _ _ _ inBound out upper ltac:(cbn;lia))as[loop|[a x]];[now left|].
 destruct(Descent.solve _ _ _ (legalRev _ _ inBound)back lower ltac:(cbn;lia))as[bad|[b y]].
 - left. now apply returnBad.
 - right. now exists a,b.
Qed.

Lemma combine e d h:respects(e++d)h <-> respects e h /\ respects d h.
Proof.
 split.
 - intro p. split;intros i j a b m;apply p;apply in_or_app;auto.
 - intros[x y]i j a b z. apply in_app_iff in z as[m|m];[apply x|apply y];assumption.
Qed.
Lemma readLinks n w:respects (links n)(Sections.before w).
Proof.
 induction n as[|n ih];[intros i j p q h;contradiction|].
 assert(step:Sections.before w n<=Sections.before w(S n) /\
     Sections.before w(S n)<=Sections.before w n+1).
 { cbn [Sections.before]. unfold Sections.num. destruct(w n);lia. }
 intros i j p q [a|[a|a]];[injection a as <- <- <- <-;lia|injection a as <- <- <- <-;lia|now apply ih].
Qed.
Theorem precise n r(ok:located n r)w:fits r w<->respects(graph n r)(Sections.before w).
Proof.
 unfold graph;rewrite combine. pose proof(readLinks n w)as free.
 enough(part:fits r w<->respects(fromRows r)(Sections.before w))by tauto.
 induction r as[|[i [j [l u]]]r ih].
 - split;intros _ x y a b m;contradiction.
 - pose proof(proj1(ok _ _ _ _(or_introl eq_refl)))as ij.
   specialize(ih ltac:(intros x y a b h;apply(ok x y a b);now right)).
   assert(eq:Sections.tally i j w=Sections.before w j-Sections.before w i)by
     (unfold Sections.tally;now rewrite(Nat.min_l i j ij),(Nat.max_r i j ij)).
   pose proof(proj1(Sections.span w i j ij))as bound.
   split.
   + intro valid. pose proof(valid _ _ _ _(or_introl eq_refl))as limits.
     assert(old:respects(fromRows r)(Sections.before w))by
       (apply ih;intros x y a b h;apply(valid x y a b);now right).
     intros x y p q [z|[z|z]];[injection z as <- <- <- <-;lia|injection z as <- <- <- <-;lia|now apply old].
   + intro valid. pose proof(valid i j u 0 (or_introl eq_refl))as hi.
     pose proof(valid j i 0 l (or_intror(or_introl eq_refl)))as lo.
     assert(old:fits r w)by(apply ih;intros x y a b h;apply valid;now right;right).
     intros x y a b [z|z];[injection z as <- <- <- <-;lia|now apply old].
Qed.
