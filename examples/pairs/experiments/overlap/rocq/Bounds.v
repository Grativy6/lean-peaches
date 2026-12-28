From Stdlib Require Import Arith Bool List Lia.
Require Import Arrows Sheet.
Require Sections Play.
Import ListNotations.

Definition switches (h:Label):Play.Setting:=fun i=>h i<?h(S i).
Definition firstBound n r w:=fits r w /\ forall i,i<=n->
  exists p q,Route(graph n r)0 i p q /\ Sections.before w i+q=p.
Definition lastBound n r w:=fits r w /\ forall i,i<=n->
  exists p q,Route(graph n r)i 0 p q /\ Sections.before w i+p=q.
Definition certificate n r a b:=lastBound n r a /\ firstBound n r b.

Theorem real n r h i(s:respects(graph n r)h)(hi:i<=n):
 h 0+Sections.before(switches h)i=h i.
Proof.
 induction i as[|i ih];[cbn;lia|].
 destruct(inLinks _ _ hi)as[go back].
 pose proof(s i (S i) 1 0 ltac:(apply in_or_app;now left)).
 pose proof(s (S i) i 0 0 ltac:(apply in_or_app;now left)).
 specialize(ih ltac:(lia)). cbn [Sections.before]. unfold Sections.num.
 unfold switches in *. destruct(Nat.ltb_spec0(h i)(h(S i)));lia.
Qed.

Lemma model n r h(ok:located n r)(s:respects(graph n r)h):fits r(switches h).
Proof.
 apply(precise _ _ ok). intros i j p q edge.
 destruct(safeGraph _ _ ok _ _ _ _ edge)as[u v].
 pose proof(real _ _ _ _ s u). pose proof(real _ _ _ _ s v).
 specialize(s _ _ _ _ edge);lia.
Qed.
Theorem first n r h(ok:located n r)(z:optimal n(graph n r)h):firstBound n r(switches h).
Proof.
 destruct z as[root [law cost]]. split;[exact(model _ _ _ ok law)|].
 intros i hi. destruct(cost _ hi)as[p [q [path eq]]]. pose proof(real _ _ _ _ law hi).
 exists p,q. split;[assumption|lia].
Qed.
Theorem last n r h(ok:located n r)(z:optimal n(Arrows.rev(graph n r))h):
 lastBound n r(switches(fun j=>n-h j)).
Proof.
 destruct z as[root [law cost]].
 assert(bound:forall i,i<=n->h i<=n).
 { intros i hi. pose proof(debit _ _ _ _ _ _ law(reverseRoute _ _ _ _ _ (backward r n i hi)));lia. }
 set(v:=(fun j=>n-h j):Label).
 assert(fit:respects(graph n r)v).
 { intros x y p q e. destruct(safeGraph _ _ ok _ _ _ _ e)as[i j].
   pose proof(bound _ i). pose proof(bound _ j).
   specialize(law y x p q(proj2(flip _ _ _ _ _)e)). unfold v;lia. }
 split;[exact(model _ _ _ ok fit)|].
 intros i hi. destruct(cost i hi)as[p [q [path eq]]].
 pose proof(real _ _ _ _ fit hi)as value. specialize(bound _ hi).
 exists p,q. split;[exact(returnRoute _ _ _ _ _ path)|].
 assert(root':v 0=0)by(unfold v;lia). assert(end':v i=n-h i)by reflexivity. lia.
Qed.

Theorem inspect n r(ok:located n r):impossible(graph n r) \/ exists a b,certificate n r a b.
Proof.
 destruct(bothSearches n r ok)as[bad|[x [y [l u]]]].
 - now left.
 - right. exists(switches(fun j=>n-y j)),(switches x).
   exact(conj(last _ _ _ ok u)(first _ _ _ ok l)).
Qed.

Theorem pinned n r a b w i(ok:located n r)(proof:certificate n r a b)(seen:fits r w)(hi:i<=n):
 Sections.before a i<=Sections.before w i /\ Sections.before w i<=Sections.before b i.
Proof.
 apply(precise _ _ ok)in seen.
 destruct(proj2(proj1 proof)i hi)as[p [q [down lo]]].
 destruct(proj2(proj2 proof)i hi)as[u [v [up high]]].
 pose proof(debit _ _ _ _ _ _ seen down). pose proof(debit _ _ _ _ _ _ seen up).
 assert(root:Sections.before w 0=0)by reflexivity;lia.
Qed.
Theorem inconsistent n r(ok:located n r):impossible(graph n r)<->~exists w,fits r w.
Proof.
 split.
 - intros bad[w h]. exact(rejects _ _ (proj1(precise _ _ ok _)h)bad).
 - intro no. destruct(inspect _ _ ok)as[bad|[a [b proof]]];[assumption|].
   exfalso. apply no. exists a. exact(proj1(proj1 proof)).
Qed.
