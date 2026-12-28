From Stdlib Require Import Arith Bool List Lia.
Require Sections.
Import ListNotations.

Definition Arc:=(nat*(nat*(nat*nat)))%type.
Definition Graph:=list Arc.
Definition Label:=nat->nat.
Definition legal n (e:Graph):=forall x y p q,In(x,(y,(p,q)))e->x<=n /\ y<=n.
Definition respects (e:Graph)(h:Label):=forall x y p q,In(x,(y,(p,q)))e->h y+q<=h x+p.

Inductive Route (e:Graph)(i:nat):nat->nat->nat->Prop:=
 | here:Route e i i 0 0
 | add:forall x y a b p q,Route e i x a b->In(x,(y,(p,q)))e->Route e i y(a+p)(b+q).

Definition impossible e:=exists i p q,Route e i i p q /\ p<q.
Definition turn(x:Arc):Arc:=(fst(snd x),(fst x,snd(snd x))).
Definition rev(e:Graph):=map turn e.
Definition exactAt n e(h:Label):=forall i,i<=n->exists p q,Route e 0 i p q /\ h i+q=n+p.
Definition optimal n e(h:Label):=h 0=n /\ respects e h /\ exactAt n e h.

Lemma join e i j k a b c d(u:Route e i j a b)(v:Route e j k c d):
 Route e i k(a+c)(b+d).
Proof.
 induction v as[|x y f l p q r ih edge].
 - now rewrite !Nat.add_0_r.
 - rewrite !Nat.add_assoc. exact(add _ _ _ _ _ _ _ _ ih edge).
Qed.
Theorem debit e i j p q h(s:respects e h)(w:Route e i j p q):h j+q<=h i+p.
Proof.
 induction w as[|x y a b u v r ih edge];[lia|]. specialize(s _ _ _ _ edge);lia.
Qed.
Lemma rejects e h(s:respects e h):~impossible e.
Proof.
 intros[i [a [b [r bad]]]]. pose proof(debit _ _ _ _ _ _ s r);lia.
Qed.

Lemma flip e x y p q:In(x,(y,(p,q)))(rev e)<->In(y,(x,(p,q)))e.
Proof.
 unfold rev. rewrite in_map_iff. split.
 - intros[[i [j [a b]]][eq m]]. cbn [turn fst snd]in eq. injection eq as -> -> -> ->. exact m.
 - intro t. exists(y,(x,(p,q))). now split.
Qed.
Lemma legalRev n e(v:legal n e):legal n(rev e).
Proof.
 intros x y p q h. apply(proj1(flip e x y p q)) in h. specialize(v _ _ _ _ h);lia.
Qed.
Theorem reverseRoute e i j p q(r:Route e i j p q):Route(rev e)j i p q.
Proof.
 induction r as[|x y a b p q r ih step];[apply here|].
 assert(edge:In(y,(x,(p,q)))(rev e))by(now apply flip).
 assert(once:Route(rev e)y x(0+p)(0+q))by(eapply add;[apply here|exact edge]).
 pose proof(join _ _ _ _ _ _ _ _ once ih)as h.
 rewrite !Nat.add_0_l,(Nat.add_comm p),(Nat.add_comm q)in h;exact h.
Qed.
Lemma unturn e:rev(rev e)=e.
Proof.
 induction e as[|[a [b [p q]]]r ih];[reflexivity|]. unfold rev in *. cbn. now rewrite ih.
Qed.
Lemma returnRoute e i j p q(r:Route(rev e)i j p q):Route e j i p q.
Proof. apply reverseRoute in r. now rewrite unturn in r. Qed.
Lemma returnBad e(bad:impossible(rev e)):impossible e.
Proof. destruct bad as[i [p [q [r h]]]]. exists i,p,q. split;[now apply returnRoute|assumption]. Qed.

Lemma detect e h:respects e h \/ exists x y p q,In(x,(y,(p,q)))e /\ h x+p<h y+q.
Proof.
 induction e as[|[i [j [a b]]]e ih];[left;intros x y p q m;contradiction|].
 destruct(Nat.lt_ge_cases(h i+a)(h j+b))as[fails|ok].
 - right. exists i,j,a,b. split;[now left|assumption].
 - destruct ih as[good|[x [y [p [q [m l]]]]]].
   + left. intros x y p q [eq|mem];[injection eq as -> -> -> ->;lia|now apply good].
   + right. exists x,y,p,q. split;[now right|assumption].
Qed.
