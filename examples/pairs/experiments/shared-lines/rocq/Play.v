From Stdlib Require Import Arith Bool List Lia.
Require Import DeskRoutes.
Import ListNotations.
Definition Setting:=nat->bool.
Definition Query:=Setting->nat.
Definition Rule:=Query->nat->Prop.
Definition Family:=Setting->Prop.
Definition Plan:=list(Query*nat).
Definition whole:Family:=fun _=>True.
Definition refineBy(s:Family)(q:Query)v:Family:=fun w=>s w /\ q w=v.
Definition settles n(s:Family):=forall a b,s a->s b->track a n=track b n.
Fixpoint bill (p:Plan):=match p with
 | []=>0 | (_,c)::l=>c+bill l end.
Definition licensed(r:Rule)(p:Plan):=forall x,In x p->r(fst x)(snd x).
Definition equalOn(p:Plan)(w v:Setting):=forall x,In x p->fst x w=fst x v.
Definition distinguishes n p:=forall a b,equalOn p a b->track a n=track b n.
Definition fixed n r b:=exists p,licensed r p /\ bill p<=b /\ distinguishes n p.
Inductive Play (n:nat)(r:Rule):nat->Family->Prop:=
 | done:forall b s,settles n s->Play n r b s
 | ask:forall b s q c u,r q c->c+u<=b->
    (forall v,Play n r u(refineBy s q v))->Play n r b s.
Definition adaptive n r b:=Play n r b whole.
Theorem inserted w n:clean Port(add Port(rail n w)(top n)entry)<->track w n=true.
Proof.
 pose proof(insert_law _ _ (top n) entry (proj1(rail_law n w)))as e.
 change(clean Port(add Port(rail n w)(top n)entry)<->~ReturnRail n w)in e.
 rewrite e. pose proof(proj2(rail_law n w))as x. unfold iffP,dark in x.
 rewrite x. destruct(track w n);intuition congruence.
Qed.
Lemma consRule r q c p (ok:licensed r((q,c)::p)):r q c /\ licensed r p.
Proof. split;[exact(ok(q,c)(or_introl eq_refl))|intros x hx;apply ok;now right]. Qed.
Lemma consAgree q c p w v:equalOn((q,c)::p)w v<->q w=q v /\ equalOn p w v.
Proof.
 split.
 - intro e. split;[exact(e(q,c)(or_introl eq_refl))|intros x hx;apply e;now right].
 - intros[e h]x [<-|m];[exact e|apply h;assumption].
Qed.
Lemma useList n r b (s:Family)p(ok:licensed r p)(room:bill p<=b)
 (works:forall w v,s w->s v->equalOn p w v->track w n=track v n):Play n r b s.
Proof.
 revert b s ok room works. induction p as[|[q c]p ih];intros b s ok room works.
 - apply done. intros w v x y. apply(works _ _ x y). intros z h;contradiction.
 - destruct(consRule _ _ _ _ ok)as[first rest].
   apply(ask _ _ _ _ q c(bill p));[exact first|exact room|].
   intro z. apply ih;[assumption|lia|].
   intros w v [x e][y f]h. apply(works _ _ x y). apply consAgree. split;[rewrite e,f;reflexivity|exact h].
Qed.
Theorem later n r b(h:fixed n r b):adaptive n r b.
Proof. destruct h as[p [ok [money done']]]. eapply useList;[exact ok|exact money|intros w v _ _;apply done']. Qed.
Theorem atSetting n r b s(win:Play n r b s)w(live:s w):
 exists p,licensed r p /\bill p<=b /\forall v,s v->equalOn p w v->track w n=track v n.
Proof.
 induction win as[b s finish|b s q c u ok money later' ih].
 - exists []. split;[intros x h;contradiction|]. split;[cbn;lia|intros v hv _;apply finish;assumption].
 - destruct(ih(q w)(conj live eq_refl))as[p [valid [left beats]]].
   exists((q,c)::p). split.
   + intros x [<-|m];[exact ok|apply valid;assumption].
   + split;[cbn [bill];lia|].
     intros v hv h. apply consAgree in h as[head rest]. apply beats;[split;auto|exact rest].
Qed.
