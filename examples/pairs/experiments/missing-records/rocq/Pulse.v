From Stdlib Require Import Arith Lia Bool List.
Require Import FirstOffer Listener.
Import ListNotations.

Definition Edge:=(nat*nat)%type.
Definition Episode:=(nat*list nat)%type.
Definition Plan:=list Episode.
Fixpoint transcript L l q:list bool:=match l with
 | []=>[] | z::t=>charge L q z::transcript L t (step L q z)end.
Definition log n p (s:Episode):=transcript(listener n p)(fst s::snd s)0.

(* x and y are the two most recent distinct IDs, oldest first. Use x=y
   until another appears. warm says that y just repeated. *)
Definition prevSlot (p:Policy) x y (warm:bool):=
 if warm && negb(p x y)then y else x.
Definition focus n p x y b:=slot n(prevSlot p x y b)y.
Definition out (p:Policy)x y b z:=
 if z=?y then false else if z=?x then b && negb(p x y)else true.
Fixpoint records p x y b l:=match l with
 | []=>[] | z::t=>out p x y b z::(if z=?y then records p x y true t else records p y z false t)end.
Fixpoint taps x y (b:bool) l:list Edge:=match l with
 | []=>[]
 | z::t=>if z=?y then taps x y true t
   else if (z=?x)&&b then (x,y)::taps y z false t else taps y z false t end.
Definition tested (s:Episode):=taps(fst s)(fst s)false(snd s).
Definition allTests (s:Plan):=flat_map tested s.
Definition agreeOn (p q:Policy) (a:list Edge):=forall i j,In(i,j)a->p i j=q i j.
Definition within n (s:Episode):=fst s<n /\ valid n(snd s).
Definition ready n (s:Plan):=forall e,In e s->within n e.
Definition sameLog n (s:Plan)p q:=forall e,In e s->log n p e=log n q e.
Definition identical n (p q:Policy):=forall x y,x<n->y<n->x<>y->p x y=q x y.
Definition covers n S:=forall x y,x<n->y<n->x<>y->In(x,y)(allTests S).
Definition learns n S:=forall p q,sameLog n S p q->identical n p q.
Definition detects n S:=forall p,sameLog n S p keepAll->identical n p keepAll.

Lemma inRange n p x y b (hx:x<n)(hy:y<n):prevSlot p x y b<n.
Proof. unfold prevSlot. destruct(_&&_);assumption. Qed.
Theorem output n x y (hx:x<n)(hy:y<n) p b z:
 charge(listener n p)(focus n p x y b)z=out p x y b z.
Proof.
 apply Bool.eq_true_iff_eq. unfold focus.
 rewrite(table _ _ _ (inRange n p x y b hx hy) hy).
 unfold prevSlot,out.
 destruct b,(p x y),(Nat.eqb_spec z y),(Nat.eqb_spec z x);cbn [andb negb];intuition congruence.
Qed.
Theorem update n x y (hx:x<n)(hy:y<n) p b z:
 step(listener n p)(focus n p x y b)z=
 if z=?y then focus n p x y true else focus n p y z false.
Proof.
 unfold focus. rewrite(turn _ _ _ (inRange n p x y b hx hy) hy).
 destruct(Nat.eqb_spec z y)as [->|ne].
 - unfold prevSlot. destruct b,(p x y)eqn:e;cbn [andb negb];rewrite ?e;try reflexivity.
   destruct(p y y);reflexivity.
 - reflexivity.
Qed.
Theorem follows n p l x y b (hx:x<n)(hy:y<n)(v:valid n l):
 transcript(listener n p)l(focus n p x y b)=records p x y b l.
Proof.
 revert x y b hx hy v. induction l as [|z l ih];intros x y b hx hy v;[reflexivity|].
 pose proof(v z(or_introl eq_refl))as hz.
 assert(vl:valid n l)by(intros i hi;apply v;now right).
 cbn [transcript records]. rewrite(output _ _ _ hx hy),(update _ _ _ hx hy).
 destruct(z=?y);f_equal;apply ih;assumption.
Qed.
Theorem first n p s (h:within n s):log n p s=true::records p(fst s)(fst s)false(snd s).
Proof.
 change(true::transcript(listener n p)(snd s)(focus n p(fst s)(fst s)false)=
   true::records p(fst s)(fst s)false(snd s)).
 rewrite(follows _ _ _ _ _ _ (proj1 h)(proj1 h)(proj2 h)). reflexivity.
Qed.
Theorem tapped p q x y b l:
 records p x y b l=records q x y b l <->agreeOn p q(taps x y b l).
Proof.
 revert x y b. induction l as [|z l ih];intros x y b.
 - split;[intros _ i j bad;contradiction|reflexivity].
 - assert(put:forall a,agreeOn p q((x,y)::a)<->p x y=q x y /\ agreeOn p q a).
   { intro a. split.
     - intro ok. split;[apply ok;now left|intros i j m;apply ok;now right].
     - intros [e ok] i j [eq|mem];[injection eq as -> ->;assumption|now apply ok]. }
   cbn [records taps]. unfold out. destruct(Nat.eqb_spec z y)as [->|ne].
   + rewrite <-ih. split;congruence.
   + destruct(Nat.eqb_spec z x)as [->|neq];cbn [andb].
     * destruct b;cbn [andb].
       -- rewrite put,<-ih. split.
          ++ intro e. injection e as h k. split;[destruct(p x y),(q x y);intuition discriminate|assumption].
          ++ intros [-> ->]. reflexivity.
       -- rewrite <-ih. split;congruence.
     * rewrite <-ih. split;congruence.
Qed.

Theorem observation n S (v:ready n S) p q:
 sameLog n S p q<->agreeOn p q(allTests S).
Proof.
 assert(localLaw:forall s,In s S->(log n p s=log n q s <->agreeOn p q(tested s))).
 { intros s hs. rewrite(first _ _ _ (v _ hs)),(first n q s (v _ hs)).
   unfold tested. rewrite <-tapped. split;congruence. }
 split.
 - intros eq i j mem. apply in_flat_map in mem. destruct mem as [s [hs u]].
   exact(proj1(localLaw s hs)(eq s hs)i j u).
 - intros ok e he. apply(localLaw e he). intros i j u. apply ok.
   apply in_flat_map. exists e. auto.
Qed.
Definition decEdge (a b:Edge):{a=b}+{a<>b}.
Proof. decide equality;apply Nat.eq_dec. Defined.
Theorem complete n S (v:ready n S):
 (learns n S<->covers n S) /\ (detects n S<->covers n S).
Proof.
 assert(enough:covers n S->learns n S).
 { intros cover p q seen x y hx hy ne.
   exact(proj1(observation _ _ v p q)seen _ _ (cover _ _ hx hy ne)). }
 assert(need:detects n S->covers n S).
 { intros sound x y hx hy ne.
   set(p:=(fun i j=>negb((i=?x)&&(j=?y))):Policy).
   assert(eq:sameLog n S p keepAll \/ In(x,y)(allTests S)).
   { destruct(in_dec decEdge(x,y)(allTests S))as [yes|no];[now right|].
     left. apply observation;[exact v|]. intros i j mem.
     unfold p,keepAll. destruct(Nat.eqb_spec i x),(Nat.eqb_spec j y);try reflexivity;subst;contradiction. }
   destruct eq as [yes|yes];[|assumption]. specialize(sound p yes x y hx hy ne).
   unfold p,keepAll in sound. rewrite !Nat.eqb_refl in sound. discriminate. }
 split;split;[intro f;apply need;intros p;apply f|exact enough|exact need|intros cover p;apply enough;exact cover].
Qed.
