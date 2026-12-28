From Stdlib Require Import Arith List Lia Bool.
Require Import FirstOffer TwoTurns Monitor.
Import ListNotations.
Definition State:=nat->nat.
Definition init w :State:=fun _=>S w.
Definition fade (rank:bool) w t v:=
 if v=?S w then v else if rank && (t<=?w) && (v<=?t) then v else v-1.
Definition update rank w (a:State)x:State:=
 fun i=>if Nat.eq_dec i x then w else fade rank w (a x)(a i).
Fixpoint agree n w rank d (a b:State):Prop:=match d with
 | 0=>True
 | S r=>forall x,x<n->(0<a x<->0<b x) /\
      (0<a x->agree n w rank r (update rank w a x)(update rank w b x))end.
Definition fit n w (a:State):=forall i,i<n->a i<=S w.
Definition capped n d (a b:State):=forall i,i<n->min d(a i)=min d(b i).

Lemma reverse n w rank d a b (same:agree n w rank d a b):agree n w rank d b a.
Proof.
 revert a b same. induction d as [|d ih];intros a b same;[exact I|].
 intros x hx. destruct(same x hx)as [p h]. split;[now symmetry|].
 intro go. apply ih. now apply h,p.
Qed.
Lemma step_fit n w rank a (h:fit n w a) x:fit n w(update rank w a x).
Proof.
 intros i hi. specialize(h i hi). unfold update,fade.
 destruct(Nat.eq_dec i x);[lia|]. destruct (a i=?S w), (rank && (a x <=? w) && (a i <=? a x));lia.
Qed.
Lemma tick w d (a b:State) x i (u:a i<=S w) (v:b i<=S w)
 (eq:min(S d)(a i)=min(S d)(b i)):
 min d(update false w a x i)=min d(update false w b x i).
Proof.
 unfold update,fade. destruct(Nat.eq_dec i x);[reflexivity|].
 cbn [andb]. destruct(Nat.eqb_spec (a i)(S w)),(Nat.eqb_spec(b i)(S w));lia.
Qed.
Theorem turns_suffice n w d a b (fa:fit n w a)(fb:fit n w b)(e:capped n d a b):
 agree n w false d a b.
Proof.
 revert a b fa fb e. induction d as [|d ih];intros a b fa fb e;[exact I|].
 intros x hx. pose proof(e x hx). split;[lia|]. intro.
 apply ih;try now apply step_fit.
 intros i hi. apply tick;auto.
Qed.
Theorem turns_probe n w d (a b:State) x i (pos:0<w)(hx:x<n)(hi:i<n)(ne:i<>x)
 (u:a i<=S w)(v:b i<=S w)(go:0<a x)(same:agree n w false d a b):
 min d(a i)=min d(b i).
Proof.
 revert a b u v go same. induction d as [|d ih];intros a b u v go same;[reflexivity|].
 pose proof(proj1(same i hi))as now0.
 pose proof(proj2(same x hx)go)as cont.
 assert(step:forall z:State,z i<=S w->update false w z x i<=S w).
 { intros z bound. unfold update,fade. cbn [andb].
   destruct(Nat.eq_dec i x),(Nat.eqb (z i)(S w));lia. }
 assert(next:0<update false w a x x)by(unfold update;destruct(Nat.eq_dec x x);lia).
 pose proof(ih _ _ (step _ u)(step _ v)next cont)as h.
 unfold update,fade in h. cbn [andb]in h.
 destruct(Nat.eq_dec i x);[contradiction|].
 destruct(Nat.eqb_spec(a i)(S w)),(Nat.eqb_spec(b i)(S w));lia.
Qed.

Definition latestState n w (a:State):=a=init w \/ exists i,i<n /\ a i=w.
Theorem turns n w d a b (pos:0<w)(many:2<=n)(fa:fit n w a)(fb:fit n w b)
 (la:latestState n w a)(lb:latestState n w b):
 agree n w false d a b<->capped n d a b.
Proof.
 split;[|now apply turns_suffice]. intros h i hi.
 destruct d as [|d];[reflexivity|].
 assert(find:forall f:State,latestState n w f->(forall x,x<n->(0<a x<->0<f x))->
  f i=w \/ (exists x,x<n /\ i<>x /\ 0<a x)).
 { intros f recent same.
   destruct recent as [->|[y [hy live]]].
   - right. destruct(Nat.eq_dec i 0).
     + exists 1. split;[lia|]. split;[lia|]. apply same;[lia|unfold init;lia].
     + exists 0. split;[lia|]. split;[lia|]. apply same;[lia|unfold init;lia].
   - destruct(Nat.eq_dec i y)as [->|ne];[now left|].
     right. exists y. split;[assumption|]. split;[assumption|]. apply same;lia. }
 assert(probe:forall x,x<n->i<>x->0<a x->min(S d)(a i)=min(S d)(b i)).
 { intros x hx ne go. exact(turns_probe n w(S d)a b x i pos hx hi ne (fa _ hi)(fb _ hi)go h). }
 destruct(find a la ltac:(intros;reflexivity))as [a1|[x [hx [ne go]]]];
    [|exact(probe x hx ne go)].
 destruct(find b lb (fun j hj=>proj1(h j hj)))as [b1|[x [hx [ne go]]]];
    [now rewrite a1,b1|exact(probe x hx ne go)].
Qed.

Fixpoint run rank w (h:list nat):State:=match h with
 | []=>init w | i::t=>update rank w (run rank w t)i end.
Theorem actual n w d h g (pos:0<w)(many:2<=n)(vh:valid n h)(vg:valid n g):
 agree n w false d(run false w h)(run false w g)<->
 capped n d(run false w h)(run false w g).
Proof.
 assert(range:forall t,fit n w(run false w t)).
 { induction t as [|i t ih];[intros j hj;apply Nat.le_refl|apply step_fit;exact ih]. }
 assert(last:forall t,valid n t->latestState n w(run false w t)).
 { intros [|i t] ht;[left;reflexivity|]. right. exists i.
   split;[apply ht;now left|]. cbn [run]. unfold update. destruct(Nat.eq_dec i i);congruence. }
 exact(turns n w d _ _ pos many (range h)(range g)(last h vh)(last g vg)).
Qed.
