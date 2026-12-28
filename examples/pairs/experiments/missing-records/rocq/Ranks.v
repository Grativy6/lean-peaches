From Stdlib Require Import Arith Lia Bool List.
Require Import Turns.

Definition proper n w (a:State) := fit n w a /\
 (forall i j,i<n->j<n->0<a i->a i<=w->a i=a j->i=j).
Definition room n w (a:State):=
 forall f:State,(forall i,i<n->0<a i->0<f i /\ f i<=w)->
   exists i j,i<n /\ j<n /\ 0<a i /\ 0<a j /\ f i=f j /\ i<>j.
Definition visible n w d (a:State):=exists i,i<n /\ 0<a i /\ a i<=w /\ a i<d.
Definition types n w (a b:State):=forall i,i<n->(a i=S w<->b i=S w).
Definition matchView n w d a b:=capped n d a b /\ (visible n w d a->types n w a b).

Lemma search n (P:nat->Prop)(dec:forall i,{P i}+{~P i}):
 {exists i,i<n /\ P i}+{~exists i,i<n /\ P i}.
Proof.
 induction n as [|n ih].
 - right. intros [i [lt _]]. lia.
 - destruct ih as [yes|no].
   + left. destruct yes as [i [lt v]]. exists i. split;[lia|assumption].
   + destruct(dec n).
     * left. exists n. split;[lia|assumption].
     * right. intros [i [lt v]]. apply no. exists i. split;[|assumption].
       destruct(Nat.eq_dec n i);[congruence|lia].
Qed.

Lemma step_proper n w a x (ok:proper n w a)(hx:x<n)(go:0<a x):
 proper n w(update true w a x).
Proof.
 split;[apply step_fit;exact(proj1 ok)|]. intros j k hj hk pos small eq.
 assert(desc:forall z,z<n->z<>x->0<update true w a x z->update true w a x z<=w->
  0<a z /\ a z<=w /\ update true w a x z<w /\
  ((a z<a x /\ a x<=w /\ update true w a x z=a z) \/
    ((a x<a z \/ w<a x) /\ update true w a x z+1=a z))).
 { intros z hz ne p lim.
   pose proof(proj1 ok z hz)as f.
   pose proof(proj2 ok z x hz hx)as zi.
   unfold update,fade in p,lim|-*. destruct(Nat.eq_dec z x);[contradiction|].
   destruct(Nat.eqb_spec(a z)(S w));[lia|].
   assert(a z<>a x)by(intro e;apply ne;apply zi;lia).
   cbn [andb] in p,lim|-*. destruct(Nat.leb_spec0(a x)w),(Nat.leb_spec0(a z)(a x));
   cbn [andb]in p,lim|-*;lia. }
 assert(top:update true w a x x=w)by(unfold update;destruct(Nat.eq_dec x x);congruence).
 destruct(Nat.eq_dec j x)as [->|je],(Nat.eq_dec k x)as [->|ke].
 - reflexivity.
 - pose proof(desc k hk ke ltac:(lia) ltac:(lia)). lia.
 - pose proof(desc j hj je pos small). lia.
 - pose proof(desc j hj je pos small). pose proof(desc k hk ke ltac:(lia)ltac:(lia)).
   apply(proj2 ok);lia.
Qed.

Lemma retainRoom n w a b (ra:room n w a)(more:forall x,x<n->0<a x->0<b x):
 room n w b.
Proof.
 intros f fit. destruct(ra f(fun j hj p=>fit _ hj(more j hj p)))as [u [v [hu [hv [pu [pv [e ne]]]]]]].
 exists u,v. repeat split;auto.
Qed.

Theorem unused n w a (ok:proper n w a)(ra:room n w a):
 exists x,x<n /\ a x=S w.
Proof.
 destruct(search n (fun x=>a x=S w)(fun x=>Nat.eq_dec(a x)(S w)))as [yes|no];[exact yes|].
 assert(bound:forall i,i<n->0<a i->0<a i /\ a i<=w).
 { intros i hi p. pose proof(proj1 ok i hi). assert(a i<>S w)by(intro;apply no;exists i;auto). lia. }
 destruct(ra a bound)as [i [j [hi [hj [pi [_ [e ne]]]]]]].
 exfalso. apply ne. exact(proj2 ok i j hi hj pi (proj2(bound _ hi pi)) e).
Qed.

Lemma stays w (a:State) x i (pw:0<w)(h:0<a x)(v:a x<=w)(u:0<a i):
 0<update true w a x i.
Proof.
 unfold update,fade. destruct(Nat.eq_dec i x),(Nat.eqb_spec(a i)(S w));try lia.
 destruct(Nat.leb_spec0(a x)w),(Nat.leb_spec0(a i)(a x));cbn [andb];lia.
Qed.
Lemma slow w (a:State) x i (ne:i<>x):a i<=update true w a x i+1.
Proof.
 unfold update,fade. destruct(Nat.eq_dec i x);[contradiction|].
 destruct(a i=?S w),(true && (a x<=?w) && (a i<=?a x));lia.
Qed.

Theorem advance n w a i (pw:0<w)(ok:proper n w a)(ra:room n w a)
 (hi:i<n)(alive:0<a i)(live:a i<=w):
 exists x,x<n /\ 0<a x /\ i<>x /\ update true w a x i+1=a i /\
 (1<a i->room n w(update true w a x)).
Proof.
 destruct(search n(fun y=>0<a y /\ a y<a i))as [[y [hy [py low]]]|none].
 - intro y. destruct(lt_dec 0(a y)),(lt_dec(a y)(a i));tauto.
 - assert(ne:i<>y)by(intro;subst;lia). exists y. split;[assumption|]. split;[assumption|].
   split;[assumption|]. split.
   + unfold update,fade. destruct(Nat.eq_dec i y);[contradiction|].
     destruct(Nat.eqb_spec(a i)(S w)),(Nat.leb_spec0(a y)w),(Nat.leb_spec0(a i)(a y));cbn [andb];lia.
   + intro. apply(retainRoom _ _ _ _ ra). intros j _ u. apply stays;lia.
 - destruct(unused _ _ _ ok ra)as [y [hy free]].
   assert(ne:i<>y)by(intro e;subst;lia).
   exists y. split;[exact hy|]. split;[lia|]. split;[exact ne|]. split.
   + unfold update,fade. destruct(Nat.eq_dec i y);[contradiction|].
     destruct(Nat.eqb_spec(a i)(S w)),(Nat.leb_spec0(a y)w);cbn [andb];lia.
   + intro more. apply(retainRoom _ _ _ _ ra).
     intros k hk pk. assert(a i<=a k).
     { destruct(le_dec(a i)(a k));[assumption|exfalso;apply none;exists k;lia]. }
     destruct(Nat.eq_dec k y)as [->|e].
     * unfold update. destruct(Nat.eq_dec y y);lia.
     * pose proof(slow w a y k e). lia.
Qed.

Theorem due n w d a b i (pw:0<w)(ok:proper n w a)(ra:room n w a)
 (fb:fit n w b)(same:agree n w true d a b)(hi:i<n):
 min d (b i)<=a i.
Proof.
 revert a b ok ra fb same. induction d as [|d ih];intros a b ok ra fb same;[cbn;lia|].
 pose proof(proj1(same i hi))as now0. pose proof(fb i hi)as limit.
 destruct(lt_dec 0(a i)),(le_dec(a i)w);try lia.
 destruct(advance n w a i pw ok ra hi l l0)as [x [hx [go [ne [h retain]]]]].
 pose proof(proj2(same x hx)go)as next.
 pose proof(slow w b x i ne)as lower.
 destruct(lt_dec 1(a i))as [more|notmore].
 - pose proof(ih _ _ (step_proper _ _ _ _ ok hx go) (retain more)(step_fit _ _ true _ fb x)next).
   lia.
 - destruct d;[lia|]. pose proof(proj1(next i hi)). lia.
Qed.
