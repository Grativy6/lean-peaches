From Stdlib Require Import Arith Lia Bool List.
Require Import FirstOffer Turns Ranks Reach Offers.
Import ListNotations.

Definition Policy:=nat->nat->bool.
Definition keepAll:Policy:=fun _ _=>true.
Definition forget:Policy:=fun _ _=>false.
Definition slot n x y:=n*y+x+1.
Definition listener n (keep:Policy):Machine:=
 {|start:=0;
   step:=fun q z=>
    let x:=(q-1)mod n in let y:=(q-1)/n in
    if (q=?0)||(1+n*n<=?q)then slot n z z
    else if (z=?y)&&keep x y then q else slot n y z;
   charge:=fun q i=>(q=?0)||(negb(i=?(q-1)mod n)&&negb(i=?(q-1)/n))|}.

Lemma fits n x y (hx:x<n)(hy:y<n):slot n x y<1+n*n.
Proof. unfold slot. nia. Qed.
Theorem fitMachine n m keep (room:1+n*n<=m):bounded n m(listener n keep).
Proof.
 split;[change(0<m);lia|]. intros q i bound hi. unfold listener. cbn [step].
 destruct((q=?0)||(1+n*n<=?q))eqn:active.
 - pose proof(fits n i i hi hi). lia.
 - rewrite orb_false_iff,Nat.eqb_neq,Nat.leb_gt in active.
   pose proof(Nat.div_mod (q-1)n ltac:(lia)).
   assert(prior:(q-1)/n<n)by nia.
   pose proof(fits _ _ _ prior hi). destruct((_=?_)&&_);lia.
Qed.
Lemma parsed n x y (hx:x<n)(hy:y<n):
 (slot n x y-1)mod n=x /\ (slot n x y-1)/n=y.
Proof.
 replace (slot n x y-1)with (y*n+x)by(unfold slot;nia).
 split.
 - rewrite Nat.add_comm,Nat.Div0.mod_add. now apply Nat.mod_small.
 - rewrite Nat.div_add_l,Nat.div_small by lia. lia.
Qed.

Theorem turn n x y (hx:x<n)(hy:y<n)(keep:Policy) z:
 step(listener n keep)(slot n x y)z=
 if (z=?y)&&keep x y then slot n x y else slot n y z.
Proof.
 destruct(parsed _ _ _ hx hy)as [l r]. pose proof(fits _ _ _ hx hy).
 assert(nz:slot n x y<>0)by(unfold slot;lia). unfold listener. cbn [step]. rewrite l,r.
 destruct(Nat.eqb_spec(slot n x y)0),(Nat.leb_spec0 (1+n*n)(slot n x y));try lia;reflexivity.
Qed.
Theorem table n x y (hx:x<n)(hy:y<n) keep i:
 charge(listener n keep)(slot n x y)i=true<->i<>x /\ i<>y.
Proof.
 destruct(parsed _ _ _ hx hy)as [l r]. unfold listener. cbn [charge]. rewrite l,r.
 rewrite orb_true_iff,andb_true_iff,!negb_true_iff,!Nat.eqb_neq,Nat.eqb_eq.
 unfold slot. lia.
Qed.

Lemma rankSurvival n x y i f (good:proper n 2 f)(hi:i<n)(hy:y<n)(hx:x<n)
 (top:f y=2)(neq:i<>y)(different:i<>x)(seen:f i<>3)(now:0<update true 2 f x i):
 x=y /\ 0<f i.
Proof.
 pose proof(proj1 good i hi)as cap.
 assert(f i<>2)by(intro e;apply neq;apply(proj2 good);lia).
 unfold update,fade in now. destruct(Nat.eq_dec i x);[contradiction|].
 destruct(Nat.eqb_spec(f i)3);[contradiction|].
 destruct(Nat.leb_spec0(f x)2),(Nat.leb_spec0(f i)(f x));cbn [andb]in now;try lia.
 assert(f i<>f x)by(intro e;apply different;apply(proj2 good);lia).
 split;[apply(proj2 good)|];lia.
Qed.
Lemma survivor n r t x y i (ok:lawful r 2(y::t))(v:valid n(y::t))
 (hi:i<n)(hx:x<n)(neq:i<>y)(different:i<>x)
 (seen:In i(y::t))(now:live r(x::y::t)i):
 r=true /\ x=y /\ live r(y::t)i.
Proof.
 pose proof(v y(or_introl eq_refl))as hy.
 assert(old:run r 2(y::t)i<>3)by(intro h;exact(proj1(never _ _ _)h seen)).
 destruct r.
 - split;[reflexivity|].
   exact(rankSurvival n x y i _ (proj1(reached _ _ _ v ok))hi hy hx
     ltac:(cbn [run];unfold update;destruct(Nat.eq_dec y y);congruence)neq different old now).
 - assert(cap:forall s,fit n 2(run false 2 s)).
   { induction s;[intros j _;apply Nat.le_refl|apply step_fit;assumption]. }
   specialize(cap t i hi).
   assert(prev:run false 2(y::t)i<=1).
   { cbn [run]in old|-*. unfold update,fade in old|-*. cbn [andb]in old|-*.
     destruct(Nat.eq_dec i y);[contradiction|]. destruct(Nat.eqb_spec(run false 2 t i)3);lia. }
   change(0<update false 2 (run false 2(y::t))x i)in now.
   unfold update,fade in now. cbn [andb]in now. destruct(Nat.eq_dec i x);[contradiction|].
   destruct(Nat.eqb_spec(run false 2(y::t)i)3);lia.
Qed.

Definition permits n r (keep:Policy):=
 r=true->forall x y,x<n->y<n->x<>y->keep x y=true.

Theorem representation n r keep (promise:permits n r keep) h x
 (v:valid n(x::h))(good:lawful r 2(x::h)):
 exists a,a<n /\ In a(x::h) /\ after(listener n keep)(x::h)=slot n a x /\
   forall i,i<n->In i(x::h)->live r(x::h)i->i=x \/ i=a.
Proof.
 revert x v good. induction h as [|y t ih];intros x v good.
 - exists x. split;[apply v;now left|]. split;[now left|]. split;[reflexivity|].
   intros i _ [eq|bad];[left;congruence|contradiction].
 - pose proof(v _ (or_introl eq_refl))as hx.
   assert(vy:valid n(y::t))by(intros j mem;apply v;right;assumption).
   pose proof(vy _ (or_introl eq_refl))as hy.
   destruct(ih _ vy (proj1 good))as [a [ha [mem [code cover]]]].
   change(exists k,k<n /\ In k(x::y::t) /\
     step(listener n keep)(after(listener n keep)(y::t))x=slot n k x /\
     forall i,i<n->In i(x::y::t)->live r(x::y::t)i->i=x \/ i=k).
   rewrite code,(turn _ _ _ ha hy).
   destruct((x=?y)&&keep a y)eqn:E.
   + rewrite andb_true_iff,Nat.eqb_eq in E. destruct E as [-> _].
     exists a. split;[exact ha|]. split;[now right|]. split;[reflexivity|].
     intros i hi past now. destruct(Nat.eq_dec i y);[auto|].
     destruct past as [eq|seen];[congruence|].
     destruct(survivor _ _ _ _ _ _ (proj1 good)vy hi hy n0 n0 seen now)
       as [_ [_ p]]. exact(cover i hi seen p).
   + exists y. split;[exact hy|]. split;[right;now left|]. split;[reflexivity|].
     intros i hi past now. destruct(Nat.eq_dec i x)as [eq|ne];[auto|].
     destruct(Nat.eq_dec i y)as [eq|neq];[auto|].
     destruct past as [eq|seen];[congruence|].
     destruct(survivor _ _ _ _ _ _ (proj1 good)vy hi hx neq ne seen now)
       as [rank [xy old]]. destruct(cover i hi seen old)as [bad|ia];[contradiction|].
     pose proof(promise rank a y ha hy ltac:(lia)). rewrite xy,Nat.eqb_refl,H in E. discriminate.
Qed.

Theorem correctListener n r keep (promise:permits n r keep):correct n r(listener n keep).
Proof.
 intros [|x t] v ok i hi legal.
 - unfold listener. cbn [after charge In start Nat.eqb orb]. intuition.
 - pose proof(v _ (or_introl eq_refl))as hx.
   destruct(representation _ _ _ promise t x v ok)as [a [ha [mem [code cover]]]].
   rewrite code,(table _ _ _ ha hx).
   split.
   + intros [ia ix] old. destruct(cover i hi old legal);contradiction.
   + intro fresh. split;intro e;subst i;apply fresh;[assumption|now left].
Qed.
