From Stdlib Require Import Arith Lia List Bool.
Require Import FirstOffer TwoTurns Turns Ranks Visibility.
Import ListNotations.

Fixpoint lawful rank w (h:list nat):Prop:=match h with
 | []=>True | x::t=>lawful rank w t /\ 0<run rank w t x end.
Definition dense n w (a:State):=
 forall i,i<n->forall r,0<r->r<=w->a i<=r->exists j,j<n /\ a j=r.

Lemma fill n w a x (hx:x<n)(full:dense n w a):dense n w(update true w a x).
Proof.
 intros i hi r low high le.
 destruct(Nat.eq_dec r w)as [->|top].
 - exists x. split;[assumption|]. unfold update. destruct(Nat.eq_dec x x);congruence.
 - assert(ne:i<>x)by(intro e;subst i;unfold update in le;destruct(Nat.eq_dec x x);lia).
   assert(order:(a x<=w /\ r<a x) \/ (w<a x \/ a x<=r))by lia. destruct order.
   + assert(limit:a i<=r).
     { unfold update,fade in le. destruct(Nat.eq_dec i x);[contradiction|].
       destruct(Nat.eqb_spec(a i)(S w)),(Nat.leb_spec0(a x)w),(Nat.leb_spec0(a i)(a x));
        cbn [andb]in le;lia. }
     destruct(full i hi r low high limit)as [j [hj t]].
     exists j. split;[assumption|]. unfold update,fade.
     destruct(Nat.eq_dec j x)as [->|diff];[lia|].
     destruct(Nat.eqb_spec(a j)(S w)),(Nat.leb_spec0(a x)w),(Nat.leb_spec0(a j)(a x));
       cbn [andb];lia.
   + pose proof(slow w a x i ne)as prev;
     destruct(full i hi (S r)ltac:(lia)ltac:(lia)ltac:(lia))as [j [hj t]];
     exists j;split;[assumption|];unfold update,fade;
     destruct(Nat.eq_dec j x)as [->|diff];[lia|];
     destruct(Nat.eqb_spec(a j)(S w)),(Nat.leb_spec0(a x)w),(Nat.leb_spec0(a j)(a x));
     cbn [andb];lia.
Qed.

Theorem reached n w h (vh:valid n h)(ok:lawful true w h):
 proper n w(run true w h) /\ dense n w(run true w h).
Proof.
 induction h as [|i t ih].
 - cbn [run]. unfold proper,dense,fit,init. intuition lia.
 - specialize(ih ltac:(intros j mem;apply vh;right;assumption) (proj1 ok)).
   pose proof(vh i (or_introl eq_refl))as hi.
   split;[exact(step_proper _ _ _ _ (proj1 ih) hi (proj2 ok))|exact(fill _ _ _ _ hi (proj2 ih))].
Qed.

(* Construct a representative of each rank by finite search. *)
Fixpoint locate (a:State) r n:=match n with
 | 0=>0 | S k=>if Nat.eq_dec (a k) r then k else locate a r k end.
Lemma found a r n (has:exists j,j<n /\ a j=r):
 locate a r n<n /\ a(locate a r n)=r.
Proof.
 induction n as [|n ih];destruct has as [j [hj t]];[lia|].
 cbn [locate]. destruct(Nat.eq_dec(a n)r)as [eq|ne];[lia|].
 assert(j<>n)by congruence. specialize(ih ltac:(exists j;lia)). lia.
Qed.
Lemma representatives n w a z (hz:z<n)(closed:a z=0)(full:dense n w a):
 exists f:nat->nat,forall i,i<w->f i<n /\ a(f i)=S i.
Proof.
 exists(fun i=>locate a(S i)n). intros i hi. apply found.
 exact(full z hz (S i)ltac:(lia)hi ltac:(lia)).
Qed.

Theorem quiet n w a (size:n<=w)(full:dense n w a)i(hi:i<n):0<a i.
Proof.
 destruct(Nat.eq_dec(a i)0)as [dead|live];[|lia].
 destruct(representatives _ _ _ _ hi dead full)as [f v].
 set(g:=fun j=>if Nat.eq_dec j w then i else f j).
 assert(bound:S w<=n).
 { apply(fit_count _ _ g).
   - intros j hj. unfold g. destruct(Nat.eq_dec j w);[assumption|apply v;lia].
   - intros j k hj hk eq. unfold g in eq.
     destruct(Nat.eq_dec j w)as [->|je],(Nat.eq_dec k w)as [->|ke];[reflexivity| | |].
     + specialize(v k ltac:(lia)). rewrite <-eq in v. lia.
     + specialize(v j ltac:(lia)). rewrite eq in v. lia.
     + pose proof(v k ltac:(lia)). specialize(v j ltac:(lia)). rewrite eq in v. lia. }
 lia.
Qed.

Lemma crowded n w a (g:nat->nat) (inside:forall j,j<S w->g j<n /\ 0<a(g j))
 (unique:forall i j,i<S w->j<S w->g i=g j->i=j):room n w a.
Proof.
 intros f fit.
 assert(ok:forall j,j<S w->0<f(g j) /\ f(g j)<=w).
 { intros j hj. exact(fit _ (proj1(inside j hj))(proj2(inside j hj))). }
 destruct(search n (fun i=>0<a i /\ exists j,j<n /\ 0<a j /\ f i=f j /\ i<>j))
   as [[i [hi [pi [j [hj [pj [eq ne]]]]]]]|no].
 - intro i. destruct(search n (fun j=>0<a j /\ f i=f j /\ i<>j)).
   + intro j. destruct(lt_dec 0(a j)),(Nat.eq_dec (f i)(f j)),(Nat.eq_dec i j);tauto.
   + destruct(lt_dec 0(a i));tauto.
   + tauto.
 - exists i,j. auto 8.
 - assert(bound:S w<=w).
   { apply(fit_count _ _ (fun j=>f(g j)-1)).
     + intros j hj. specialize(ok j hj). lia.
     + intros i j hi hj e. apply unique;try assumption.
       destruct(Nat.eq_dec(g i)(g j))as [same|ne];[assumption|].
       pose proof(ok i hi). specialize(ok j hj). exfalso;apply no.
       destruct(inside i hi)as [li pi]. destruct(inside j hj)as [lj pj].
       exists(g i). split;[exact li|]. split;[exact pi|]. exists(g j). lia. }
   lia.
Qed.

Theorem liveRoom n w a x (more:w<n)(full:dense n w a)(hx:x<n)(fresh:a x=S w):room n w a.
Proof.
 destruct(search n (fun z=>a z=0)(fun z=>Nat.eq_dec(a z)0))as [[z [hz closed]]|none].
 - destruct(representatives _ _ _ _ hz closed full)as [f v].
   set(g:=fun j=>if Nat.eq_dec j w then x else f j).
   assert(points:forall j,j<S w->g j<n /\ a(g j)=S j).
   { intros j hj. unfold g. destruct(Nat.eq_dec j w);[lia|apply v;lia]. }
   apply(crowded _ _ _ g).
   + intros i hi. specialize(points i hi). lia.
   + intros i j hi hj e. pose proof(points j hj). specialize(points i hi). rewrite e in points. lia.
 - apply(crowded _ _ _ (fun i=>i)).
   + intros i hi. destruct(Nat.eq_dec(a i)0);[exfalso;apply none;exists i;lia|lia].
   + auto.
Qed.

Definition rankView n w d (a b:State) :=
 n<=w \/ matchView n w d a b \/
 ((forall i,i<n->(0<a i<->0<b i)) /\ (forall i,i<n->a i<=w) /\ (forall i,i<n->b i<=w)).

Theorem rankActual n w d h g (pw:0<w)(vh:valid n h)(vg:valid n g)
 (hh:lawful true w h)(hg:lawful true w g):
 agree n w true d(run true w h)(run true w g)<->
 rankView n w d(run true w h)(run true w g).
Proof.
 destruct(reached _ _ _ vh hh)as [pa da]. destruct(reached _ _ _ vg hg)as [pb db].
 remember(run true w h)as a. remember(run true w g)as b.
 split.
 - intro e. destruct(le_dec n w)as [small|more];[now left|right].
   destruct d as [|d].
   + left. split;[intros i hi;reflexivity|]. intros [i bad];lia.
   + destruct(search n (fun i=>a i=S w)(fun i=>Nat.eq_dec(a i)(S w)))as [[i [hi hit]]|none].
     * left. exact(necessary _ _ _ _ _ pw pa pb (liveRoom n w a i ltac:(lia) da hi hit)e).
     * destruct(search n (fun i=>b i=S w)(fun i=>Nat.eq_dec(b i)(S w)))as [[i [hi hit]]|none'].
       -- left. refine (necessary _ _ _ _ _ pw pa pb _ e).
          apply (retainRoom _ _ _ _ (liveRoom n w b i ltac:(lia)db hi hit)).
          intros j hj. exact(proj2(proj1(e j hj))).
       -- right. split;[intros i hi;exact(proj1(e i hi))|]. split;intros i hi.
          ++ pose proof(proj1 pa i hi). destruct(Nat.eq_dec(a i)(S w));[exfalso;apply none;exists i;auto|lia].
          ++ pose proof(proj1 pb i hi). destruct(Nat.eq_dec(b i)(S w));[exfalso;apply none';exists i;auto|lia].
 - intros [small|[v|[cl [ca cb]]]].
   + clear -small da db. revert a b da db. induction d as [|d ih];intros a b da db.
     * exact I.
     * intros i hi. split.
       -- split;intro;[exact(quiet _ _ _ small db i hi)|exact(quiet _ _ _ small da i hi)].
       -- intro. apply ih;now apply fill.
   + exact(sufficient _ _ _ _ _ (proj1 pa)(proj1 pb)v).
   + exact(saturated _ _ _ _ _ pw cl ca cb).
Qed.
