From Stdlib Require Import Arith Lia Bool List.
Require Import Turns Ranks.

Lemma equalRanks n w d a b (pw:0<w)(pa:proper n w a)(pb:proper n w b)
 (ra:room n w a)(same:agree n w true d a b):capped n d a b.
Proof.
 destruct d as [|d];[intros i _;reflexivity|].
 pose proof(retainRoom n w a b ra (fun j hj=>proj1(proj1(same j hj))))as rb.
 intros j hj.
 pose proof(due _ _ _ _ _ _ pw pa ra (proj1 pb) same hj)as l.
 pose proof(due _ _ _ _ _ _ pw pb rb (proj1 pa)(reverse _ _ _ _ _ _ same)hj)as r.
 lia.
Qed.

Theorem seeFresh n w d a b x (pw:0<w)(pa:proper n w a)(pb:proper n w b)
 (ra:room n w a)(same:agree n w true d a b)
 (seen:visible n w d a)(hx:x<n)(fresh:a x=S w):b x=S w.
Proof.
 destruct seen as [i [hi [live [old near]]]].
 destruct d as [|d];[lia|].
 pose proof(equalRanks _ _ _ _ _ pw pa pb ra same)as caps.
 pose proof(caps _ hi)as iEq. pose proof(caps _ hx)as xEq.
 pose proof(proj1 pb x hx)as bx.
 destruct(Nat.eq_dec(b x)(S w))as [yes|newer];[exact yes|].
 assert(ne:i<>x)by(intro e;subst;lia).
 pose proof(proj2(same x hx)ltac:(lia))as next.
 assert(still:room n w(update true w a x)).
 { apply(retainRoom _ _ _ _ ra). intros y hy ay.
   pose proof(proj1(proj1(same y hy))ay)as by'.
   pose proof(stays w b x y pw ltac:(lia)ltac:(lia) by')as go.
   destruct d;[lia|]. exact(proj2(proj1(next y hy))go). }
 pose proof(due _ _ _ _ _ _ pw (step_proper n w a x pa hx ltac:(lia)) still
    (step_fit _ _ true _ (proj1 pb)x)next hi)as l.
 assert(drop:update true w a x i=a i-1).
 { unfold update,fade. destruct(Nat.eq_dec i x);[contradiction|].
   destruct(Nat.eqb_spec(a i)(S w)),(Nat.leb_spec0(a x)w);cbn [andb];lia. }
 assert(hold:update true w b x i=b i).
 { unfold update,fade. destruct(Nat.eq_dec i x);[contradiction|].
   destruct(Nat.eqb_spec(b i)(S w)),(Nat.leb_spec0(b x)w),(Nat.leb_spec0(b i)(b x));cbn [andb];lia. }
 rewrite drop,hold in l. lia.
Qed.

Lemma visibleBoth n w d a b (caps:capped n d a b)(seen:visible n w d a):visible n w d b.
Proof.
 destruct seen as [i [hi cond]]. specialize(caps i hi). exists i. lia.
Qed.
Theorem necessary n w d a b (pw:0<w)(pa:proper n w a)(pb:proper n w b)
 (ra:room n w a)(same:agree n w true d a b):matchView n w d a b.
Proof.
 pose proof(equalRanks _ _ _ _ _ pw pa pb ra same)as caps. split;[exact caps|].
 intros seen x hx.
 assert(rb:room n w b).
 { destruct d;[destruct seen as [i cond];lia|].
   exact(retainRoom _ _ _ _ ra (fun i hi=>proj1(proj1(same i hi)))). }
 split.
 - exact(seeFresh _ _ _ _ _ _ pw pa pb ra same seen hx).
 - exact(seeFresh _ _ _ _ _ _ pw pb pa rb (reverse _ _ _ _ _ _ same)(visibleBoth _ _ _ _ _ caps seen)hx).
Qed.

Lemma unseenStep w (a:State)x i (fit:a i<=S w):
 update true w a x i=S w <-> i<>x /\ a i=S w.
Proof.
 unfold update,fade. destruct(Nat.eq_dec i x);[lia|].
 destruct (Nat.eqb_spec(a i)(S w)),(true && (a x<=?w) && (a i<=?a x));lia.
Qed.

Lemma behind n w d a x (fa:fit n w a)(h:visible n w d(update true w a x)):
 w<d \/ visible n w(S d)a.
Proof.
 destruct h as [i [hi [live [old near]]]].
 destruct(Nat.eq_dec i x)as [->|ne].
 - unfold update in near. destruct(Nat.eq_dec x x);lia.
 - specialize(fa _ hi). pose proof(slow w a x i ne).
   pose proof(unseenStep w a x i fa).
   assert(a i<>S w)by lia.
   assert(0<a i).
   { unfold update,fade in live. destruct(Nat.eq_dec i x);[contradiction|].
     destruct(a i=?S w),(true && (a x<=?w) && (a i<=?a x));lia. }
   right. exists i. lia.
Qed.

Theorem nextView n w d a b x (fa:fit n w a)(fb:fit n w b)
 (view:matchView n w(S d)a b)(hx:x<n):
 matchView n w d(update true w a x)(update true w b x).
Proof.
 destruct view as [caps types']. split.
 - intros i hi. destruct(Nat.eq_dec i x)as [->|ne].
   + unfold update. destruct(Nat.eq_dec x x);congruence.
   + pose proof(caps i hi)as now0. pose proof(caps x hx)as here.
     pose proof(fa i hi)as u. pose proof(fb i hi)as v.
     destruct(le_dec(a i)d)as [early|late].
     * assert(same:b i=a i)by lia.
       destruct(lt_dec 0(a i)),(le_dec(a i)w).
       -- assert(vis:visible n w(S d)a)by(exists i;lia).
          specialize(types' vis x hx). specialize(fa x hx). specialize(fb x hx).
          assert(E:((a x<=?w)&&(a i<=?a x))=((b x<=?w)&&(a i<=?b x))).
          { apply Bool.eq_true_iff_eq. rewrite !andb_true_iff,!Nat.leb_le. lia. }
          unfold update,fade. cbn [andb]. rewrite same,E. reflexivity.
       -- unfold update,fade. rewrite same. destruct(Nat.eqb_spec(a i)(S w));[reflexivity|lia].
       -- unfold update,fade. rewrite same.
          destruct(Nat.eq_dec i x),(a i=?S w),(true&&(a x<=?w)&&(a i<=?a x)),
            (true&&(b x<=?w)&&(a i<=?b x));lia.
       -- lia.
     * pose proof(slow w a x i ne). pose proof(slow w b x i ne). lia.
 - intros obs i hi. rewrite(unseenStep _ _ _ _ (fa i hi)),(unseenStep _ _ _ _ (fb i hi)).
   destruct(behind _ _ _ _ _ fa obs)as [large|seen].
   + specialize(caps i hi). specialize(fa i hi). specialize(fb i hi). lia.
   + now rewrite(types' seen i hi).
Qed.

Theorem sufficient n w d a b (fa:fit n w a)(fb:fit n w b)(view:matchView n w d a b):
 agree n w true d a b.
Proof.
 revert a b fa fb view. induction d as [|d ih];intros a b fa fb view;[exact I|].
 intros x hx. pose proof(proj1 view x hx). split;[lia|]. intro go.
 apply ih;try now apply step_fit. now apply nextView.
Qed.
Theorem ranks n w d a b (pw:0<w)(pa:proper n w a)(pb:proper n w b)(ra:room n w a):
 agree n w true d a b<->matchView n w d a b.
Proof.
 split;[exact(necessary _ _ _ _ _ pw pa pb ra)|exact(sufficient _ _ _ _ _ (proj1 pa) (proj1 pb))].
Qed.

Theorem saturated n w d a b (pw:0<w)(closed:forall i,i<n->(0<a i<->0<b i))
 (ca:forall i,i<n->a i<=w)(cb:forall i,i<n->b i<=w):agree n w true d a b.
Proof.
 assert(unchanged:forall z:State,(forall i,i<n->z i<=w)->forall y,y<n->0<z y->
      forall i,i<n->((0<update true w z y i<->0<z i) /\ update true w z y i<=w)).
 { intros z c y hy go i hi. pose proof(c i hi). pose proof(c y hy).
   unfold update,fade. destruct(Nat.eq_dec i y)as [->|ne];[lia|].
   destruct(Nat.eqb_spec(z i)(S w)),(Nat.leb_spec0(z y)w),(Nat.leb_spec0(z i)(z y));
     cbn [andb];lia. }
 revert a b closed ca cb. induction d as [|d ih];intros a b closed ca cb;[exact I|].
 intros x hx. split;[exact(closed x hx)|]. intro go.
 pose proof(unchanged a ca x hx go)as l.
 pose proof(unchanged b cb x hx (proj1(closed x hx)go))as r.
 apply ih;intros j hj;specialize(l j hj);specialize(r j hj);specialize(closed j hj);tauto.
Qed.
