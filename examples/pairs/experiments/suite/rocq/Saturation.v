From Stdlib Require Import Arith Lia List Bool.
Require Import FirstOffer Turns Reach Offers Tally Weight Ticket.
Import ListNotations.

Lemma outside n L q (small:degree n L q<n):exists i,i<n /\ mark L q i=0.
Proof.
 destruct(Ranks.search n(fun i=>mark L q i=0)(fun i=>Nat.eq_dec (mark L q i)0))as [yes|no];
   [exact yes|].
 assert(all:forall i,i<n->1<=mark L q i).
 { intros i hi. destruct(Nat.eq_dec(mark L q i)0);[exfalso;apply no;exists i;auto|lia]. }
 pose proof(mono _ _ _ all). rewrite constant in H. unfold degree in small. lia.
Qed.

Lemma large n L q x y z w (hx:x<n)(hy:y<n)(hz:z<n)(hw:w<n)
 (xy:x<>y)(xz:x<>z)(xw:x<>w)(yz:y<>z)(yw:y<>w)(zw:z<>w)
 (a:mark L q x=1)(b:mark L q y=1)(c:mark L q z=1)(e:mark L q w=1):
 4<=degree n L q.
Proof.
 assert(le:forall i,i<n->one x i+one y i+one z i+one w i<=mark L q i).
 { intros i _. unfold one. destruct(Nat.eq_dec x i),(Nat.eq_dec y i),(Nat.eq_dec z i),(Nat.eq_dec w i);
   subst;try congruence;lia. }
 pose proof(mono _ _ _ le)as u.
 rewrite !add,(unit _ _ hx),(unit _ _ hy),(unit _ _ hz),(unit _ _ hw)in u. exact u.
Qed.
Theorem allPaid n r L q x y (ok:correct n r L)(full:load n L q=6)
 (k:degree n L q=3)(hx:x<n)(hy:y<n)(ne:x<>y)(mx:mark L q x=1)(my:mark L q y=1):
 pay n L q x y=1.
Proof.
 assert(diff:start L<>q)by(intro eq;subst q;rewrite (origin _ _ _ ok) in k;lia).
 unfold load,one in full. destruct(Nat.eq_dec (start L)q);[contradiction|].
 assert(used:square n (pay n L q)=square n(cap n L q)).
 { rewrite capSize,k. cbn [Nat.leb andb]. lia. }
 rewrite(sPoint _ _ _ (fun i hi j hj=>compatible _ _ _ _ _ _ ok hi hj)used x hx y hy).
 unfold cap,pair. rewrite k. cbn [Nat.eqb]. rewrite mx,my. destruct(Nat.eq_dec x y);lia.
Qed.
Lemma remaining n r L q x y z (ok:correct n r L)(hx:x<n)(hy:y<n)
 (view:matchList n L q[z;y;x])(paid:pay n L q x y=1):led n r L q z.
Proof.
 unfold pay in paid. destruct(Nat.eq_dec x y);[lia|].
 destruct((starts L x y=?q)||(starts L y x=?q));[discriminate|].
 destruct((starts L x y=?starts L y x)&&visit n L q x y)eqn:h;[|discriminate].
 rewrite andb_true_iff,Nat.eqb_eq,see in h.
 destruct h as [mer [i [hi [ix [iy e]]]]].
 pose proof(triple _ _ _ _ _ _ ok hx hy hi ix iy mer)as rep. rewrite e in rep.
 assert(i=z).
 { pose proof(proj1(view i hi)(proj2(rep i hi)(or_introl eq_refl))).
   cbn [In]in H. intuition congruence. }
 subst i. pose proof(TwoTurns.valid_cons _ _ _ hi(TwoTurns.valid_cons _ _ _ hy(head_valid _ _ hx)))as v.
 exists [z;y;x]. split;[exact v|]. split.
 - split;[apply pair_safe|apply allowedNew;cbn;intuition congruence].
 - split;[reflexivity|]. split;[exact e|]. intros u hu. apply view;[now apply v|assumption].
Qed.
Lemma carry n r L q x w (ok:correct n r L)(witness:led n r L q x)(hw:w<n)
 (fresh:mark L q w=0):mark L(step L q w)x=1 /\ mark L(step L q w)w=1.
Proof.
 destruct witness as [t [v [g [head [e seen]]]]]. subst q.
 assert(go:live r t w).
 { apply allowedNew. intro bad. specialize(seen w bad). lia. }
 split;[exact(push _ _ _ _ _ _ ok v g hw go head)|].
 apply(proj2(canTell _ _ _ _ _ ok(TwoTurns.valid_cons _ _ _ hw v)(conj g go)hw(newest _ _ _))).
 now left.
Qed.

Theorem noJoin n m r L x y (ok:correct n r L)(fit:bounded n m L)(size:4<=n)
 (full:forall i,i<m->load n L i=6)(hx:x<n)(hy:y<n)(ne:x<>y):~joined L x y.
Proof.
 intro mer.
 destruct(twoView _ _ _ _ _ (pairView _ _ _ _ _ ok hx hy)hx hy ne)as [deg [mx my]].
 destruct(outside n L (starts L x y)ltac:(lia))as [z [hz out]].
 assert(zx:z<>x)by congruence. assert(zy:z<>y)by congruence.
 set(v:=step L (starts L x y)z).
 assert(bound:v<m)by exact(proj2 fit _ _ (pairFit _ _ _ _ _ fit hx hy) hz).
 assert(view:matchList n L v [z;y;x])by exact(triple _ _ _ _ _ _ ok hx hy hz zx zy mer).
 destruct(threeView _ _ _ _ _ _ view hx hy hz ne zx zy)as [k [u [t s]]].
 pose proof(remaining _ _ _ _ _ _ _ ok hx hy view
   (allPaid _ _ _ _ _ _ ok(full v bound)k hx hy ne u t))as endZ.
 assert(left:matchList n L v [x;z;y])by(intros i hi;rewrite(view i hi);cbn [In];tauto).
 assert(right:matchList n L v [y;x;z])by(intros i hi;rewrite(view i hi);cbn [In];tauto).
 pose proof(remaining _ _ _ _ _ _ _ ok hy hz left
   (allPaid _ _ _ _ _ _ ok(full v bound)k hy hz (not_eq_sym zy)t s))as endX.
 pose proof(remaining _ _ _ _ _ _ _ ok hz hx right
   (allPaid _ _ _ _ _ _ ok(full v bound)k hz hx zx s u))as endY.
 destruct(outside n L v ltac:(lia))as [w [hw no]].
 assert(xw:x<>w)by congruence. assert(yw:y<>w)by congruence. assert(zw:z<>w)by congruence.
 destruct(carry _ _ _ _ _ _ ok endX hw no)as [a next].
 pose proof(proj1(carry _ _ _ _ _ _ ok endY hw no))as b.
 pose proof(proj1(carry _ _ _ _ _ _ ok endZ hw no))as c.
 pose proof(large _ _ _ _ _ _ _ hx hy hz hw ne (not_eq_sym zx)xw(not_eq_sym zy)yw zw a b c next)as big.
 pose proof(proj2(loadMax _ _ _ ok _)big)as free.
 pose proof(full _ (proj2 fit _ _ bound hw))as spent. lia.
Qed.

Lemma bound n m r L (ok:correct n r L)(fit:bounded n m L):sum m(load n L)<=6*m.
Proof. rewrite <-(constant m 6). apply mono. intros i _. exact(proj1(loadMax _ _ _ ok i)). Qed.
Lemma paidUp n r L m (ok:correct n r L)(eq:sum m(load n L)=6*m):
 forall i,i<m->load n L i=6.
Proof.
 rewrite <-(constant m 6)in eq. refine(point _ _ _ _ eq).
 intros i _. exact(proj1(loadMax _ _ _ ok i)).
Qed.
Definition price n:=if n<=?4 then 2^n else 1+n*n.
Lemma arithmetic n m r L (ok:correct n r L)(fit:bounded n m L)(big:5<=n):
 6*(1+n*n)<=sum m(load n L).
Proof.
 pose proof(bill _ _ _ _ ok fit 6 ltac:(intros;lia)ltac:(lia)). nia.
Qed.
Theorem lower n m r L (ok:correct n r L)(fit:bounded n m L):price n<=m.
Proof.
 pose proof(bound _ _ _ _ ok fit)as total. unfold price. destruct(Nat.leb_spec0 n 4).
 - pose proof(bill _ _ _ _ ok fit (n+1) ltac:(intros;lia)ltac:(lia))as lo.
   assert(visits:n=0 \/ n=1 \/ n=2 \/ n=3 \/ n=4)by lia.
   destruct visits as [-> | [-> | [-> | [-> | ->]]]];cbn [Nat.pow];try lia.
   destruct(le_dec 16 m);[assumption|].
   assert(sat:forall i,i<m->load 4 L i=6)by(apply(paidUp 4 r L m ok);lia).
   pose proof(bill _ _ _ _ ok fit 6 ltac:(intros i hi j hj u h;
      exfalso;exact(noJoin _ _ _ _ _ _ ok fit ltac:(lia)sat hi hj u h))ltac:(lia)).
   lia.
 - pose proof(arithmetic _ _ _ _ ok fit ltac:(lia)). lia.
Qed.
Theorem optimal n r L (ok:correct n r L)(fit:bounded n (1+n*n) L)(big:5<=n):
 forall i,i<n->forall j,j<n->i<>j->~joined L i j.
Proof.
 assert(sat:forall i,i<1+n*n->load n L i=6).
 { apply(paidUp n r L _ ok). apply Nat.le_antisymm.
   - exact(bound _ _ _ _ ok fit).
   - exact(arithmetic _ _ _ _ ok fit big). }
 intros i hi j hj ne. exact(noJoin _ _ _ _ _ _ ok fit ltac:(lia)sat hi hj ne).
Qed.
