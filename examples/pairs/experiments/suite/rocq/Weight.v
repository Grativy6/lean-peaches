From Stdlib Require Import Arith Lia List Bool.
Require Import FirstOffer Offers Tally.
Import ListNotations.

Definition degree n L q:=sum n(mark L q).
Definition visit n L q x y:=
 existsb(fun z=>negb(z=?x)&&negb(z=?y)&&(step L(starts L x y)z=?q))(seq 0 n).
Definition pay n L q x y:=
 if Nat.eq_dec x y then 6*one (after L[x])q
 else if (starts L x y=?q)||(starts L y x=?q)then 3
 else if (starts L x y=?starts L y x)&&visit n L q x y then 1 else 0.
Definition load n L q:=6*one(start L)q+square n(pay n L q).
Definition diag (f:nat->nat)x y:=f x*one x y.
Definition times k (f:nat->nat->nat)x y:=k*f x y.
Definition cap n L q:=
 let f:=mark L q in let k:=degree n L q in
 if k=?1 then times 6(diag f)
 else if k=?2 then times 3(pair f)
 else if k=?3 then pair f else fun _ _=>0.

Lemma see n L q x y:visit n L q x y=true <->
 exists z,z<n /\ z<>x /\ z<>y /\ step L(starts L x y)z=q.
Proof.
 unfold visit. rewrite existsb_exists.
 split;intros [z h];exists z;rewrite in_seq,!andb_true_iff,!negb_true_iff,!Nat.eqb_neq,Nat.eqb_eq in *;intuition lia.
Qed.

Theorem origin n r L (ok:correct n r L):degree n L(start L)=0.
Proof.
 assert(p:forall i,i<n->mark L(start L)i=0).
 { intros i hi. pose proof(startView _ _ _ ok _ hi)as h. cbn [In]in h.
   pose proof(binary L (start L)i). lia. }
 unfold degree. rewrite(same _ _ _ p),constant. lia.
Qed.
Lemma oneView n L q x (v:matchList n L q[x]) (hx:x<n):
 degree n L q=1 /\ mark L q x=1.
Proof.
 assert(p:forall i,i<n->mark L q i=one x i).
 { intros i hi. specialize(v i hi). pose proof(binary L q i).
   cbn [In]in v. unfold one. destruct(Nat.eq_dec x i);lia. }
 unfold degree. split;[rewrite(same _ _ _ p);now apply unit|apply v;[lia|now left]].
Qed.
Lemma twoView n L q x y (v:matchList n L q[y;x])(hx:x<n)(hy:y<n)(ne:x<>y):
 degree n L q=2 /\ mark L q x=1 /\ mark L q y=1.
Proof.
 assert(p:forall i,i<n->mark L q i=one x i+one y i).
 { intros i hi. specialize(v i hi). pose proof(binary L q i).
   cbn [In]in v. unfold one. destruct(Nat.eq_dec x i),(Nat.eq_dec y i);lia. }
 split.
 - unfold degree. now rewrite(same _ _ _ p),add,(unit _ _ hx),(unit _ _ hy).
 - split;apply v;cbn;auto.
Qed.
Lemma threeView n L q x y z (v:matchList n L q[z;y;x])(hx:x<n)(hy:y<n)(hz:z<n)
 (ne:x<>y)(zx:z<>x)(zy:z<>y):
 degree n L q=3 /\ mark L q x=1 /\ mark L q y=1 /\ mark L q z=1.
Proof.
 assert(p:forall i,i<n->mark L q i=one x i+one y i+one z i).
 { intros i hi. specialize(v i hi). pose proof(binary L q i).
   cbn [In]in v. unfold one. destruct(Nat.eq_dec x i),(Nat.eq_dec y i),(Nat.eq_dec z i);lia. }
 split.
 - unfold degree. now rewrite(same _ _ _ p),!add,(unit _ _ hx),(unit _ _ hy),(unit _ _ hz).
 - repeat split;apply v;cbn;auto.
Qed.

Theorem compatible n r L q x y (ok:correct n r L)(hx:x<n)(hy:y<n):
 pay n L q x y<=cap n L q x y.
Proof.
 unfold pay. destruct(Nat.eq_dec x y)as [<-|ne].
 - unfold one. destruct(Nat.eq_dec (after L[x])q)as [<-|d];[|cbn;lia].
   destruct(oneView _ _ _ _(singleView _ _ _ _ ok hx)hx)as [u v].
   unfold cap,diag,times,one. rewrite u. cbn [Nat.eqb]. rewrite v.
   destruct(Nat.eq_dec x x);lia.
 - destruct((starts L x y=?q)||(starts L y x=?q))eqn:e.
   + rewrite orb_true_iff,!Nat.eqb_eq in e.
     destruct e as [<-|e].
     * destruct(twoView _ _ _ _ _ (pairView _ _ _ _ _ ok hx hy)hx hy ne)as [k [a b]].
       unfold cap,times,pair. rewrite k. cbn [Nat.eqb]. rewrite a,b. destruct(Nat.eq_dec x y);lia.
     * subst q. destruct(twoView _ _ _ _ _ (pairView _ _ _ _ _ ok hy hx)hy hx (not_eq_sym ne))as [k [b a]].
       unfold cap,times,pair. rewrite k. cbn [Nat.eqb]. rewrite a,b. destruct(Nat.eq_dec x y);lia.
   + destruct((starts L x y=?starts L y x)&&visit n L q x y)eqn:h;[|lia].
     rewrite andb_true_iff,Nat.eqb_eq,see in h. destruct h as [mer [z [hz [zx [zy eq]]]]]. subst q.
     destruct(threeView _ _ _ _ _ _ (triple _ _ _ _ _ _ ok hx hy hz zx zy mer)hx hy hz ne zx zy)
       as [k [a [b c]]].
     unfold cap,pair. rewrite k. cbn [Nat.eqb]. rewrite a,b. destruct(Nat.eq_dec x y);lia.
Qed.
Lemma diagWeight n f:square n(diag f)=sum n f.
Proof. apply same. intros i hi. unfold diag. rewrite mul,unit by assumption. lia. Qed.
Lemma scale n k f:square n(times k f)=k*square n f.
Proof.
 unfold square,times.
 rewrite <- (mul n k (fun i=>sum n(f i))). apply same. intros i hi. apply mul.
Qed.
Theorem capSize n L q:
 square n(cap n L q)=if (1<=?degree n L q)&&(degree n L q<=?3)then 6 else 0.
Proof.
 pose proof(pairs n (mark L q)(fun i _=>binary L q i))as p.
 fold(degree n L q)in p. unfold cap.
 destruct(Nat.eqb_spec (degree n L q)1)as [e|ne].
 - rewrite scale,diagWeight. fold(degree n L q). rewrite e. reflexivity.
 - destruct(Nat.eqb_spec (degree n L q)2)as [e|diff].
   + rewrite scale. rewrite e in p|-*. cbn [Nat.leb andb]. lia.
   + destruct(Nat.eqb_spec (degree n L q)3)as [e|no].
     * rewrite e in p|-*. cbn [Nat.leb andb]. lia.
     * unfold square. rewrite !constant.
       destruct(Nat.leb_spec0 1 (degree n L q)),(Nat.leb_spec0 (degree n L q)3);cbn [andb];lia.
Qed.
Theorem loadMax n r L (ok:correct n r L) q:
 load n L q<=6 /\ (4<=degree n L q->load n L q=0).
Proof.
 pose proof(sMono n (pay n L q)(cap n L q)(fun _ i _ j=>compatible _ _ _ _ _ _ ok i j))as u.
 rewrite capSize in u. unfold load,one.
 destruct(Nat.eq_dec(start L)q)as [<-|ne].
 - rewrite(origin _ _ _ ok)in u|-*. cbn [Nat.leb andb]in u. lia.
 - destruct(Nat.leb_spec0 1(degree n L q)),(Nat.leb_spec0 (degree n L q)3);
   cbn [andb]in u;lia.
Qed.
