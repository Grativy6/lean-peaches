From Stdlib Require Import Arith Lia Bool.
Fixpoint sum (n:nat)(f:nat->nat) := match n with
 | 0=>0 | S i=>sum i f+f i end.
Definition square n (f:nat->nat->nat):=sum n(fun i=>sum n(f i)).
Definition one i x:=if Nat.eq_dec i x then 1 else 0.

Lemma mono n f g (p:forall i,i<n->f i<=g i):sum n f<=sum n g.
Proof.
 induction n as [|n ih];[reflexivity|].
 specialize(ih ltac:(intros i hi;apply p;lia)).
 specialize(p n ltac:(lia)). cbn [sum]. lia.
Qed.
Lemma same n f g (p:forall i,i<n->f i=g i):sum n f=sum n g.
Proof.
 apply Nat.le_antisymm;apply mono;intros i hi;rewrite (p i hi);reflexivity.
Qed.
Lemma point n f g (p:forall i,i<n->f i<=g i)(equal:sum n f=sum n g)
 i (hi:i<n):f i=g i.
Proof.
 induction n as [|n ih];[lia|]. cbn [sum]in equal.
 assert(old:forall j,j<n->f j<=g j)by(intros j hj;apply p;lia).
 pose proof(mono _ _ _ old). specialize(p n ltac:(lia)).
 destruct(Nat.eq_dec i n);[subst;lia|apply ih;auto;lia].
Qed.
Lemma add n f g:sum n(fun i=>f i+g i)=sum n f+sum n g.
Proof. induction n;cbn;lia. Qed.
Lemma mul n k f:sum n(fun i=>k*f i)=k*sum n f.
Proof. induction n;cbn;nia. Qed.
Lemma constant n k:sum n(fun _=>k)=k*n.
Proof. induction n;cbn;lia. Qed.
Lemma unit n i (hi:i<n):sum n(one i)=1.
Proof.
 assert(general:forall r,sum r(one i)=if i<?r then 1 else 0).
 { induction r as [|r ih];[destruct(Nat.ltb_spec0 i 0);[lia|reflexivity]|].
   cbn [sum]. rewrite ih. unfold one.
   destruct(Nat.ltb_spec0 i r),(Nat.ltb_spec0 i(S r)),(Nat.eq_dec i r);lia. }
 rewrite general. destruct(Nat.ltb_spec0 i n);lia.
Qed.
Lemma commute n m a:sum m(fun q=>sum n(a q))=sum n(fun i=>sum m(fun q=>a q i)).
Proof.
 induction m as [|m ih].
 - cbn [sum]. rewrite constant. lia.
 - cbn [sum]. rewrite ih,add. reflexivity.
Qed.
Lemma transfer n m a:sum m(fun q=>square n(a q))=square n(fun i j=>sum m(fun q=>a q i j)).
Proof. unfold square. rewrite commute. apply same. intros i _. apply commute. Qed.
Lemma sMono n a b (p:forall i,i<n->forall j,j<n->a i j<=b i j):square n a<=square n b.
Proof. apply mono. intros i hi. apply mono. now apply p. Qed.
Lemma sPoint n a b (p:forall i,i<n->forall j,j<n->a i j<=b i j)
 (e:square n a=square n b):
 forall i,i<n->forall j,j<n->a i j=b i j.
Proof.
 intros i hi. apply point;[now apply p|].
 exact(point n (fun i=>sum n(a i))(fun i=>sum n(b i))
    (fun i hi=>mono _ _ _ (p i hi)) e i hi).
Qed.
Definition pair (f:nat->nat) i j:=if Nat.eq_dec i j then 0 else f i*f j.
Lemma pairs n f (binary:forall i,i<n->f i<=1):
 square n(pair f)+sum n f=sum n f*sum n f.
Proof.
 assert(row:forall i,i<n->sum n(pair f i)+f i=f i*sum n f).
 { intros i hi.
   assert(e:sum n(fun j=>pair f i j+f i*one i j)=sum n(fun j=>f i*f j)).
   { apply same. intros j hj. unfold pair,one. specialize(binary _ hi).
     destruct(Nat.eq_dec i j);[subst;nia|nia]. }
   rewrite add,!mul,(unit _ i hi)in e. lia. }
 pose proof(same _ _ _ row)as e. rewrite add in e.
 assert(v:sum n(fun i=>f i*sum n f)=sum n f*sum n f).
 { rewrite <- (mul n (sum n f) f). apply same. intros. apply Nat.mul_comm. }
 exact(eq_trans e v).
Qed.
Lemma offCost n k:square n(fun i j=>if Nat.eq_dec i j then 6 else k)=6*n+k*(n*(n-1)).
Proof.
 assert(row:forall i,i<n->sum n(fun j=>if Nat.eq_dec i j then 6 else k)=6+k*(n-1)).
 { intros i hi.
   assert(aux:sum n(fun j=>(if Nat.eq_dec i j then 6 else k)+k*one i j)=
     sum n(fun j=>k+6*one i j)).
   { apply same. intros j hj. unfold one. destruct(Nat.eq_dec i j);lia. }
   rewrite !add,!mul,(unit _ i hi),constant in aux. nia. }
 unfold square. rewrite(same _ _ _ row),constant. nia.
Qed.
