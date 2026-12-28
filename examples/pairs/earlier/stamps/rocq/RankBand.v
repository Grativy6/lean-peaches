From Stdlib Require Import Arith Bool Lia.
Require Import StrictOrder.
Definition before {n}(a b:Order n):=forall i,i<n->rank a i<=rank b i.
Definition inside {n}(a b r:Order n):=before a r /\ before r b.
Definition allowed {n}(a b:Order n)k:=exists r,inside a b r /\ Possible r k.
Definition band {n}(a b:Order n)k:=
 k<=n /\ forall i,i<n->i+1<=rank b i+k /\ rank a i+k<=n+i.

Definition mix {n}(a b:Order n)(h:before a b)(k:nat):Order n.
Proof.
 refine({|rank:=fun i=>if i<?k then rank a i else rank b i|}).
 - intros i hi;destruct(i<?k);now apply bound.
 - intros i j le hi. pose proof(sorted a i j le hi).
   pose proof(sorted b i j le hi);specialize(h j hi).
   destruct(Nat.ltb_spec i k),(Nat.ltb_spec j k);lia.
Defined.

Theorem between n(a b:Order n)(h:before a b)k:inside a b(mix a b h k).
Proof. split;intros i hi;pose proof(h i hi);cbn[mix rank];destruct(i<?k);lia. Qed.
Lemma moveBounds n(a b r:Order n)k(box:inside a b r)(ok:Possible r k):band a b k.
Proof.
 apply possible_iff,pointwise in ok. destruct ok as[cap localBound].
 split;[exact cap|]. intros i hi.
 specialize(localBound i hi). destruct box as[p q]. specialize(p i hi);specialize(q i hi);lia.
Qed.

Lemma fitsMix n(a b:Order n)k(h:before a b)(ok:band a b k):Fits(mix a b h k)k.
Proof.
 apply pointwise;destruct ok as[p q]. split;[assumption|].
 intros i hi;specialize(q i hi);pose proof(bound b i hi).
 cbn[mix rank];destruct(Nat.ltb_spec i k);lia.
Qed.

Theorem build n(a b:Order n)k(h:before a b)(ok:band a b k):
 let r:=mix a b h k in
 inside a b r /\ Matching n(shift n k) /\ score r(shift n k)=k /\
 forall i,i<n->(rank r i<=shift n k i<->i<k).
Proof.
 pose proof(fitsMix _ _ _ _ h ok)as good.
 destruct(shift_witness _ _ _ good)as[p q].
 pose proof(proj2(sufficient _ _ _ good)).
 split;[apply between|auto].
Qed.

Theorem criterion n(a b:Order n)(h:before a b)k:allowed a b k<->band a b k.
Proof.
 split.
 - intros[r[l u]];exact(moveBounds _ _ _ _ _ l u).
 - intro yes;exists(mix a b h k);split;[apply between|].
   apply possible_iff;now apply fitsMix.
Qed.

(* Instead of constructing peaks, compare the same matching on the two extremes. *)
Theorem monotone n(a b:Order n)f(h:before a b):score b f<=score a f.
Proof.
 assert(sum:forall k,k<=n->
   total k(fun i=>bit(rank b i<=?f i))<=total k(fun i=>bit(rank a i<=?f i))).
 { intro k;induction k as[|k ih];[intros;apply Nat.le_refl|].
   intro lk;specialize(ih ltac:(lia));specialize(h k ltac:(lia)).
   cbn[total];unfold bit in *.
   destruct(Nat.leb_spec(rank b k)(f k)),(Nat.leb_spec(rank a k)(f k));lia. }
 apply sum;lia.
Qed.
Theorem endpoints n(a b:Order n)(h:before a b)k:
 allowed a b k <-> (exists p,Possible b p /\ p<=k) /\ (exists q,Possible a q /\ k<=q).
Proof.
 split.
 - intros[r[[l u][f[perm <-]]]]. split.
   + exists(score b f). split;[exists f;auto|now apply monotone].
   + exists(score a f). split;[exists f;auto|now apply monotone].
 - intros[[p[left le]][q[right ge]]].
   apply possible_iff,pointwise in left. apply possible_iff,pointwise in right.
   destruct left as[_ l],right as[cap r].
   apply(criterion _ _ _ h k). split;[lia|].
   intros i hi;specialize(l i hi);specialize(r i hi);lia.
Qed.
Theorem interval n(a b:Order n)p q k(h:before a b)
 (lo:allowed a b p)(hi:allowed a b q)(le:p<=k)(ge:k<=q):allowed a b k.
Proof.
 apply(endpoints _ _ _ h p)in lo as[[z[l x]]_].
 apply(endpoints _ _ _ h q)in hi as[_[w[r y]]].
 apply(endpoints _ _ _ h k);split;[exists z|exists w];split;try assumption;lia.
Qed.
