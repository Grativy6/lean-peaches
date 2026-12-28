From Stdlib Require Import Arith Lia List Permutation.
Import ListNotations.

(* Finite-domain functions use natural indices and explicit bounds. *)
Definition Fits N K (label:nat->nat):=forall i,i<N->label i<K.
Definition CanDecode N g K:=
 exists (label:nat->nat) (read:nat->nat->nat),Fits N K label /\
 forall i,i<N->read(i/g)(label i)=i.

Lemma fresh {A:Type} (f:nat->A) (n:nat)
 (inj:forall i j,i<n->j<n->f i=f j->i=j) :
 NoDup(map f(seq 0 n)).
Proof.
 assert(go:forall xs,NoDup xs->(forall i,In i xs->i<n)->NoDup(map f xs)).
 { intros xs unique. induction unique as[|x xs outside tail ih];intro ok.
   - constructor.
   - cbn[map]. constructor.
     + intro h;apply in_map_iff in h as [y[e seen]].
       assert(y=x)by(apply inj;[apply ok;now right|apply ok;now left|exact e]).
       subst;contradiction.
     + apply ih;intros i inside;apply ok;now right. }
 apply go;[apply seq_NoDup|intros i h;apply in_seq in h;lia].
Qed.

Lemma capacity n K f (range:Fits n K f)
 (inj:forall i j,i<n->j<n->f i=f j->i=j): n<=K.
Proof.
 assert(sub:incl(map f(seq 0 n))(seq 0 K)).
 { intros b hit. apply in_map_iff in hit as[i[<- h]].
   apply in_seq in h;apply in_seq;specialize(range i ltac:(lia));lia. }
 pose proof(NoDup_incl_length (fresh _ _ inj)sub)as h.
 rewrite length_map,!length_seq in h;lia.
Qed.

Theorem labels_iff N g K(pos:0<g):CanDecode N g K<->Nat.min N g<=K.
Proof.
 split.
 - intros[label[read[range ok]]].
   apply(capacity (Nat.min N g)K label).
   + intros i h;apply range;lia.
   + intros i j hi hj e.
     pose proof(ok i ltac:(lia))as p;pose proof(ok j ltac:(lia))as q.
     rewrite(Nat.div_small i g ltac:(lia)),e in p.
     rewrite(Nat.div_small j g ltac:(lia))in q. congruence.
 - intro h. exists(fun i=>i mod g),(fun bin b=>g*bin+b). split.
   + intros i hi. pose proof(Nat.mod_upper_bound i g ltac:(lia)).
     pose proof(Nat.div_mod i g ltac:(lia));nia.
   + intros i hi;symmetry;apply Nat.div_mod;lia.
Qed.
Theorem bits_iff N g b(pos:0<g):CanDecode N g (2^b)<->Nat.min N g<=2^b.
Proof. apply labels_iff;exact pos. Qed.

Definition reading N t i:=(i+t)/N.
Definition record N times i:=map(fun t=>reading N t i)times.
Definition Identifies N times:=
 forall i j,i<N->j<N->record N times i=record N times j->i=j.
Definition Phases N times:=forall r,0<r->r<N->exists t,In t times /\ t mod N=r.

Lemma record_same N ts i j:record N ts i=record N ts j<->
 forall t,In t ts->reading N t i=reading N t j.
Proof.
 unfold record;split.
 - induction ts as[|a ts ih];[intros _ t h;contradiction|].
   cbn[map]. intro h;injection h;intros tail head t [<-|ht];[exact head|exact(ih tail t ht)].
 - intro ok;apply map_ext_in;exact ok.
Qed.

Lemma splitAt N i t (hi:i<N):
 (i+t mod N<N /\ reading N t i=t/N) \/
 (N<=i+t mod N /\ reading N t i=t/N+1).
Proof.
 pose proof(Nat.div_mod t N ltac:(lia)).
 pose proof(Nat.mod_upper_bound t N ltac:(lia)).
 unfold reading;destruct(Nat.lt_ge_cases (i+t mod N)N)as[lt|ge].
 - left;split;[assumption|]. symmetry;apply(Nat.div_unique _ _ _ (i+t mod N));lia.
 - right;split;[assumption|]. symmetry;apply(Nat.div_unique _ _ _ (i+t mod N-N));nia.
Qed.
Theorem cut N i j t (hi:i<N)(hj:j<N)(le:i<=j):
 reading N t i<>reading N t j <-> i+t mod N<N /\ N<=j+t mod N.
Proof. destruct(splitAt _ _ t hi), (splitAt _ _ t hj);lia. Qed.

Lemma phaseHit N ts (good:Phases N ts) i j(lt:i<j)(hj:j<N):
 record N ts i<>record N ts j.
Proof.
 destruct(good(N-j)ltac:(lia)ltac:(lia))as[t[hit v]].
 intro e. pose proof(proj1(record_same _ _ _ _)e)as eq.
 exact(proj2(cut N i j t ltac:(lia)hj ltac:(lia))ltac:(lia)(eq _ hit)).
Qed.
Theorem schedule_iff N ts:Identifies N ts<->Phases N ts.
Proof.
 split.
 - intros inj r pos cap.
   assert(found:(exists t,In t ts /\ t mod N=r) \/
            (forall t,In t ts->t mod N<>r)).
   { clear inj. induction ts as[|a ts ih];[right;intros t h;contradiction|].
     destruct(Nat.eq_dec (a mod N)r)as[eq|ne].
     - left;exists a;split;[now left|exact eq].
     - destruct ih as[[t[h e]]|no].
       + left;exists t;split;[now right|exact e].
       + right;intros t [<-|h];[assumption|now apply no]. }
   destruct found as[yes|no];[exact yes|].
   assert(same:record N ts(N-r-1)=record N ts(N-r)).
   { apply record_same;intros t h. specialize(no _ h).
     destruct(splitAt N(N-r-1)t ltac:(lia)),(splitAt N(N-r)t ltac:(lia));lia. }
   specialize(inj (N-r-1)(N-r) ltac:(lia)ltac:(lia)same);lia.
 - intros good i j hi hj eq.
   destruct(Nat.lt_trichotomy i j)as[l|[e|l]];[|exact e|].
   + contradiction(phaseHit _ _ good i j l hj eq).
   + contradiction(phaseHit _ _ good j i l hi(eq_sym eq)).
Qed.
