From Stdlib Require Import Arith Lia Bool.

(* Rank i counts the explanations strictly before penalty i. *)
Record Order (n:nat):={
  rank:nat->nat;
  bound:forall i,i<n->rank i<=n;
  sorted:forall i j,i<=j->j<n->rank i<=rank j
}.
Arguments rank {n} _ _.
Arguments bound {n} _ _ _.
Arguments sorted {n} _ _ _ _ _.

Definition Cut {n}(t:Order n)p e:=
 p<=n /\ e<=n /\ (forall i,i<p->rank t i<=e) /\
 (forall i,p<=i->i<n->e<=rank t i).
Definition Fits {n}(t:Order n)k:=
 forall p e,Cut t p e->p<=e+k /\ e+k<=p+n.
Fixpoint total n (f:nat->nat):nat:=
 match n with 0=>0 | S j=>total j f+f j end.
Definition bit(b:bool):=if b then 1 else 0.
Definition below n (f:nat->nat)b:=total n(fun i=>bit(f i<?b)).
Definition Matching n(f:nat->nat):=
 (forall i,i<n->f i<n) /\ (forall j,j<n->total n(fun i=>bit(f i=?j))=1).
Definition score {n}(t:Order n)f:=total n(fun i=>bit(rank t i<=?f i)).
Definition Possible {n}(t:Order n)k:=exists f,Matching n f /\ score t f=k.
Definition shift n k i:=if i<?k then n-k+i else i-k.

Lemma prefix n b: total n(fun i=>bit(i<?b))=Nat.min n b.
Proof.
 induction n as[|j ih];[reflexivity|].
 cbn[total]. unfold bit in *.
 destruct(Nat.ltb_spec j b);lia.
Qed.
Lemma onset n f b:below n f b+total n(fun i=>bit(f i=?b))=below n f(S b).
Proof.
 unfold below;induction n as[|j ih];[reflexivity|].
 cbn[total]. unfold bit in *.
 destruct(Nat.ltb_spec(f j)b),(Nat.eqb_spec(f j)b),(Nat.ltb_spec(f j)(S b));lia.
Qed.
Lemma buckets n f:Matching n f<->
 (forall i,i<n->f i<n) /\ (forall j,j<=n->below n f j=j).
Proof.
 split;intros[inside counts];split;try assumption.
 - intros b hb. induction b as[|b ih].
   + unfold below. clear hb inside counts.
     induction n as[|n ih];[reflexivity|]. cbn[total];rewrite ih;reflexivity.
   + rewrite <-(onset n f b),ih,counts;lia.
 - intros j hj. pose proof(onset n f j).
   specialize(counts j ltac:(lia))as a. specialize(counts (S j)ltac:(lia));lia.
Qed.

(* Count one inequality at each position and sum over the whole word. *)
Lemma cutsCount n(t:Order n)f p e (c:Cut t p e)i(upper:i<=n):
 let a:=total i(fun j=>bit(j<?p)) in
 let b:=below i f e in
 let k:=total i(fun j=>bit(rank t j<=?f j)) in
 a<=b+k /\ b+k<=a+i.
Proof.
 destruct c as[lp[le[l r]]].
 cbv zeta. unfold below. induction i as[|i ih];[cbn;lia|].
 specialize(ih ltac:(lia)). cbn[total].
 unfold bit in *.
 destruct(Nat.ltb_spec i p)as[lo|hi];
   [specialize(l i lo)|specialize(r i hi ltac:(lia))];
   destruct(Nat.ltb_spec(f i)e),(Nat.leb_spec(rank t i)(f i));lia.
Qed.
Theorem necessary n(t:Order n)f (ok:Matching n f):Fits t(score t f).
Proof.
 intros p e c. pose proof(cutsCount n t f p e c n(Nat.le_refl n))as h.
 cbv zeta in h. apply buckets in ok as[_ hist].
 destruct c as[lp[le _]]. rewrite prefix,hist in h by lia. unfold score;lia.
Qed.

Lemma rotateCount n k b i (le:k<=n)(cap:b<=n)(lim:i<=n):
 below i(shift n k)b+total i(fun j=>bit(j<?k))=
 total i(fun j=>bit(j<?b-(n-k)))+total i(fun j=>bit(j<?b+k)).
Proof.
 unfold below. induction i as[|i ih];[reflexivity|].
 specialize(ih ltac:(lia)).
 cbn[total];unfold bit,shift in *.
 destruct(Nat.ltb_spec i k)as[l|r].
 - destruct(Nat.ltb_spec(n-k+i)b),(Nat.ltb_spec i(b-(n-k))),(Nat.ltb_spec i(b+k));lia.
 - destruct(Nat.ltb_spec(i-k)b),(Nat.ltb_spec i(b-(n-k))),(Nat.ltb_spec i(b+k));lia.
Qed.
Theorem shift_matching n k (le:k<=n):Matching n(shift n k).
Proof.
 apply buckets;split.
 - intros i li;unfold shift;destruct(Nat.ltb_spec i k);lia.
 - intros b cap;pose proof(rotateCount _ _ _ n le cap (Nat.le_refl n))as h.
   rewrite !prefix in h;lia.
Qed.

Definition Local {n}(t:Order n)k:=
 k<=n /\ forall i,i<n->i+1<=rank t i+k /\ rank t i+k<=n+i.
Theorem pointwise n(t:Order n)k:Fits t k<->Local t k.
Proof.
 split.
 - intro fit.
   assert(h:Cut t 0 0)by(unfold Cut;repeat split;intros;lia).
   pose proof(fit _ _ h). split;[lia|].
   intros i hi.
   assert(left:Cut t i(rank t i)).
   { unfold Cut. split;[lia|split;[now apply bound|]].
     split;intros;apply sorted;lia. }
   assert(right:Cut t(S i)(rank t i)).
   { unfold Cut. split;[lia|split;[now apply bound|]].
     split;intros;apply sorted;lia. }
   pose proof(fit _ _ left);pose proof(fit _ _ right);lia.
 - intros[lim h] p e [lp[le[l r]]]. split.
   + destruct p as[|i];[lia|]. specialize(l i ltac:(lia));specialize(h i ltac:(lia));lia.
   + destruct(Nat.lt_ge_cases p n)as[hi|lo];[|lia].
     specialize(r p(Nat.le_refl p)hi);specialize(h p hi);lia.
Qed.

Theorem shift_witness n(t:Order n)k (ok:Fits t k):
 Matching n(shift n k) /\ forall i,i<n->(rank t i<=shift n k i<->i<k).
Proof.
 apply pointwise in ok as[le h]. split;[now apply shift_matching|].
 intros i hi;specialize(h i hi). unfold shift;destruct(Nat.ltb_spec i k);lia.
Qed.

Theorem sufficient n(t:Order n)k(ok:Fits t k):
 Matching n(shift n k) /\ score t(shift n k)=k.
Proof.
 destruct(shift_witness _ _ _ ok)as[perm eq]. split;[assumption|].
 apply pointwise in ok as[le _]. unfold score.
 assert(count:forall j,j<=n->total j(fun i=>bit(rank t i<=?shift n k i))=
      total j(fun i=>bit(i<?k))).
 { intro j;induction j as[|i ih];[reflexivity|]. intro li.
   cbn[total]. rewrite ih by lia. f_equal.
   specialize(eq i ltac:(lia)). unfold bit.
   destruct(Nat.leb_spec(rank t i)(shift n k i)),(Nat.ltb_spec i k);lia. }
 rewrite count,prefix by lia;lia.
Qed.
Theorem possible_iff n(t:Order n)k:Possible t k<->Fits t k.
Proof.
 split.
 - intros[f[p <-]];now apply necessary.
 - intro ok;exists(shift n k);now apply sufficient.
Qed.
