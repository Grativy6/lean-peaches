From Stdlib Require Import Arith Bool Lia List PeanoNat Setoid.
Require Import Counted CountSteps CountPrice.

Definition triple e x a b c := picks e A x a /\ picks e B x b /\ picks e C x c.
Definition allHere e x := available e A x /\ available e B x /\ available e C x.
Definition interior e t := 2^e<nearEnd e t /\ nearEnd e t<2*2^e /\ nearEnd e t mod 8=1.

Lemma all_near e t : t<=top e -> forall i,
  available e i t <-> nearEnd e t<>CutMenus.lo (2^e) i.
Proof.
 intros h i. unfold top in h. rewrite actual. unfold CutMenus.sees,CutMenus.out.
 pose proof (Nat.pow_nonzero 2 e ltac:(lia)).
 destruct i; unfold CutMenus.lo,CutMenus.hi,nearEnd,top;lia.
Qed.

Lemma at_least e t : 2<=e -> t<=top e ->
  (allHere e t /\ wins e t 0 <-> interior e t).
Proof.
 intros he hi. destruct (four_divides e he).
 unfold allHere,interior. rewrite !(all_near _ _ hi), (exact_price _ _ he hi).
 unfold CutMenus.lo. lia.
Qed.

Lemma price e r : 2<=e -> ((exists t,t<=top e /\ wins e t r) <-> 2*r<e).
Proof.
 intro he. split.
 - intros [t [le g]]. apply (exact_price e t he le) in g. lia.
 - intro ok. exists (2*2^e). split; [unfold top;lia|].
   apply low; [assumption|lia|left;auto].
Qed.

Definition prime p := 2<=p /\ forall d,2<=d -> d<p -> p mod d<>0.
Lemma prime_total e t r : 2<=e -> t<=top e -> prime t ->
  (wins e t r <-> (t=2*2^e+1 /\ 2*r<e) \/ (r=0 /\ 2^e<t /\ t<2*2^e /\ t mod 8=1)).
Proof.
 intros he hi [p proper]. destruct (four_divides e he).
 assert (par:t=2 \/ t mod 2=1).
 { parts t 2. specialize (proper 2 ltac:(lia)). lia. }
 rewrite (exact_price e t he hi). unfold nearEnd,top. parts t 8. parts t 2.
 destruct (le_dec t (4*2^e+1-t)).
 - rewrite Nat.min_l by lia. lia.
 - rewrite Nat.min_r by lia. parts (4*2^e+1-t) 8. lia.
Qed.

Lemma unique e i t a b : picks e i t a -> picks e i t b -> a=b.
Proof.
 destruct (le_dec t (2*2^e)) as [l|l].
 - rewrite !(lower_read e t l). intros [_ p] [_ q]. congruence.
 - destruct (le_dec t (top e)) as [h|h].
   + assert (r:top e-t <= 2*2^e) by (unfold top in *;lia).
     pose proof (upper_read e (top e-t) r i) as u.
     replace (top e-(top e-t)) with t in u by lia.
     rewrite !u. intros [_ p] [_ q]. congruence.
   + intro p. assert (q:available e i t) by (exists a;exact p).
     apply actual in q. unfold CutMenus.sees in q. unfold top in h. lia.
Qed.

Lemma pivot e : 2<=e -> picks e A (2*2^e+1) (e+1) /\ picks e B (2*2^e+1) 1 /\
                                  ~available e C (2*2^e+1).
Proof.
 intro he. destruct (four_divides e he) as [dvd lo].
 pose proof (upper_read e (2*2^e) (le_n _)) as u.
 replace (top e-2*2^e) with (2*2^e+1) in u by (unfold top;lia).
 unfold available. rewrite !u. setoid_rewrite u.
 unfold CutMenus.lo,source.
 assert (off:offset (2*2^e)=2*2^e).
 { unfold offset. parts (2^e) 4. parts (2*2^e) 4. destruct (Nat.eqb_spec (2*2^e mod 4) 0);lia. }
 rewrite off,(proj2 (Nat.ltb_lt (2^e) (2*2^e)) ltac:(lia)).
 replace (2*2^e) with (2^S e) by (rewrite Nat.pow_succ_r';lia).
 rewrite power,before by lia. rewrite Nat.pow_succ_r'. split; [lia|]. split;[lia|intros [k [p _]];contradiction].
Qed.

Lemma first e : 2<=e -> triple e (2^e+1) e 1 2.
Proof.
 intro he. destruct (four_divides e he) as [dvd lo].
 assert (h:2^e+1<=2*2^e) by lia.
 unfold triple. rewrite !(lower_read e (2^e+1) h). unfold source,CutMenus.lo.
 parts (2^e) 4. parts (2^e+1) 4.
 assert (q:(2^e+1) mod 4=1) by lia.
 unfold offset. rewrite q,(proj2 (Nat.ltb_lt (2^e) (2^e+1)) ltac:(lia)).
 change ((2^e+1<>1 /\ e=ones (e+2) (2^e+1-2)) /\
         (2^e+1<>2^e /\ 1=ones (e+2) (2^e+1-1)) /\
         (2^e+1<>2*2^e /\ 2=ones (e+2) (2^e+1))).
 replace (e+2) with (S (e+1)) by lia. rewrite (end_one _ _ q).
 replace (2^e+1-2) with (2^e-1) by lia. replace (2^e+1-1) with (2^e) by lia.
 rewrite power,before by lia. lia.
Qed.
