From Stdlib Require Import Arith Lia Bool.
Require Import Bell Covers Runs Transport.

Definition Echo (R:Link) i j :=
 (forall u v,R u v -> (qty u i=1 <-> qty v j=1)) \/
 (forall u v,R u v -> (qty u i=1 <-> qty v j<>1)).
Lemma answer u i : bit u<2 -> phase u i<2 /\ (qty u i=1 <-> phase u i<>i mod 2).
Proof.
 intro U. unfold phase,qty. destruct (i <? cut u);
 par i;par (bit u+i+0);par (bit u+i+1);lia.
Qed.
Theorem mirror i j (R:Link) :
 (forall u v,R u v -> bit u<2 /\ bit v<2) ->
 ((forall u v,R u v -> phase u i=phase v j) \/
  (forall u v,R u v -> phase u i+phase v j=1)) -> Echo R i j.
Proof.
 intros B [K|K];destruct (Nat.eq_dec (i mod 2) (j mod 2));
   [left|right|right|left];
   intros u v Z; destruct (B _ _ Z) as [L H]; specialize (K _ _ Z);
   pose proof (answer u i L);pose proof (answer v j H);
   pose proof (Nat.mod_upper_bound i 2 ltac:(lia));
   pose proof (Nat.mod_upper_bound j 2 ltac:(lia));lia.
Qed.

Lemma split_at n p l b a f i r : Runs n p l b a f -> r<=l ->
 exists t,t<=r /\ forall j,j<r -> (a j<i <-> j<t).
Proof.
 intro H. induction r as [|r IH];intro Z.
 - exists 0. split;[auto|intros;lia].
 - destruct (lt_dec (a r) i).
   + exists (S r). split;[auto|]. intros j W.
     pose proof (sorted _ _ _ _ _ _ j r H ltac:(lia) Z);lia.
   + destruct (IH ltac:(lia)) as [t [V G]].
     exists t. split;[lia|]. intros j W. destruct (Nat.eq_dec j r);[subst;lia|apply G;lia].
Qed.
Definition embed (a:MapN) r u v := Legal r v /\ bit u=bit v /\ cut u=S (a (cut v-1)).

Theorem down_tests n p l b a f r : Runs n p l b a f -> 0<r -> r<=l ->
 Tests n r (embed a r).
Proof.
 intros H P Z i _. destruct (split_at n p l b a f i r H Z) as [t [D G]].
 assert (bits:forall u v,embed a r u v -> bit u<2 /\ bit v<2) by (unfold embed,Legal;intros;lia).
 destruct (lt_dec t r).
 - exists t. split;[auto|]. apply mirror;[exact bits|left].
   intros u v [[V L] [E X]]. specialize (G (cut v-1) ltac:(lia)).
   unfold phase. destruct (Nat.ltb_spec i (cut u)),(Nat.ltb_spec t (cut v));lia.
 - exists 0. split;[auto|]. apply mirror;[exact bits|right].
   intros u v [[V L] [E X]]. specialize (G (cut v-1) ltac:(lia)).
   unfold phase. destruct (Nat.ltb_spec i (cut u)),(Nat.ltb_spec 0 (cut v));lia.
Qed.

Lemma parity_amount c i j p :
 i mod 2 = (p+j) mod 2 ->
 (c+i) mod 2 = (p+(c+j) mod 2) mod 2.
Proof.
 intro H. par i;par (p+j);par (c+i);par (c+j);par (p+(c+j) mod 2);lia.
Qed.

Theorem down n p l b a f r : Runs n p l b a f -> 0<r -> r<=l ->
 Carries n r (live n p) (Legal r) (embed a r).
Proof.
 intros H P Z. split;[exact (down_tests _ _ _ _ _ _ _ H P Z)|]. split.
 - intros v V. destruct (proj1 H (cut v-1) ltac:(unfold Legal in V;lia)) as [[A Y] X].
   exists (mk (bit v) (S (a (cut v-1)))). unfold live,embed,Legal in *.
   cbn [bit cut]. replace (S (a (cut v-1))-1) with (a (cut v-1)) by lia. intuition lia.
 - intros u v x y [X [E T]] [Y [F U]] Eq.
   unfold Legal in X,Y. pose proof (color _ _ _ _ _ _ (cut x-1) H ltac:(lia)) as A.
   pose proof (color _ _ _ _ _ _ (cut y-1) H ltac:(lia)) as B.
   unfold repair in *. rewrite E,T,F,U in Eq.
   replace (bit x+S (a (cut x-1))-1) with (bit x+a (cut x-1)) in Eq by lia.
   replace (bit y+S (a (cut y-1))-1) with (bit y+a (cut y-1)) in Eq by lia.
   rewrite (parity_amount _ _ _ _ A),(parity_amount _ _ _ _ B) in Eq.
   replace (bit x+cut x-1) with (bit x+(cut x-1)) by lia.
   replace (bit y+cut y-1) with (bit y+(cut y-1)) by lia.
   set (a1:=(bit x+(cut x-1)) mod 2) in *. set (a2:=(bit y+(cut y-1)) mod 2) in *.
   assert (a1<2) by (unfold a1;apply Nat.mod_upper_bound;lia).
   assert (a2<2) by (unfold a2;apply Nat.mod_upper_bound;lia).
   par (b+a1);par (b+a2);lia.
Qed.
