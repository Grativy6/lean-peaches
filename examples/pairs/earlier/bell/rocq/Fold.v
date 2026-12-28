From Stdlib Require Import Arith Lia Bool.
Require Import Bell Covers Runs Transport Embed.
Definition fold (f:MapN) r v :=
 if f (cut v-1)=?r then mk (1-bit v) 1 else mk (bit v) (S (f (cut v-1))).
Definition onto n p f r u v := live n p v /\ u=fold f r v.

Lemma location n p v : live n p v -> inPlay n p (cut v-1).
Proof. unfold live,Legal,inPlay;intros [[A B] E];split;[lia|assumption]. Qed.
Lemma bits n p f r u v : onto n p f r u v -> bit u<2 /\ bit v<2.
Proof.
 intros [[[A _] _] ->]. unfold fold. destruct (f (cut v-1)=?r);cbn [bit];lia.
Qed.
Lemma timing n p l b a f r v : Runs n p l b a f -> l<=r+1 -> live n p v ->
 f (cut v-1)<=r /\ forall j,j<l -> (a j<cut v <-> j<=f (cut v-1)).
Proof.
 intros [_ H] L V. destruct (H _ (location _ _ _ V)) as [B [_ A]].
 split;[lia|]. intros j J. specialize (A j J). unfold live,Legal in V;lia.
Qed.

Theorem up_tests n p l b a f r : Runs n p l b a f -> r<=l -> l<=r+1 -> 0<n ->
 Tests r n (onto n p f r).
Proof.
 intros H U V N i I.
 destruct (Nat.eq_dec i 0) as [Z|Z].
 - subst i. destruct (lt_dec r l) as [E|E].
   + exists (a r). split;[exact (proj1 (proj1 (proj1 H r E)))|].
     apply mirror;[apply bits|right].
     intros x c [M ->]. destruct (timing _ _ _ _ _ _ _ _ H V M) as [B T].
     specialize (T r E). unfold live,Legal in M. unfold phase,fold.
     destruct (Nat.eqb_spec (f (cut c-1)) r);cbn [bit cut];
       destruct (Nat.ltb_spec (a r) (cut c));
       repeat match goal with |- context [if ?z <? ?u then _ else _]=>destruct (Nat.ltb_spec z u) end;lia.
   + exists 0. split;[assumption|]. apply mirror;[apply bits|left].
     intros x c [M ->]. pose proof (proj1 (proj2 H _ (location _ _ _ M))).
     unfold live,Legal in M. unfold phase,fold.
     destruct (Nat.eqb_spec (f (cut c-1)) r);cbn [bit cut];
       repeat match goal with |- context [if ?z <? ?u then _ else _]=>destruct (Nat.ltb_spec z u) end;lia.
 - assert (J:i<l) by lia.
   exists (a i). split;[exact (proj1 (proj1 (proj1 H i J)))|].
   apply mirror;[apply bits|left].
   intros x c [M ->]. destruct (timing _ _ _ _ _ _ _ _ H V M) as [B T].
   specialize (T i J). unfold live,Legal in M. unfold phase,fold.
   destruct (Nat.eqb_spec (f (cut c-1)) r);cbn [bit cut];
     repeat match goal with |- context [if ?z <? ?u then _ else _]=>destruct (Nat.ltb_spec z u) end;lia.
Qed.

Lemma amount n p l b a f r v : Runs n p l b a f -> r mod 2=1 -> live n p v ->
 repair (fold f r v)=2*((bit v+(cut v-1)+b) mod 2).
Proof.
 intros H O V. pose proof (proj1 (proj2 (proj2 H _ (location _ _ _ V)))) as C.
 unfold live,Legal in V. unfold fold,repair.
 destruct (Nat.eqb_spec (f (cut v-1)) r);cbn [bit cut];
    par r;par (cut v-1);par (b+f (cut v-1));par (bit v+(cut v-1)+b);
    match goal with |- 2*(?u mod 2)=_=>par u end;lia.
Qed.

Theorem up n p l b a f : Runs n p l b a f -> 0<l -> 0<n ->
 Carries (turns l) n (Legal (turns l)) (live n p) (onto n p f (turns l)).
Proof.
 intros H V N. destruct (odd l V) as [O [U W]].
 split; [exact (up_tests _ _ _ _ _ _ _ H U W N)|]. split.
 - intros x X. exists (fold f (turns l) x). split;[|now split].
   pose proof (proj1 (timing _ _ _ _ _ _ _ _ H W X)). unfold live,Legal in *.
   unfold fold. destruct (Nat.eqb_spec (f (cut x-1)) (turns l));cbn [bit cut];par (turns l);lia.
 - intros a1 a2 x y [A ->] [B ->] E.
   rewrite (amount _ _ _ _ _ _ _ _ H O A),(amount _ _ _ _ _ _ _ _ H O B) in E.
   unfold live,Legal in A,B. unfold repair.
   par (bit x+(cut x-1)+b);par (bit y+(cut y-1)+b);
   par (bit x+cut x-1);par (bit y+cut y-1);lia.
Qed.

Theorem costs n p r q : Size n p r -> (exists i,inPlay n p i) ->
 (adaptive n (live n p) q <-> 2*r<=2^q) /\ (fixed n (live n p) q <-> r<=q).
Proof.
 intros [l [b [a [f [H ->]]]]] [i M]. pose proof (proj1 (proj2 H i M)).
 assert (Z:0<l) by lia. destruct (odd _ Z) as [O [I _]].
 pose proof (up _ _ _ _ _ _ H Z ltac:(unfold inPlay in M;lia)) as U.
 pose proof (down _ _ _ _ _ _ (turns l) H ltac:(par (turns l);lia) I) as D.
 rewrite <-(adaptive_iff _ O),<-(full_fixed _ O).
 split;split;[apply (move _ _ _ _ _ q D)|apply (move _ _ _ _ _ q U)|
              apply (list_move _ _ _ _ _ q D)|apply (list_move _ _ _ _ _ q U)].
Qed.
Theorem unique n p r s : Size n p r -> Size n p s -> (exists i,inPlay n p i) -> r=s.
Proof.
 intros X Y E.
 pose proof (proj1 (proj2 (costs _ _ _ r Y E)) (proj2 (proj2 (costs _ _ _ r X E)) (Nat.le_refl r))).
 pose proof (proj1 (proj2 (costs _ _ _ s X E)) (proj2 (proj2 (costs _ _ _ s Y E)) (Nat.le_refl s))).
 lia.
Qed.
