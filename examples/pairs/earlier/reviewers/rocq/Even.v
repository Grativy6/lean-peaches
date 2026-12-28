From Stdlib Require Import Arith Bool Lia List.
Require Import Normalize Crossings Shapes Price Receipts.
Import ListNotations.
Definition partner n (s:Stock):=
 forall i,i<n -> forall x,s i x=true -> exists j,j<n /\ i<>j /\ s j (negb x)=true.
Definition detour i j x : Bits :=fun k=>if (i<?k) && (k<=?j) then negb x else x.
Lemma two_steps n (s:Stock) i j x :
 i<j -> j<n -> s i x=true -> s j (negb x)=true ->
 Walk n false s (detour i j x) /\ detour i j x i=x /\ detour i j x (S i)=negb x /\
 detour i j x j=negb x /\ detour i j x (S j)=x.
Proof.
 intros L R A B. unfold detour. split.
 - split.
   + rewrite (proj2 (Nat.leb_gt n j) R),andb_false_r,(proj2 (Nat.ltb_ge i 0) ltac:(lia)).
     cbn. now rewrite xorb_false_r.
   + intros k K. unfold lets.
     destruct (Nat.ltb_spec i (S k)),(Nat.leb_spec (S k) j),
              (Nat.ltb_spec i k),(Nat.leb_spec k j);cbn;auto;try lia;
       right;first [replace k with j by lia|replace k with i by lia];auto.
 - rewrite Nat.ltb_irrefl,(proj2 (Nat.ltb_lt i (S i)) ltac:(lia)),(proj2 (Nat.leb_le _ _) L),
    (proj2 (Nat.ltb_lt _ _) L),Nat.leb_refl,(proj2 (Nat.leb_gt (S j) j) ltac:(lia)),andb_false_r.
   cbn;auto.
Qed.
Theorem even_iff n s : full n false s <-> partner n s.
Proof.
 split.
 - intros H i I x A. destruct (H i I x (negb x) (or_intror A)) as [w [[E T] [U V]]].
   rewrite xorb_false_r in E. destruct (Bool.bool_dec (w 0) x) as [F|F].
   + assert (D:w (S i)<>w n) by (rewrite E,F,V;destruct x;discriminate).
     destruct (exit_at _ _ _ _ _ T I (Nat.le_refl _) D) as [j [L [R B]]].
     rewrite V in B. exists j;repeat split;auto;lia.
   + assert (D:w 0=negb x) by (destruct x,(w 0);auto;contradiction).
     destruct (exit_at n s w 0 i T ltac:(lia) ltac:(lia) ltac:(congruence)) as [j [L [R B]]].
     rewrite D in B. exists j;repeat split;auto;lia.
 - intros H i I x y A. destruct (Bool.bool_dec y x) as [E|E].
   + subst y. exists (fun _=>x). split;[split;[now rewrite xorb_false_r|intros;left;auto]|auto].
   + assert (y=negb x) by (destruct x,y;auto;contradiction). subst y.
     destruct A as [A|A];[contradiction|]. destruct (H i I x A) as [j [J [D B]]].
     destruct (lt_dec i j).
     * exists (detour i j x). pose proof (two_steps _ _ _ _ _ l J A B);tauto.
     * exists (detour j i (negb x)).
       pose proof (two_steps n s j i (negb x) ltac:(lia) I B ltac:(now rewrite negb_involutive)) as T.
       rewrite negb_involutive in T. tauto.
Qed.
Theorem preserved n g s : prefixBit g n=false -> (witnessed n g s <-> partner n (labels g s)).
Proof. intro E. rewrite witness_iff,recode,E,even_iff. tauto. Qed.
Theorem no_cost n g s k : prefixBit g n=false -> repairable n g s k.
Proof.
 intro E. exists sealed. split;[intros;discriminate|]. split.
 - exists []. split;[cbn;lia|intros;discriminate].
 - rewrite recode,E,even_iff. intros i I x D. discriminate.
Qed.
