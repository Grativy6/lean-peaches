From Stdlib Require Import Arith Lia Bool.
Require Import Bell.

Definition card s j := mk ((s+j) mod 2) (S j).
Definition sale s j i := qty (card s j) i.
Definition Private n s (P:nat->Prop) := forall i,i<n ->
 exists j k, P j /\ P k /\ sale s j i<>sale s k i.
Definition Triple (P:nat->Prop) := exists a b c, P a /\ P b /\ P c /\
 a<b /\ b<c /\ a mod 2<>b mod 2 /\ b mod 2<>c mod 2.

Lemma formula s j i :
 sale s j i=(s+j+i+(if i<=?j then 0 else 1)) mod 2.
Proof.
 unfold sale,qty,card;cbn [bit cut]. rewrite <-Nat.add_assoc,Nat.Div0.add_mod_idemp_l,Nat.add_assoc.
 destruct (Nat.leb_spec i j),(Nat.ltb_spec i (S j));try lia;reflexivity.
Qed.
Lemma difference s a b i :
 sale s a i<>sale s b i <->
 (a mod 2<>b mod 2 /\ (i<=a /\ i<=b \/ a<i /\ b<i)) \/
 (a mod 2=b mod 2 /\ (a<i /\ i<=b \/ b<i /\ i<=a)).
Proof.
 rewrite !formula. destruct (Nat.leb_spec i a),(Nat.leb_spec i b);
 match goal with |- ?x mod 2 <> ?y mod 2 <-> _=> par x; par y end;
 par a;par b;lia.
Qed.
Lemma other n s P i a : Private n s P -> i<n ->
 exists j, P j /\ sale s a i<>sale s j i.
Proof.
 intros H I. destruct (H i I) as [u [v [U [V D]]]].
 destruct (Nat.eq_dec (sale s a i) (sale s u i)) as [E|E].
 - exists v. rewrite E;auto.
 - exists u;auto.
Qed.
Theorem private_iff n s (P:nat->Prop) : 0<n -> (forall i,P i -> i<n) ->
 (Private n s P <-> Triple P).
Proof.
 intros N L. split.
 - intro H.
   assert (T:forall b a, P a -> P b -> a<b -> a mod 2<>b mod 2 -> Triple P).
   { intro b. induction b using lt_wf_ind. intros a A B I D.
     destruct (other n s P b b H (L b B)) as [c [C W]].
     assert (c<>b) by (intro E;subst c;contradiction). apply difference in W.
     destruct (lt_dec b c).
     - exists a,b,c. tauto || (repeat split;auto;lia).
     - destruct (lt_dec c a).
       + exists c,a,b. repeat split;auto;lia.
       + assert (a<>c) by (intro E;subst c;lia). apply (H0 c ltac:(lia) a A C);lia. }
   destruct (H 0 N) as [a [b [A [B D]]]]. assert (a<>b) by (intro E;subst b;contradiction). apply difference in D.
   destruct (lt_dec a b).
   + exact (T b a A B l ltac:(lia)).
   + exact (T a b B A ltac:(lia) ltac:(lia)).
 - intros [a [b [c [A [B [C [I [J [D F]]]]]]]]] i _.
   destruct (Nat.eq_dec (sale s a i) (sale s b i)) as [E|E].
   + exists b,c. split;[auto|]. split;[auto|].
     pose proof (difference s a b i). apply difference. lia.
   + exists a,b;auto.
Qed.
