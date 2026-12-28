From Stdlib Require Import Arith Lia Bool.
Require Import Bell Covers.
Definition joined (P Q:nat->Prop) j := P j \/ Q j.
Definition unsplit n (P Q:nat->Prop) :=
 forall i,i<n -> exists j k,P j /\ Q k /\ sale 0 j i=sale 1 k i.
Theorem opposite j i : sale 0 j i + sale 1 j i=1.
Proof.
 rewrite !formula. destruct (i<=?j);
 match goal with |- (?a mod 2)+(?b mod 2)=_ =>par a;par b end;lia.
Qed.
Theorem overlap n P Q : (exists j,P j) -> (exists k,Q k) ->
 (unsplit n P Q <-> Private n 0 (joined P Q)).
Proof.
 intros [j X] [k Y]. split.
 - intros C i I. destruct (C i I) as [u [v [U [V E]]]].
   pose proof (opposite v i).
   exists u,v. split;[now left|]. split;[now right|lia].
 - intros H i I. destruct (H i I) as [u [v [U [V E]]]].
   assert (find:exists z,joined P Q z /\ sale 0 j i<>sale 0 z i).
   { destruct (Nat.eq_dec (sale 0 j i) (sale 0 u i)) as [F|F].
     - exists v;split;auto;lia.
     - exists u;auto. }
   destruct find as [z [O B]].
   pose proof (opposite z i). pose proof (opposite k i). pose proof (opposite j i).
   destruct O as [A|A].
   + destruct (Nat.eq_dec (sale 0 j i) (sale 1 k i)) as [T|T].
     * exists j,k;auto.
     * exists z,k;repeat split;auto;lia.
   + exists j,z;repeat split;auto;lia.
Qed.
Definition isolated (P:nat->Prop) j :=
 forall k,P k -> sale 0 k j<>sale 1 j j \/ sale 0 k (S j)<>sale 1 j (S j).
Lemma pair s k j : sale s k j+sale s k (S j)=
 if j=?k then 2*(s mod 2) else 1.
Proof.
 rewrite !formula. destruct (Nat.leb_spec j k),(Nat.leb_spec (S j) k),(Nat.eqb_spec j k);
   try subst k;try lia;
   match goal with |- (?a mod 2)+(?b mod 2)=_ =>par a;par b end;par s;lia.
Qed.
Theorem two_books P j : isolated P j.
Proof.
 intros k _. pose proof (pair 1 j j) as A. rewrite Nat.eqb_refl in A.
 pose proof (pair 0 k j) as B. change (1 mod 2) with 1 in A.
 change (0 mod 2) with 0 in B. destruct (j=?k);lia.
Qed.
