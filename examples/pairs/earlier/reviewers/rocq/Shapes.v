From Stdlib Require Import Arith Bool Lia.
Require Import Normalize Crossings.

Definition double (s:Stock) i := s i false=true /\ s i true=true.
Definition box n s := exists i j,i<j /\ j<n /\ double s i /\ double s j.
Definition trio n (s:Stock) :=
 exists a b c u, a<b /\ b<c /\ c<n /\ s a u=true /\ s b (negb u)=true /\ s c u=true.

Lemma use_double s a : double s a -> forall x,s a x=true.
Proof. intros [L R] [];assumption. Qed.
Theorem box_ok n s : box n s -> bothWays n s.
Proof.
 intros [a [b [L [R [A B]]]]] i I x.
 destruct (lt_dec i b).
 - exists b. split;[auto|left;split;auto;apply use_double;auto].
 - exists a. split;[lia|right;split;[lia|apply use_double;auto]].
Qed.
Theorem trio_ok n s : trio n s -> bothWays n s.
Proof.
 intros [a [b [c [u [L [R [N [A [B C]]]]]]]]] i I x.
 destruct (Bool.bool_dec x u).
 - subst x. destruct (lt_dec i c).
   + exists c. split;[auto|left;auto].
   + exists b. split;[lia|right;split;auto;lia].
 - assert (x=negb u) by (destruct x,u;auto;contradiction). subst x.
   destruct (lt_dec i b).
   + exists b. split;[lia|left;auto].
   + exists a. split;[lia|right;rewrite negb_involutive;split;auto;lia].
Qed.
Lemma first_double n s a : bothWays n s -> a<n ->
 (forall j,j<n -> forall x,s j x=true -> a<=j) ->
 double s a -> trio n s \/ box n s.
Proof.
 intros H Z F D.
 assert (later:forall x,exists j,j<n /\ a<j /\ s j x=true).
 { intro x. destruct (H a Z x) as [j [J [[E Y]|[E Y]]]].
   - exists j;auto.
   - specialize (F j J _ Y);lia. }
 destruct (later true) as [b [V [L B]]],(later false) as [c [W [R C]]].
 destruct (Nat.lt_trichotomy b c) as [l|[e|r]].
 - left. exists a,b,c,false. cbn. unfold double in D;tauto.
 - subst c. right. exists a,b. repeat split;auto;apply use_double;auto.
 - left. exists a,c,b,true. cbn. unfold double in D;tauto.
Qed.
Lemma first_single n s a u : bothWays n s -> a<n ->
 (forall j,j<n -> forall x,s j x=true -> a<=j) ->
 s a u=true -> s a (negb u)<>true -> trio n s.
Proof.
 intros H Z F A W.
 assert (finish:forall i,i<n -> s i (negb u)=true -> trio n s).
 { intro i. induction i using lt_wf_ind. intros I B.
   destruct (H i I u) as [j [J [[L C]|[L C]]]].
   - assert (a<i) by (specialize(F _ I _ B); destruct (Nat.eq_dec a i);[congruence|lia]).
     exists a,i,j,u. auto 7.
   - apply (H0 j L J C). }
 destruct (H a Z (negb u)) as [j [J [[L C]|[L C]]]];[apply (finish j J C)|].
 specialize (F _ J _ C);lia.
Qed.

Lemma first n (s:Stock) :
 (exists a,a<n /\ (forall j,j<n -> forall x,s j x=true -> a<=j) /\ exists u,s a u=true)
 \/ (forall j,j<n -> forall x,s j x<>true).
Proof.
 induction n as [|n [[a [A [F W]]]|E]];[right;intros;lia| |].
 - left. exists a. split;[lia|]. split;[|auto].
   intros j J x X. destruct (lt_dec j n);[eapply F;eauto|lia].
 - assert (B:(exists u,s n u=true) \/ forall u,s n u<>true).
   { destruct (s n true) eqn:T,(s n false) eqn:F.
     - left;exists true;auto.
     - left;exists true;auto.
     - left;exists false;auto.
     - right;intros [];congruence. }
   destruct B as [U|U].
   + left. exists n. split;[auto|]. split;[|exact U].
     intros j J x X. destruct (lt_dec j n);[exfalso;eapply E;eauto|lia].
   + right. intros j J x. destruct (Nat.eq_dec j n);[subst;apply U|apply E;lia].
Qed.

Theorem complete_iff n s : 0<n -> (full n true s <-> trio n s \/ box n s).
Proof.
 intro N. rewrite full_iff. split;[|intros [H|H];[now apply trio_ok|now apply box_ok]].
 intro H. destruct (first n s) as [[a [A [F [u E]]]]|F].
 - destruct (s a (negb u)) eqn:B.
   + apply (first_double n s a H A F). destruct u;split;assumption.
   + left. apply (first_single n s a u H A F E);congruence.
 - destruct (H 0 N false) as [j [J [[I T]|[I T]]]].
   + exfalso;exact (F _ J _ T).
   + lia.
Qed.
