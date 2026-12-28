From Stdlib Require Import Arith Bool Lia.
Require Import Normalize.
Definition seated n s:=exists w,Walk n true s w.
Definition oneOrMore n (s:Stock):=exists j,j<n /\ exists u,s j u=true.
Definition covers n (s:Stock) i x:=
 exists j,j<n /\ ((i<j /\ s j x=true) \/ (j<i /\ s j (negb x)=true)).
Definition bothWays n s:=forall i,i<n -> forall x,covers n s i x.
Lemma exit_at n s (w:Bits) a b :
 (forall i,i<n -> lets s i (w i) (w (S i))) ->
 a<=b -> b<=n -> w a<>w b -> exists i,a<=i /\ i<b /\ s i (w a)=true.
Proof.
 intro T. induction b as [|b IH];intros L R D.
 - assert(a=0) by lia. congruence.
 - assert (B:a<=b) by (destruct (Nat.eq_dec a (S b));[congruence|lia]).
   destruct (Bool.bool_dec (w a) (w b)) as [E|E].
   + exists b. specialize (T b R). unfold lets in T. repeat split;auto. rewrite E. intuition congruence.
   + destruct (IH B ltac:(lia) E) as [i [A [F X]]]. exists i. auto.
Qed.

Definition jump j x : Bits:= fun i=>if i<=?j then x else negb x.
Lemma single n (s:Stock) j x : j<n -> s j x=true -> Walk n true s (jump j x).
Proof.
 intros L E. unfold jump. split.
 - destruct (Nat.leb_spec n j);[lia|]. cbn. destruct x;auto.
 - intros i I. unfold lets.
   destruct (Nat.leb_spec i j),(Nat.leb_spec (S i) j);try (left;reflexivity);try lia.
   assert (i=j) by lia. subst;auto.
Qed.
Theorem start_iff n s : seated n s <-> oneOrMore n s.
Proof.
 split.
 - intros [w [G T]]. assert (D:w 0<>w n) by (rewrite G;destruct (w 0);discriminate).
   destruct (exit_at n s w 0 n T ltac:(lia) ltac:(lia) D) as [i [_ [L E]]].
   exists i. split;[auto|exists (w 0);auto].
 - intros [i [L [x E]]]. exists (jump i x);now apply single.
Qed.

Theorem old_iff n s i x : i<n ->
 ((exists w,Walk n true s w /\ w i=x /\ w (S i)=x) <-> covers n s i x).
Proof.
 intro I. split.
 - intros [w [[G T] [U V]]]. destruct (Bool.bool_dec (w 0) x) as [E|E].
   + assert (D:w (S i)<>w n) by (rewrite V,G,E;destruct x;discriminate).
     destruct (exit_at n s w (S i) n T I ltac:(lia) D)as [j [L [R H]]].
     exists j. split;[auto|]. left. rewrite V in H. auto.
   + destruct (exit_at n s w 0 i T ltac:(lia) ltac:(lia) ltac:(congruence)) as [j [_ [R H]]].
     assert (D:w 0=negb x) by (destruct (w 0),x;auto;contradiction).
     exists j. split;[lia|]. right. rewrite D in H. auto.
 - intros [j [J [[R A]|[R A]]]].
   + exists (jump j x). split;[apply single;auto|].
     unfold jump. destruct (Nat.leb_spec i j),(Nat.leb_spec (S i) j);auto;lia.
   + exists (jump j (negb x)). split;[apply single;auto|].
     unfold jump. destruct (Nat.leb_spec i j),(Nat.leb_spec (S i) j);try lia;now rewrite negb_involutive.
Qed.
Theorem full_iff n s : full n true s <-> bothWays n s.
Proof.
 split.
 - intros H i I x. exact (proj1 (old_iff n s i x I) (H i I x x (or_introl eq_refl))).
 - intros H i I u v A. destruct (Bool.bool_dec v u).
   + subst. apply old_iff;auto.
   + destruct A as [E|E];[contradiction|].
     exists (jump i u). split;[now apply single|].
     unfold jump. rewrite Nat.leb_refl. destruct (Nat.leb_spec (S i) i);[lia|].
     destruct u,v;auto;contradiction.
Qed.
