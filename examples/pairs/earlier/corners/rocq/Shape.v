From Stdlib Require Import Arith Bool Lia.
Require Import Verdict Work.
Definition Gate := bool->bool->bool.
Definition allows (g:Gate) x e := g x e=true.
Definition leftG g x := exists e, allows g x e.
Definition rightG g e := exists x, allows g x e.
Definition wide g := (forall x,leftG g x) /\ (forall e,rightG g e).
Definition col g e := allows g false e /\ allows g true e.
Definition row g x := allows g x false /\ allows g x true.
Definition fork g := exists e, col g e.
Definition zero (p:bool->bool->Prop) := forall x e y f, p x e -> p y f -> x=y /\ e=f.
Definition flat (p:bool->Prop) := forall x y, p x -> p y -> x=y.
Definition keeps g (u v:bool->Prop) :=
 (forall x, leftG g x <-> u x) /\ (forall e, rightG g e <-> v e).

Theorem projection g u v : keeps g u v -> (zero (allows g) <-> flat u /\ flat v).
Proof.
 intros [L R]. split.
 - intro Z. split.
   + intros x y U V. apply L in U as [e E]. apply L in V as [f F]. exact (proj1 (Z _ _ _ _ E F)).
   + intros e f U V. apply R in U as [x X]. apply R in V as [y Y]. exact (proj2 (Z _ _ _ _ X Y)).
 - intros [U V] x e y f A B. split.
   + apply U; apply L; unfold leftG; eauto.
   + apply V; apply R; unfold rightG; eauto.
Qed.
Theorem other g : wide g -> fork g -> exists x, row g x.
Proof.
 intros [_ R] [e [L H]]. destruct (R (negb e)) as [x P].
 exists x. destruct x,e; split; assumption.
Qed.
Definition possible n a b s (x:bool) :=
 exists w, Fits n a b s w /\ (Able n w <-> x=true).
Definition done g n a b s := zero (fun x e=>possible n a b s x /\ allows g x e).
Definition fixed g e n a b s := flat (fun x=>possible n a b s x /\ allows g x e).
Lemma either_value n a b s x : Both n a b s -> possible n a b s x.
Proof.
 intros [[u [U G]] [v [V W]]]. destruct x.
 - exists u. tauto.
 - exists v. split; [exact V|split; [contradiction|discriminate]].
Qed.
Lemma fixed_iff g e n a b s : fixed g e n a b s <-> ~(Both n a b s /\ col g e).
Proof.
 split.
 - intros F [B [H K]]. specialize (F false true (conj (either_value _ _ _ _ false B) H)
     (conj (either_value _ _ _ _ true B) K)). discriminate.
 - assert (openNow:possible n a b s false -> possible n a b s true -> Both n a b s).
   { intros [w [W E]] [u [U G]]. split.
     - exists u; tauto.
     - exists w. split; [exact W|intro F; apply E in F; discriminate]. }
   intros H x y [X I] [Y J]. destruct x,y; try reflexivity;
     exfalso; apply H; split; [apply openNow|split|apply openNow|split]; assumption.
Qed.
Lemma live_open g n a b s : wide g -> Both n a b s -> ~done g n a b s.
Proof.
 intros [L _] B Z. destruct (L false) as [e E], (L true) as [f F].
 specialize (Z false e true f (conj (either_value _ _ _ _ false B) E)
     (conj (either_value _ _ _ _ true B) F)). destruct Z as [Z _]. discriminate.
Qed.
Lemma keep n a b s x i : possible n a b s x ->
 possible n a b (pass s i) x \/ possible n a b (miss s i) x.
Proof.
 intros [w [[H K] E]]. destruct (w i) eqn:A.
 - left. exists w. split; [split; [exact H|]|exact E].
   eapply Nat.le_trans; [|exact K]. apply mono. intros j _.
   unfold pass,mark; cbn [yes]. destruct (j =? i) eqn:J.
   + apply Nat.eqb_eq in J; subst. rewrite A; auto.
   + rewrite Nat.add_0_r;auto.
 - right. exists w. split; [split; [|exact K]|exact E].
   eapply Nat.le_trans; [|exact H]. apply mono. intros j _.
   unfold miss,mark; cbn [no]. destruct (j =? i) eqn:J.
   + apply Nat.eqb_eq in J; subst. rewrite A; auto.
   + rewrite Nat.add_0_r;auto.
Qed.
Lemma survives g n a b s x : possible n a b s x -> row g x -> ~done g n a b s.
Proof.
 intros X [I J] H. destruct (H x false x true (conj X I) (conj X J)) as [_ Z]. discriminate.
Qed.
