From Stdlib Require Import Arith Bool Lia.
Require Import Verdict Work Shape.
Fixpoint After g e n a b s k :=
 match k with
 | O => fixed g e n a b s
 | S d => fixed g e n a b s \/ exists i,i<n /\
   After g e n a b (pass s i) d /\ After g e n a b (miss s i) d
 end.
Fixpoint Before g n a b s k :=
 match k with
 | O => done g n a b s
 | S d => done g n a b s \/ (forall e, After g e n a b s d) \/
   exists i,i<n /\ Before g n a b (pass s i) d /\ Before g n a b (miss s i) d
 end.
Theorem restrict g e n a b s k : After g e n a b s k <-> (col g e -> Can n a b s k).
Proof.
 revert s. induction k as [|k IH]; intro s; cbn [After Can]; rewrite fixed_iff.
 - tauto.
 - split.
   + intros [Z|[i [I [P M]]]] C; [now left; tauto|].
     right. exists i. split; [exact I|]. split; [apply (proj1 (IH _) P)|apply (proj1 (IH _) M)]; exact C.
   + intro H. destruct (Bool.bool_dec (g true e) true) as [T|T]; [|left;unfold col,allows;tauto].
     destruct (Bool.bool_dec (g false e) true) as [F|F]; [|left;unfold col,allows;tauto].
     destruct (H (conj F T)) as [Z|[i [I [P M]]]]; [left;tauto|].
     right. exists i. split; [exact I|]. split; apply IH; auto.
Qed.
Theorem diagonal g n a b s k : wide g -> Both n a b s -> ~fork g ->
 (Before g n a b s k <-> 1<=k).
Proof.
 intros W L D. destruct k as [|k]; split; intro H.
 - exfalso. exact (live_open _ _ _ _ _ W L H).
 - lia.
 - lia.
 - right;left. intro e. apply restrict. intro C. exfalso. apply D. now exists e.
Qed.
Theorem add_control g n a b s k : wide g -> fork g ->
 (Before g n a b s (S k) <-> Can n a b s k).
Proof.
 intros W F. split; [|intro K;right;left;intro e;apply restrict;auto].
 destruct (other _ W F) as [x X], F as [e E].
 revert s. induction k as [|k IH]; intros s [Z|[Ctl|[i [I [P M]]]]].
 - intro L. exact (live_open _ _ _ _ _ W L Z).
 - exact (proj1 (restrict _ _ _ _ _ _ _) (Ctl e) E).
 - intro L. destruct (keep _ _ _ _ _ i (either_value _ _ _ _ x L)) as [A|A].
   + exact (survives _ _ _ _ _ _ A X P).
   + exact (survives _ _ _ _ _ _ A X M).
 - apply stop. intro L. exact (live_open _ _ _ _ _ W L Z).
 - exact (proj1 (restrict _ _ _ _ _ _ _) (Ctl e) E).
 - right. exists i. split; [exact I|]. split; apply IH; assumption.
Qed.
Theorem price g n a b s k : wide g -> Both n a b s -> fork g ->
 (Before g n a b s k <-> S (remaining n a b s)<=k).
Proof.
 intros W L F. destruct k as [|k].
 - cbn [Before]. pose proof (live_open _ _ _ _ _ W L). intuition lia.
 - rewrite (add_control _ _ _ _ _ _ W F),cost_iff. split; [intro H; specialize (H L)|intros H _]; lia.
Qed.
