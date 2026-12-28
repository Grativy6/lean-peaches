From Stdlib Require Import Arith Bool Lia.
Require Import Verdict Work Shape Price.
Definition square : Gate := fun _ _=>true.
Definition diagonal : Gate := Bool.eqb.
Definition single : Gate := andb.
Definition switch (x y e:bool) := if e then y else x.
Definition hidden x y e := x && y=false -> switch x y e=false.
Definition profile u e := exists x y, hidden x y e /\ x && y=u.
Definition allWorkers := forall x y, exists e, hidden x y e.
Definition one (q:bool->bool->bool->bool) :=
 forall x y e u v f, hidden x y e -> hidden u v f -> q x y e=q u v f -> x && y=u && v /\ e=f.
Theorem closed : zero (allows single).
Proof.
 intros x e y f H I. unfold allows,single in *. apply andb_true_iff in H, I. intuition congruence.
Qed.
Theorem diag : wide diagonal /\ ~fork diagonal /\ ~zero (allows diagonal).
Proof.
 split.
 - split; intro x; exists x; destruct x; reflexivity.
 - split.
   + intros [[] [I J]]; unfold allows,diagonal in I,J; discriminate.
   + intro H. destruct (H false false true true eq_refl eq_refl) as [H' _]. discriminate.
Qed.
Theorem pairs u e : profile u e.
Proof. exists u,u. destruct u,e; unfold hidden,switch; cbn; intuition congruence. Qed.
Theorem workers : allWorkers.
Proof. intros x y. exists x. destruct x,y; unfold hidden,switch; cbn; intuition congruence. Qed.
Theorem decode x y e : hidden x y e -> switch x y e=x && y.
Proof. destruct x,y,e; unfold hidden,switch; cbn; auto. Qed.
Theorem one_fails q : ~one q.
Proof.
 intro H.
 pose proof (H false false false false false true ltac:(now intros _) ltac:(now intros _)) as A.
 pose proof (H false false false true true true ltac:(now intros _) ltac:(intros E;discriminate)) as B.
 pose proof (H false false true true true true ltac:(now intros _) ltac:(intros E;discriminate)) as C.
 cbn in A,B,C. destruct (q false false false),(q false false true),(q true true true); intuition discriminate.
Qed.
Definition empty := log (fun _=>0) (fun _=>0).
Theorem free k : Before square 2 0 0 empty k <-> 3<=k.
Proof.
 assert (W:wide square) by (split; intro; exists false; reflexivity).
 assert (L:Both 2 0 0 empty) by (apply live_iff; cbv; auto with arith).
 assert (F:fork square) by (exists false; split; reflexivity).
 exact (price _ _ _ _ _ k W L F).
Qed.
