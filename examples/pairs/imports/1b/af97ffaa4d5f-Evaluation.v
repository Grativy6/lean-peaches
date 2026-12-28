From Stdlib Require Import Arith Lia Ring.

Record Algebra := {
  K:Type;
  zero:K; one:K;
  add:K->K->K; mul:K->K->K; sub:K->K->K; neg:K->K;
  laws:ring_theory zero one add mul sub neg eq
}.

Fixpoint power (R:Algebra) (u:K R) n := match n with
 | 0=>one R | S j=>mul R u (power R u j) end.
Fixpoint num (R:Algebra) n := match n with
 | 0=>zero R | S j=>add R (num R j) (one R) end.
Definition unit (R:Algebra) (u:K R) := exists v,mul R u v=one R.
Definition divides (R:Algebra) (a b:K R) := exists c,b=mul R a c.

Record Frame (p:nat) := {
  src:Algebra; tgt:Algebra;
  ev:nat -> K src -> K tgt;
  z:nat -> K src;
  plus:forall i a b,ev i (add src a b)=add tgt (ev i a) (ev i b);
  times:forall i a b,ev i (mul src a b)=mul tgt (ev i a) (ev i b);
  minus:forall i a,ev i (neg src a)=neg tgt (ev i a);
  map0:forall i,ev i (zero src)=zero tgt;
  map1:forall i,ev i (one src)=one tgt;
  onto:forall i y,exists a,ev i a=y;
  kernel:forall i a,ev i a=zero tgt <-> divides src (z i) a;
  touch:forall i j,i<j -> exists u,unit tgt u /\ ev j (z i)=mul tgt (num tgt p) u;
  nz:num tgt p<>zero tgt;
  nonunit:~unit tgt (num tgt p);
  cancel:forall a b c,a<>zero tgt -> mul tgt a b=mul tgt a c -> b=c
}.

Section Proof.
Context {p:nat} (X:Frame p).
Local Abbreviation A := (src p X).
Local Abbreviation R := (tgt p X).
Local Abbreviation E := (ev p X).
Local Abbreviation Z := (z p X).
Local Abbreviation P := (num R p).
Local Abbreviation T := (power R P).
Local Infix "+@" := (add R) (at level 50).
Local Infix "*@" := (mul R) (at level 40).
Local Infix "-@" := (sub R) (at level 50).
Add Ring target : (laws R).
Add Ring source : (laws A).

Lemma map_num i n : E i (num A n)=num R n.
Proof.
 induction n as [|n ih]; cbn [num]; [apply map0|].
 rewrite plus,ih,map1. reflexivity.
Qed.
Lemma map_power i n : E i (power A (num A p) n)=T n.
Proof.
 induction n as [|n ih];cbn [power]; [apply map1|].
 rewrite times,map_num,ih. auto.
Qed.

Lemma nozero a b : a<>zero R -> b<>zero R -> a *@ b<>zero R.
Proof.
 intros u v h. apply v. apply (cancel _ X a _ _ u). rewrite h. ring.
Qed.
Lemma nonzero n : T n<>zero R.
Proof.
 induction n as [|n ih];cbn [power].
 - intro e. apply (nonunit p X). exists (zero R). rewrite e. ring.
 - apply nozero; [apply nz|assumption].
Qed.
Lemma distinct n : ~divides R (T (S n)) (T n).
Proof.
 intros [a h]. apply (nonunit p X). exists a.
 apply (cancel _ X _ _ _ (nonzero n)).
 change (T n=(P *@ T n) *@ a) in h.
 transitivity ((P *@ T n) *@ a);[ring|]. rewrite <-h. ring.
Qed.

Lemma units i n : exists u: nat -> K R,forall j,j<=n ->
   E (S i+j) (Z i) *@ u j=P.
Proof.
 assert (each:forall j,exists v,E (S i+j) (Z i) *@ v=P).
 { intro j. destruct (touch _ X i (S i+j) ltac:(lia)) as [w [[v a] b]].
   exists v. rewrite b. transitivity (P *@ (w *@ v)); [ring|rewrite a;ring]. }
 induction n as [|n ih].
 - destruct (each 0) as [v eq]. exists (fun _=>v).
   intros j le. replace j with 0 by lia. exact eq.
 - destruct ih as [u eq]. destruct (each (S n)) as [v f].
   exists (fun j=>if j=?S n then v else u j). intros j le.
   destruct (Nat.eqb_spec j (S n)) as [->|ne]; [exact f|apply eq;lia].
Qed.

(* Interpolation on consecutive entries of the supplied evaluation list.
   The list can itself be a reindexing of nonconsecutive physical slots. *)
Lemma interpolate n : forall i (b:nat->K R),
  exists a, forall j,j<=n -> E (i+j) a=T n *@ b j.
Proof.
 induction n as [|n ih]; intros i b.
 - destruct (onto _ X i (b 0)) as [a e]. exists a. intros j l.
   replace j with 0 by lia. rewrite Nat.add_0_r,e. cbn [power]. ring.
 - destruct (onto _ X i (b 0)) as [a h].
   destruct (units i n) as [u hu].
   destruct (ih (S i) (fun j=>u j *@ (b (S j) -@ E (S i+j) a))) as [c hc].
   exists (add A (mul A (power A (num A p) (S n)) a) (mul A (Z i) c)).
   intros j le. rewrite plus,!times,map_power.
   destruct j as [|j].
   + rewrite Nat.add_0_r,h.
     assert (vanish:E i (Z i)=zero R).
     { apply (kernel _ X). exists (one A). ring. }
     rewrite vanish. ring.
   + rewrite Nat.add_succ_r,<- Nat.add_succ_l,hc by lia.
     cbn [power].
     transitivity ((P *@ T n) *@ E (S i+j) a +@
       (E (S i+j) (Z i) *@ u j) *@ T n *@ (b (S j) -@ E (S i+j) a)).
     * ring.
     * rewrite hu by lia. ring.
Qed.

Lemma vanish n : forall i a,(forall j,j<n -> E (i+j) a=zero R) ->
  divides R (T n) (E (i+n) a).
Proof.
 induction n as [|n ih]; intros i a h.
 - exists (E (i+0) a). cbn [power]. ring.
 - specialize (h 0 ltac:(lia)) as first. rewrite Nat.add_0_r in first.
   destruct (proj1 (kernel _ X _ _) first) as [b eq]. subst a.
   assert (next:forall j,j<n -> E (S i+j) b=zero R).
   { intros j l. specialize (h (S j) ltac:(lia)).
     rewrite Nat.add_succ_r,<-Nat.add_succ_l,times in h.
     destruct (touch _ X i (S i+j) ltac:(lia)) as [u [[v f] z0]].
     rewrite z0 in h.
     apply (cancel _ X P _ _ (nz _ X)).
     transitivity (v *@ (P *@ u *@ E (S i+j) b)); [|rewrite h;ring].
     transitivity ((u *@ v) *@ (P *@ E (S i+j) b)); [rewrite f;ring|ring]. }
   destruct (ih (S i) b next) as [t ht].
   rewrite Nat.add_succ_r,<-Nat.add_succ_l,times,ht.
   destruct (touch _ X i (S i+n) ltac:(lia)) as [u [_ e]].
   exists (u *@ t). rewrite e. cbn [power]. ring.
Qed.
End Proof.
