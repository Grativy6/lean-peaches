From Stdlib Require Import Arith ZArith Lia.
Require Import PolynomialRows Minima ForkModel ForkTail ForkCases.
Open Scope nat_scope.

Definition input t := Z.to_nat (row (Z.of_nat t)).
Definition shows k p l r :=
   degree (parent k) p /\ degree (left k) l /\ degree (right k) r.
Definition mark k a d s := exists m, degree (full k a d) m /\ m+1=samples k a d+s.
Definition clean k := exists p l r, shows k p l r /\ p=l+r.

Lemma input_ok t : Z.of_nat (input t)=row (Z.of_nat t).
Proof. unfold input. rewrite Z2Nat.id;[easy|unfold row,B,stride;lia]. Qed.
Lemma class_of k : (Z.of_nat k mod stride=B)%Z <-> exists t, k=input t.
Proof.
  assert (H:(0<stride)%Z) by easy.
  split.
  - intro E. exists (Z.to_nat (Z.of_nat k/stride)).
    apply Nat2Z.inj. rewrite input_ok,Z2Nat.id by (apply Z.div_pos;lia).
    unfold row. pose proof (Z.div_mod (Z.of_nat k) stride ltac:(lia)). lia.
  - intros [t ->]. rewrite input_ok. unfold row.
    rewrite Z.mul_comm,Z.mod_add,Z.mod_small by (unfold B,stride;lia). easy.
Qed.
Lemma table t :
    samples (input t) A 47=(t+1)/2 /\
    samples (input t) A 48=(t+3)/4 /\
    samples (input t) R 48=(t+1)/4.
Proof.
  unfold samples. rewrite !input_ok.
  change (bits 47) with 140737488355328%Z. change (bits 48) with 281474976710656%Z.
  unfold row,stride,B,A,R.
  repeat split;apply Nat2Z.inj;rewrite Z2Nat.id,Nat2Z.inj_div,Nat2Z.inj_add;
    try change (Z.of_nat 1) with 1%Z in *;
    try change (Z.of_nat 3) with 3%Z in *; try change (Z.of_nat 2) with 2%Z in *;
    try change (Z.of_nat 4) with 4%Z in *;try (apply Z.div_pos;lia).
  all: match goal with |- (?x / ?u = ?y / ?v)%Z =>
    pose proof (Z.div_mod x u ltac:(lia));
    pose proof (Z.div_mod y v ltac:(lia));
    pose proof (Z.mod_pos_bound x u ltac:(lia));
    pose proof (Z.mod_pos_bound y v ltac:(lia)) end;lia.
Qed.

Definition codeL t := (t+3)/4+(1-t mod 2).
Definition codeR t := (t+1)/4+t mod 2.
Definition decode l r := 2*(l+r)-(if r <? l then 2 else 3).

Lemma parity t : (if Z.even (Z.of_nat t) then 1 else 0)=1-t mod 2 /\
                 (if Z.even (Z.of_nat t) then 0 else 1)=t mod 2.
Proof.
  pose proof (Nat.div_mod t 2 ltac:(lia)).
  pose proof (Nat.mod_upper_bound t 2 ltac:(lia)).
  destruct (Z.even (Z.of_nat t)) eqn:T.
  - apply Z.even_spec in T as [j J];lia.
  - assert (t mod 2<>0).
    { intro E. assert (Z.even (Z.of_nat t)=true).
      { apply Z.even_spec. exists (Z.of_nat (t/2));lia. } congruence. }
    lia.
Qed.

Theorem numbers t : shows (input t) ((t+1)/2+1) (codeL t) (codeR t).
Proof.
  destruct (layers _ _ (input_ok t) ltac:(lia)) as [P [L H]].
  destruct (table t) as [p [l r]]. destruct (parity t) as [i j].
  rewrite p in P. rewrite l,i in L. rewrite r,j in H. unfold shows,codeL,codeR;auto.
Qed.
Theorem only t p l r : shows (input t) p l r ->
    p=(t+1)/2+1 /\ l=codeL t /\ r=codeR t.
Proof.
  intros [P [L R0]]. destruct (numbers t) as [X [Y Z0]].
  exact (conj (unique _ _ _ P X) (conj (unique _ _ _ L Y) (unique _ _ _ R0 Z0))).
Qed.
Lemma classify t :
  exists j, (t=4*j /\ codeL t=j+1 /\ codeR t=j) \/
    (t=4*j+1 /\ codeL t=j+1 /\ codeR t=j+1) \/
    (t=4*j+2 /\ codeL t=j+2 /\ codeR t=j) \/
    (t=4*j+3 /\ codeL t=j+1 /\ codeR t=j+2).
Proof.
  exists (t/4). unfold codeL,codeR.
  pose proof (Nat.div_mod t 4 ltac:(lia)). pose proof (Nat.mod_upper_bound t 4 ltac:(lia)).
  pose proof (Nat.div_mod t 2 ltac:(lia)). pose proof (Nat.mod_upper_bound t 2 ltac:(lia)).
  pose proof (Nat.div_mod (t+3) 4 ltac:(lia)). pose proof (Nat.mod_upper_bound (t+3) 4 ltac:(lia)).
  pose proof (Nat.div_mod (t+1) 4 ltac:(lia)). pose proof (Nat.mod_upper_bound (t+1) 4 ltac:(lia)).
  lia.
Qed.


Lemma measures t : codeL t+codeR t=(t+1)/2+1 /\
    (codeR t<codeL t <-> t mod 2=0) /\ (codeL t=codeR t <-> t mod 4=1).
Proof.
  destruct (classify t) as [j E].
  pose proof (Nat.div_mod (t+1) 2 ltac:(lia)). pose proof (Nat.mod_upper_bound (t+1) 2 ltac:(lia)).
  pose proof (Nat.div_mod t 2 ltac:(lia)). pose proof (Nat.mod_upper_bound t 2 ltac:(lia)).
  pose proof (Nat.div_mod t 4 ltac:(lia)). pose proof (Nat.mod_upper_bound t 4 ltac:(lia)). lia.
Qed.
Theorem ordered t : decode (codeL t) (codeR t)=t.
Proof.
  destruct (classify t) as [j E]. unfold decode. destruct (Nat.ltb_spec (codeR t) (codeL t));lia.
Qed.
Theorem named k p l r : (Z.of_nat k mod stride=B)%Z -> shows k p l r ->
   input (decode l r)=k.
Proof.
  intros H V. apply class_of in H as [t ->]. destruct (only _ _ _ _ V) as [_ [-> ->]].
  now rewrite ordered.
Qed.
Theorem exchange t u : t<u ->
    ((codeL t=codeL u /\ codeR t=codeR u) \/ (codeL t=codeR u /\ codeR t=codeL u) <->
     t mod 4=3 /\ u=t+1).
Proof.
  intro L. destruct (classify t) as [j E],(classify u) as [i V].
  pose proof (Nat.div_mod t 4 ltac:(lia)). pose proof (Nat.mod_upper_bound t 4 ltac:(lia)).
  destruct E as [E|[E|[E|E]]];destruct V as [V|[V|[V|V]]];lia.
Qed.
Theorem parent_pair t u : t<u -> ((t+1)/2+1=(u+1)/2+1 <-> t mod 2=1 /\ u=t+1).
Proof.
  intro L. pose proof (Nat.div_mod t 2 ltac:(lia)). pose proof (Nat.mod_upper_bound t 2 ltac:(lia)).
  pose proof (Nat.div_mod (t+1) 2 ltac:(lia)). pose proof (Nat.mod_upper_bound (t+1) 2 ltac:(lia)).
  pose proof (Nat.div_mod (u+1) 2 ltac:(lia)). pose proof (Nat.mod_upper_bound (u+1) 2 ltac:(lia)).
  lia.
Qed.
Theorem price w : (forall i j, (i+1)/2+1=(j+1)/2+1 -> i mod 2^w=j mod 2^w -> i=j) <-> 1<=w.
Proof.
  split.
  - destruct w;[intro H;specialize (H 1 2 eq_refl eq_refl);lia|lia].
  - intros W i j E R.
    assert (U: i mod 2=j mod 2).
    { destruct w;[lia|]. rewrite Nat.pow_succ_r' in R.
      rewrite !Nat.Div0.mod_mul_r in R.
      rewrite !(Nat.mul_comm 2 (_ mod _)) in R.
      apply (f_equal (fun x=>x mod 2)) in R.
      cbn beta in R. now rewrite !Nat.Div0.mod_add,!Nat.Div0.mod_mod in R. }
    pose proof (Nat.div_mod i 2 ltac:(lia)). pose proof (Nat.mod_upper_bound i 2 ltac:(lia)).
    pose proof (Nat.div_mod j 2 ltac:(lia)).
    pose proof (Nat.div_mod (i+1) 2 ltac:(lia)). pose proof (Nat.mod_upper_bound (i+1) 2 ltac:(lia)).
    pose proof (Nat.div_mod (j+1) 2 ltac:(lia)). pose proof (Nat.mod_upper_bound (j+1) 2 ltac:(lia)). lia.
Qed.
Lemma turn_mod t :
   (Z.of_nat (input t) mod bits 47=B)%Z <-> t mod 2=0.
Proof.
  rewrite input_ok. change (bits 47) with 140737488355328%Z.
  unfold row,B,stride. pose proof (Nat.div_mod t 2 ltac:(lia)) as M.
  pose proof (Nat.mod_upper_bound t 2 ltac:(lia)).
  replace (26496745749838+70368744177664*Z.of_nat t)%Z with
     ((26496745749838+70368744177664*Z.of_nat (t mod 2))+Z.of_nat (t/2)*140737488355328)%Z by lia.
  rewrite Z.mod_add,Z.mod_small by lia. lia.
Qed.
Theorem original k : (Z.of_nat k mod stride=B)%Z ->
    mark k A 47 2 /\ clean k /\ (mark k A 48 2 <-> (Z.of_nat k mod bits 47=B)%Z).
Proof.
  intro Q. apply class_of in Q as [t ->].
  destruct (numbers t) as [P [L R0]].
  destruct (table t) as [p [l r]].
  split;[exists ((t+1)/2+1);split;auto;lia|]. split.
  - exists ((t+1)/2+1),(codeL t),(codeR t). split;[now apply numbers|].
    symmetry;apply measures.
  - rewrite turn_mod. split.
    + intros [m [D E]]. rewrite (unique _ _ _ D L) in E.
      unfold codeL in E. lia.
    + intro T. exists (codeL t). split;[exact L|unfold codeL;lia].
Qed.
