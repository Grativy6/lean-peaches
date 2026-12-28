(* Reuse the two holes in each of Room B's three rows.
   Only one occupied position is removed after forming the row. *)
From Stdlib Require Import Arith PeanoNat List Bool Lia.
Require Import CutMenus.
Import ListNotations.
Open Scope nat_scope.

Definition phase h := h=2 \/ h=4 \/ h=8 \/ h=6.
Definition full m := seq 0 (4*m+2).
Definition drop x := filter (fun n=>negb (n=?x)).
Definition row m i := drop (lo m i) (drop (hi m i) (full m)).
Definition present m i x := In x (row m i).
Fixpoint score (w:nat->nat) (l:list nat) :=
  match l with []=>0 | x::s=>w (x mod 10)+score w s end.
Definition total w m i := score w (row m i).
Definition after w m i x := score w (drop x (row m i)).
Definition amount (w:nat->nat) h i :=
  match i with
  | A=>w 1+w ((4*h) mod 10)
  | B=>w h+w ((3*h+1) mod 10)
  | C=>w ((2*h) mod 10)+w ((2*h+1) mod 10)
  end.
Definition distinct q w := forall k,1<=k -> forall i j x y,
  present (2^k) i x -> present (2^k) j y ->
  after w (2^k) i x mod q=after w (2^k) j y mod q -> i=j.
Definition safe q w := forall h,phase h -> forall i j x y,x<10 -> y<10 ->
  (amount w h i + w x) mod q = (amount w h j + w y) mod q -> i=j.

Lemma kept x y s : In x (drop y s) <-> In x s /\ x<>y.
Proof. unfold drop. rewrite filter_In,Bool.negb_true_iff,Nat.eqb_neq. tauto. Qed.
Lemma member m i x : present m i x <-> x<=4*m+1 /\ x<>lo m i /\ x<>hi m i.
Proof. unfold present,row. rewrite !kept. unfold full. rewrite in_seq. lia. Qed.
Lemma clean x s : NoDup s -> NoDup (drop x s).
Proof. apply NoDup_filter. Qed.

Lemma untouched x s : ~ In x s -> drop x s=s.
Proof.
  induction s as [|y s ih];intro h;[reflexivity|].
  assert (n:y<>x) by (intro e;apply h;now left).
  specialize (ih (fun u=>h (or_intror u))). unfold drop in *. cbn [filter].
  rewrite (proj2 (Nat.eqb_neq _ _) n),ih. reflexivity.
Qed.

Lemma put_back w x s : NoDup s -> In x s ->
    score w (drop x s)+w (x mod 10)=score w s.
Proof.
  intro d. induction d as [|a s no _ ih];intro m;[contradiction|].
  unfold drop in *. cbn [filter score]. destruct (Nat.eqb_spec a x) as [->|e].
  - cbn [negb]. pose proof (untouched _ _ no) as z. unfold drop in z. rewrite z. lia.
  - destruct m as [m|m];[contradiction|]. specialize (ih m). cbn [negb score]. lia.
Qed.

Lemma cost w m i : w (lo m i mod 10)+w (hi m i mod 10)=amount w (m mod 10) i.
Proof.
  destruct i;cbn [lo hi amount].
  - change (w 1+w ((4*m) mod 10)=w 1+w ((4*(m mod 10)) mod 10)). now rewrite Nat.Div0.mul_mod_idemp_r.
  - rewrite Nat.Div0.add_mod,(Nat.Div0.add_mod (3*(m mod 10))),Nat.Div0.mul_mod_idemp_r. reflexivity.
  - rewrite Nat.Div0.add_mod,(Nat.Div0.add_mod (2*(m mod 10))),!Nat.Div0.mul_mod_idemp_r. reflexivity.
Qed.

Lemma balance w m i : 2<=m -> total w m i+amount w (m mod 10) i=score w (full m).
Proof.
  intro a. assert (N:NoDup (full m)) by apply seq_NoDup.
  assert (h:In (hi m i) (full m)) by (apply in_seq;destruct i;cbn [hi];lia).
  assert (l:In (lo m i) (drop (hi m i) (full m))).
  { apply kept. split;[apply in_seq|];destruct i;cbn [lo hi];lia. }
  unfold total,row. rewrite <-(cost w m i),Nat.add_assoc.
  rewrite (put_back w _ _ (clean _ _ N) l),(put_back w _ _ N h). reflexivity.
Qed.

Lemma account w m i x : 2<=m -> present m i x ->
  after w m i x+(amount w (m mod 10) i+w (x mod 10))=score w (full m).
Proof.
  intros g p. assert (N:NoDup (row m i)) by (apply clean,clean,seq_NoDup).
  unfold after. rewrite (Nat.add_comm _ (w _)),Nat.add_assoc,(put_back w _ _ N p).
  exact (balance w m i g).
Qed.

Lemma cancel q a b c d : a+b=c+d -> a mod q=c mod q -> b mod q=d mod q.
Proof.
  intros h e. pose proof (Nat.Div0.div_mod a q). pose proof (Nat.Div0.div_mod c q).
  assert (z:b+(a/q)*q=d+(c/q)*q) by nia.
  pose proof (f_equal (fun x=>x mod q) z) as E. cbn beta in E.
  now rewrite !Nat.Div0.mod_add in E.
Qed.

Lemma exchange w q m i j x y : 2<=m -> present m i x -> present m j y ->
    (after w m i x mod q=after w m j y mod q <->
    (amount w (m mod 10) i+w (x mod 10)) mod q=(amount w (m mod 10) j+w (y mod 10)) mod q).
Proof.
  intros s u t. pose proof (account w m i x s u) as a.
  pose proof (account w m j y s t) as b. split;[eapply cancel|eapply cancel];lia.
Qed.

Lemma cycle k : 1<=k -> phase (2^k mod 10).
Proof.
  induction k as [|k h];intro l;[lia|]. destruct (Nat.eq_dec k 0) as [->|u];[left;reflexivity|].
  specialize (h ltac:(lia)). rewrite Nat.pow_succ_r by lia. rewrite Nat.Div0.mul_mod.
  destruct h as [-> | [-> | [-> | ->]]];vm_compute;auto 4.
Qed.

Lemma growing k : 1<=k -> 2<=2^k.
Proof. intro h. exact (Nat.pow_le_mono_r 2 1 k ltac:(lia) h). Qed.

Lemma later h : phase h -> exists k,1<=k /\ 2^k mod 10=h /\ (2^k=16 \/ 32<=2^k).
Proof.
  intros [-> | [-> | [-> | ->]]];[exists 5|exists 6|exists 7|exists 4];vm_compute;lia.
Qed.

Lemma available m i x : m=16 \/ 32<=m -> x<10 -> present m i (20+x).
Proof. intros d l. apply member. destruct i;cbn [lo hi];lia. Qed.

Theorem reduction q w : distinct q w <-> safe q w.
Proof.
  split.
  - intros ok h hh i j x y lx ly e.
    destruct (later h hh) as [k [pk [<- b]]].
    pose proof (available _ i _ b lx) as u. pose proof (available _ j _ b ly) as v.
    apply (ok k pk i j _ _ u v).
    apply (proj2 (exchange _ _ _ _ _ _ _ (growing k pk) u v)).
    replace ((20+x) mod 10) with x by (pose proof (Nat.mod_unique (20+x) 10 2 x lx ltac:(lia));lia).
    replace ((20+y) mod 10) with y by (pose proof (Nat.mod_unique (20+y) 10 2 y ly ltac:(lia));lia).
    exact e.
  - intros ok k pk i j x y u v e.
    exact (ok _ (cycle k pk) i j _ _ (Nat.mod_upper_bound x 10 ltac:(lia))
       (Nat.mod_upper_bound y 10 ltac:(lia)) (proj1 (exchange w q _ _ _ _ _ (growing _ pk) u v) e)).
Qed.
