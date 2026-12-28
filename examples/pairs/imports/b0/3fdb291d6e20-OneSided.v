From Stdlib Require Import Arith Lia.
Require Import RowScale OddArithmetic FalseRows.
Open Scope nat_scope.

Lemma increases k : 0<k -> forall n y, n<y -> ways n k<ways y k.
Proof.
  destruct k as [|k];[lia|]. intros hk n y hy.
  assert (step_up : forall j, ways j (S k)<ways (S j) (S k)).
  { intro j. rewrite legal. pose proof (larger j 0 k (Nat.le_0_l _)).
    cbn [ways] in *. lia. }
  induction hy;[apply step_up|]. pose proof (step_up m);lia.
Qed.

Lemma odd_copy a b : 0<a -> a<b -> a mod (2*a)=b mod (2*a) ->
    exists q, 0<q /\ b=a*(2*q+1).
Proof.
  intros p h same. rewrite Nat.mod_small in same by lia.
  pose proof (Nat.div_mod b (2*a) ltac:(lia)) as e. rewrite <-same in e.
  exists (b/(2*a)). split.
  - destruct (Nat.eq_dec (b/(2*a)) 0) as [u|u];[rewrite u in e|];lia.
  - rewrite e at 1. ring.
Qed.

Theorem isolate k : 0<k -> forall n y,
  ways n k mod (2*ways n k)=ways y k mod (2*ways n k) -> hit y k -> y=n.
Proof.
  intros hk n y same [_ [p h]]. pose proof (above k n hk) as pos.
  destruct (Nat.lt_trichotomy n y) as [l|[->|l]];[|reflexivity|].
  - destruct (odd_copy (ways n k) (ways y k) ltac:(pose proof (above k n hk);lia)
      (increases _ hk _ _ l) same) as [q [h1 h2]].
    exfalso. exact (fails _ _ q h1 h2 p h).
  - pose proof (increases _ hk _ _ l). rewrite !Nat.mod_small in same by lia. lia.
Qed.

Theorem row_isolates k : 0<k -> forall n y,
  n mod (fac k*(2*ways n k)) = y mod (fac k*(2*ways n k)) -> hit y k -> y=n.
Proof.
  intros hk n y same h. pose proof (above k n hk).
  assert (bound:n<fac k*(2*ways n k)) by (pose proof (fac_pos k);nia).
  rewrite Nat.mod_small in same by lia.
  destruct (Nat.lt_ge_cases y (fac k*(2*ways n k))) as [u|u].
  - rewrite Nat.mod_small in same by lia;lia.
  - pose proof (Nat.div_mod y (fac k*(2*ways n k)) ltac:(lia)) as E.
    rewrite <-same,Nat.add_comm in E.
    destruct (period k (2*ways n k) n _ y E (increases k hk n y ltac:(lia))) as [q [_ Q]].
    apply (isolate k hk n y); [|assumption].
    rewrite Q,(Nat.mul_comm (2*ways n k) q),Nat.Div0.mod_add. reflexivity.
Qed.

Definition compatible k m n y := n mod m=y mod m /\ ways n k mod m=ways y k mod m.
Definition certifies k n (p:nat->Prop) := exists m,
    0<m /\ forall y, compatible k m n y -> p y.

Theorem rejects k : 0<k -> forall n,
    certifies k n (fun y=>~hit y k) <-> ~hit n k.
Proof.
  intro hk. intro n. split.
  - intros [m [_ h]]. apply (h n). now split.
  - intro no. exists (2*ways n k). split;[pose proof (above k n hk);lia|].
    intros y [_ H] good. pose proof (isolate _ hk n y H good). subst. contradiction.
Qed.

Theorem never k : 0<k -> forall n, ~certifies k n (fun y=>hit y k).
Proof.
  intros hk n [m [hm h]].
  destruct (copy k m n 0 hk hm) as [_ [a [b [_ no]]]].
  destruct (h _ (conj a b)) as [_ [p hp]]. exact (no p hp).
Qed.

Lemma small_mod n m q : n mod (m*q) mod m=n mod m.
Proof.
  rewrite Nat.Div0.mod_mul_r,(Nat.mul_comm m _),Nat.Div0.mod_add,Nat.Div0.mod_mod.
  reflexivity.
Qed.

Lemma restrict m q n y : n mod (m*q)=y mod (m*q) -> n mod m=y mod m.
Proof.
  intro h. pose proof (f_equal (fun a=>a mod m) h) as E.
  cbn beta in E. now rewrite !small_mod in E.
Qed.

Inductive Plan :=
| done (b:bool)
| ask (i:nat) (next:nat->nat->Plan).

Fixpoint run k n (p:Plan) :=
  match p with
  | done a => a
  | ask i f => run k n (f (n mod (i+1)) (ways n k mod (i+1)))
  end.

Lemma run_local k n p : certifies k n (fun y=>run k n p=run k y p).
Proof.
  induction p as [a|i f IH].
  - exists 1. split;[lia|]. intros;reflexivity.
  - destruct (IH (n mod (i+1)) (ways n k mod (i+1))) as [m [hm h]].
    exists ((i+1)*m). split;[nia|]. intros y [a b]. cbn [run].
    rewrite <-(restrict _ _ _ _ a),<-(restrict _ _ _ _ b).
    rewrite (Nat.mul_comm (i+1) m) in a,b.
    apply h. exact (conj (restrict _ _ _ _ a) (restrict _ _ _ _ b)).
Qed.

Theorem mimic k : 0<k -> forall n N p,
    exists y, N<=y /\ run k n p=run k y p /\ forall b, ways y k<>2^b.
Proof.
  intros hk n N p. destruct (run_local k n p) as [m [hm h]].
  destruct (copy k m n N hk hm) as [lo [a [b [_ bad]]]].
  exists (later k m n N). split;[lia|]. exact (conj (h _ (conj a b)) bad).
Qed.

Theorem silence k : 0<k -> forall p,
    (forall n, run k n p=true -> hit n k) -> forall n, run k n p=false.
Proof.
  intros hk p sound n. destruct (mimic k hk n 0 p) as [y [_ [h no]]].
  rewrite h. destruct (run k y p) eqn:E;[|reflexivity].
  destruct (sound y E) as [_ [b e]]. exfalso. exact (no b e).
Qed.
