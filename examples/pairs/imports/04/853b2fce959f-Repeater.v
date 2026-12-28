From Stdlib Require Import List Arith Lia Bool PeanoNat.
Require Import SignalTable ExchangeRule Hint Lost.
Import ListNotations.

Lemma add_period p f : repeats p f -> forall c b j, f c (b+p*j)=f c b.
Proof.
  intros R c b j. induction j;[rewrite Nat.mul_0_r,Nat.add_0_r;easy|].
  rewrite Nat.mul_succ_r,Nat.add_assoc,R;easy.
Qed.
Lemma by_mod p f : 0<p -> repeats p f -> forall c b,f c b=f c (b mod p).
Proof.
  intros P R c b. pose proof (Nat.div_mod b p ltac:(lia)).
  pose proof (add_period p f R c (b mod p) (b/p)) as E.
  replace (b mod p+p*(b/p)) with b in E by lia;easy.
Qed.
Lemma ban h f p :
  answers hidden (use h f) -> repeats p f -> 0<p ->
  forall i, f (h 14) i <> f (h 46) 1.
Proof.
  intros A R P i. pose proof (proj2 (necessary _ _ A) (i+p*12) ltac:(lia) eq_refl) as F.
  change (f (h 14) (i+p*12)<>f (h 46) 1) in F. rewrite (add_period _ _ R) in F;easy.
Qed.
Lemma forced h m p : clock hidden h m p -> 0<p ->
   repeatable h /\ 3<=m /\ (m=3 -> h 14<>h 91).
Proof.
  intros C P. pose proof (needed _ _ (has_clock _ _ _ _ C)) as [U V].
  destruct C as [f [B [A R]]].
  pose proof (ban _ _ _ A R P) as F.
  split;[split;[easy|intro E;specialize (F 1);rewrite E in F;easy]|].
  split;[easy|]. intros -> E.
  pose proof (need _ _ 14 10 14 11 A ltac:(unfold wires;cbn [In];intuition) eq_refl) as X.
  pose proof (need _ _ 14 10 91 1 A ltac:(unfold wires;cbn [In];intuition) eq_refl) as Y.
  pose proof (need _ _ 14 11 91 1 A ltac:(unfold wires;cbn [In];intuition) eq_refl) as Z.
  unfold use in X,Y,Z. rewrite <-E in Y,Z.
  pose proof (F 1). pose proof (F 10). pose proof (F 11).
  pose proof (B (h 14) 1). pose proof (B (h 14) 10).
  pose proof (B (h 14) 11). pose proof (B (h 46) 1). lia.
Qed.

Definition three : Tag :=
  fun c b=>nth (b mod 8) (if c then [2;1;1;2;1;2;2;1] else [1;0;1;2;0;2;0;1]) 0 mod 3.
Definition four : Tag :=
  fun c b=>nth (b mod 6) (if c then [3;2;2;3;3;0] else [0;1;2;3;0;1]) 0 mod 4.

Lemma cheap s : clock hidden (form s false false) 3 8.
Proof.
  exists three. split;[intros c b;apply Nat.mod_upper_bound;lia|]. split.
  - apply good;[destruct s;vm_compute;reflexivity|].
    intros b _ _. change (three true b<>three false 1).
    unfold three. pose proof (Nat.mod_upper_bound b 8 ltac:(lia)).
    remember (b mod 8) as i.
    do 8 (destruct i as [|i];[vm_compute;discriminate|]). lia.
  - intros c b. unfold three. rewrite Nat.Div0.add_mod,Nat.Div0.mod_same,Nat.add_0_r,Nat.Div0.mod_mod;easy.
Qed.
Lemma regular s v : clock hidden (form s false v) 4 6.
Proof.
  exists four. split;[intros c b;apply Nat.mod_upper_bound;lia|]. split.
  - apply good;[destruct s,v;vm_compute;reflexivity|].
    intros b _ _. change (four true b<>four false 1).
    unfold four. pose proof (Nat.mod_upper_bound b 6 ltac:(lia)).
    remember (b mod 6) as i.
    do 6 (destruct i as [|i];[vm_compute;discriminate|]). lia.
  - intros c b. unfold four. rewrite Nat.Div0.add_mod,Nat.Div0.mod_same,Nat.add_0_r,Nat.Div0.mod_mod;easy.
Qed.

Lemma side a b c : a<>b -> b<>c -> xorb c a=false.
Proof. destruct a,b,c;easy. Qed.
Lemma cheap_shape h : economical h -> shape h=form (whereAt h 27) false false.
Proof.
  intros [[P R] E]. rewrite (normal _ P). unfold whereAt.
  rewrite (side _ _ _ (proj1 P) R), (side _ _ _ (proj1 P) E).
  easy.
Qed.
Lemma short h : economical h -> clock hidden h 3 8.
Proof. intro C. apply roll. rewrite (cheap_shape h C). apply cheap. Qed.
Lemma wider h : repeatable h -> clock hidden h 4 6.
Proof.
  intros [P R]. apply roll. rewrite (normal _ P).
  unfold whereAt. rewrite (side _ _ _ (proj1 P) R). apply regular.
Qed.
Definition cycling h m := exists p, 0<p /\ clock hidden h m p.
Lemma more h m p q : clock hidden h m p -> m<=q -> clock hidden h q p.
Proof.
  intros [f [B T]] L. exists f. split;[intros c b;specialize (B c b);lia|easy].
Qed.
Theorem period_price h m :
 cycling h m <-> (economical h /\ 3<=m) \/ (repeatable h /\ 4<=m).
Proof.
  split.
  - intros [p [P C]]. destruct (forced _ _ _ C P) as [A [B D]].
    destruct (Nat.eq_dec m 3);[left;unfold economical;auto|right;split;[easy|lia]].
  - intros [[C H]|[C H]].
    + exists 8;split;[lia|exact (more _ _ _ _ (short _ C) H)].
    + exists 6;split;[lia|exact (more _ _ _ _ (wider _ C) H)].
Qed.
