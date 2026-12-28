From Stdlib Require Import List Arith Bool Lia.
Require Import CutMenus Score10.
Import ListNotations.
Open Scope bool_scope.

Definition ink r := if r=?1 then 1 else if (r=?3)||(r=?5) then 2 else 0.
Definition trit m i := total ink m i mod 3.
Definition models := [A;B;C].
Definition encode i := match i with A=>0 | B=>1 | C=>2 end.
Definition phases := [2;4;8;6].

Lemma all_rows i : In i models.
Proof. destruct i;cbn;auto. Qed.
Lemma four h : phase h -> In h phases.
Proof. unfold phase. cbn [phases In]. intuition congruence. Qed.
Lemma same i j : encode i=encode j -> i=j.
Proof. destruct i,j;cbn;congruence. Qed.
Lemma clean_test : forallb (fun h=>forallb (fun i=>forallb (fun j=>
    negb (amount ink h i mod 3=?amount ink h j mod 3) || (encode i=?encode j))
      models) models) phases=true.
Proof. vm_compute;reflexivity. Qed.
Theorem one_trit k : 1<=k -> forall i j,trit (2^k) i=trit (2^k) j -> i=j.
Proof.
  intros l i j eq. pose proof (growing k l) as g.
  pose proof (balance ink _ i g) as a. pose proof (balance ink _ j g) as b.
  pose proof (cancel _ _ _ _ _ (eq_trans a (eq_sym b)) eq) as E.
  pose proof (proj1 (forallb_forall _ _) clean_test _ (four _ (cycle k l))) as h.
  pose proof (proj1 (forallb_forall _ _) h _ (all_rows i)) as t.
  pose proof (proj1 (forallb_forall _ _) t _ (all_rows j)) as r.
  cbn beta in r. unfold trit in eq. rewrite E,Nat.eqb_refl in r. cbn [negb orb] in r.
  now apply same,Nat.eqb_eq.
Qed.

Definition price r :=
 match r with 2|3=>1 |4|5=>7 |6|7=>3 |8|9=>9 | _=>0 end.
Definition good h := forallb (fun i=>forallb (fun j=>
   forallb (fun x=>forallb (fun y=>
     negb ((amount price h i+price x) mod 20=?(amount price h j+price y) mod 20)
       || (encode i=?encode j)) (seq 0 10)) (seq 0 10)) models) models.

Lemma all_good : forallb good phases=true.
Proof. vm_compute;reflexivity. Qed.
Theorem works : distinct 20 price.
Proof.
  apply reduction. intros h f i j x y lx ly e.
  pose proof (proj1 (forallb_forall _ _) all_good _ (four _ f)) as a.
  pose proof (proj1 (forallb_forall _ _) a _ (all_rows i)) as b.
  pose proof (proj1 (forallb_forall _ _) b _ (all_rows j)) as c.
  pose proof (proj1 (forallb_forall _ _) c _ (proj2 (in_seq 10 0 x) ltac:(lia))) as d.
  pose proof (proj1 (forallb_forall _ _) d _ (proj2 (in_seq 10 0 y) ltac:(lia))) as z.
  cbn beta in z. rewrite e,Nat.eqb_refl in z. cbn [negb orb] in z.
  now apply same,Nat.eqb_eq.
Qed.

Theorem photo : trit 16 A=1 /\ trit 16 B=2 /\ trit 16 C=0.
Proof. vm_compute;auto. Qed.
Theorem collision :
    present 16 A 0 /\ present 16 B 1 /\ present 16 C 3 /\
    after ink 16 A 0 mod 3=1 /\ after ink 16 B 1 mod 3=1 /\ after ink 16 C 3 mod 3=1.
Proof.
  repeat rewrite member. cbn [lo hi]. repeat split;try lia;vm_compute;reflexivity.
Qed.
Theorem old_fails : ~distinct 3 ink.
Proof.
  intros h. destruct collision as [a [b [_ [u [v _]]]]].
  discriminate (h 4 ltac:(lia) A B 0 1 a b (eq_trans u (eq_sym v))).
Qed.

Theorem complete k : 1<=k -> forall i j,
   total price (2^k) i mod 20=total price (2^k) j mod 20 -> i=j.
Proof.
  intros h i j e.
  assert (Z:forall s, present (2^k) s 0).
  { intro s. apply member. pose proof (growing k h). destruct s;cbn [lo hi];lia. }
  assert (eq:forall s,after price (2^k) s 0=total price (2^k) s).
  { intro s. pose proof (put_back price 0 _ (clean _ _ (clean _ _ (seq_NoDup _ _))) (Z s)) as a.
    change (after price (2^k) s 0+0=total price (2^k) s) in a. lia. }
  apply (works k h _ _ _ _ (Z i) (Z j)). now rewrite !eq.
Qed.
