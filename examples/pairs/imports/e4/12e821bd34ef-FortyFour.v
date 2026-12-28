(* The first split and the next address supply two sound loss
   certificates. We need no premise about uninspected branches. *)
From Stdlib Require Import List Arith ZArith Lia Bool.
Require Import DepthWords.
Import ListNotations.
Open Scope Z_scope.
Definition red x :=
  (x mod 32=14 \/ x mod 32=27) /\ x mod 128<>59 /\ x mod 128<>78.
Definition fire x q := charge x q=2%nat.
Definition gap x := red x \/ exists q,(8<=q)%nat /\ fire x q.
Definition entry x := x mod 128=47.
Definition first x := forall i:nat,(i<44)%nat -> ~red (x+Z.of_nat i).
Definition clear x := forall i:nat,(i<44)%nat ->
   ~red (x+Z.of_nat i) /\ forall q,(8<=q)%nat -> ~fire (x+Z.of_nat i) q.
Definition quick x := entry x /\ ~fire (x+12) 9 /\
   forall q,(8<=q<=70)%nat -> ~fire (x+31) q.

Lemma direct x : red x <->
   x mod 128=14 \/ x mod 128=27 \/ x mod 128=46 \/
   x mod 128=91 \/ x mod 128=110 \/ x mod 128=123.
Proof.
  unfold red. pose proof (Z.rem_mul_r x 32 4 ltac:(lia) ltac:(lia)) as E.
  change (32*4) with 128 in E.
  pose proof (Z.mod_pos_bound x 32 ltac:(lia)).
  pose proof (Z.mod_pos_bound (x/32) 4 ltac:(lia)). lia.
Qed.
Definition following r :=
  if r<=?14 then 14 else if r<=?27 then 27 else if r<=?46 then 46 else
  if r<=?91 then 91 else if r<=?110 then 110 else if r<=?123 then 123 else 142.

Lemma step x : exists i:Z, 0<=i<=44 /\ red (x+i) /\
   (i=44 -> entry x).
Proof.
  set (r:=x mod 128). pose proof (Z.mod_pos_bound x 128 ltac:(lia)) as E. fold r in E.
  pose proof (Z.div_mod x 128 ltac:(lia)) as R. fold r in R.
  assert (A:r<=following r<=r+44 /\ (following r=r+44 -> r=47) /\
     (following r=14 \/ following r=27 \/ following r=46 \/ following r=91 \/
      following r=110 \/ following r=123 \/ following r=142)).
  { unfold following. repeat match goal with
    | |- context [if ?x <=? ?y then _ else _] =>
      let D:=fresh in destruct (x<=?y) eqn:D;
      [apply Z.leb_le in D|apply Z.leb_gt in D]
    end;lia. }
  exists (following r-r). split;[lia|]. split;[|unfold entry;fold r;lia].
  apply direct.
  replace (x+(following r-r)) with (following r+x/128*128) by nia.
  rewrite Z.mod_add by lia.
  destruct A as [_ [_ A]].
  destruct A as [A|[A|[A|[A|[A|[A|A]]]]]];rewrite A;vm_compute;tauto.
Qed.
Lemma walk s : exists k:nat, (s<=k<s+45)%nat /\ red (Z.of_nat k).
Proof.
  destruct (step (Z.of_nat s)) as [i [I [A B]]].
  exists (s+Z.to_nat i)%nat. rewrite Nat2Z.inj_add,Z2Nat.id by lia. split;[lia|exact A].
Qed.
Lemma initial x : first x <-> entry x.
Proof.
  split.
  - intro H. destruct (step x) as [i [I [A B]]]. apply B.
    destruct (Z.eq_dec i 44);[easy|]. exfalso.
    apply (H (Z.to_nat i) ltac:(lia)). now rewrite Z2Nat.id by lia.
  - unfold entry. intros E i L. apply (proj2 (not_iff_compat (direct _))).
    rewrite Z.add_mod by lia. rewrite E. rewrite (Z.mod_small (Z.of_nat i)) by lia. rewrite Z.mod_small by lia. lia.
Qed.

Definition pays a := ((Nat.leb 8 (whenAt a)) && (Nat.leb (whenAt a) 70))%bool.
Definition implied a b :=
   (pays b && Nat.leb (width b) (width a) && hits (tail a+19) b)%bool.
Definition route a :=
  (Nat.leb 7 (width a) &&
   (((tail a mod 128=?78) && pays a) ||
    ((tail a mod 128=?59) && (Nat.eqb (whenAt a) 9 || existsb (implied a) book))))%bool.
Lemma rules : forallb route book=true.
Proof. vm_compute;reflexivity. Qed.
Lemma open_row x q : fire x q <->
    exists a,In a book /\ whenAt a=q /\ x mod size (width a)=tail a.
Proof.
  unfold fire,charge. rewrite same.
  assert (E:(if marked x q then 2%nat else 0%nat)=2%nat <-> marked x q=true)
    by (destruct (marked x q);intuition discriminate).
  rewrite E. unfold marked. rewrite existsb_exists. unfold hits.
  split;intros [a [A B]];exists a;split;[exact A| |exact A|].
  - now rewrite andb_true_iff,Nat.eqb_eq,Z.eqb_eq in B.
  - now rewrite andb_true_iff,Nat.eqb_eq,Z.eqb_eq.
Qed.
Lemma stable_low x y w j : x mod size w=y mod size w ->
    (x+j) mod size w=(y+j) mod size w.
Proof.
  intro E. pose proof (pos w). rewrite (Z.add_mod x),(Z.add_mod y) by lia.
  now rewrite E.
Qed.
Lemma send x a b : In b book -> x mod size (width a)=tail a ->
   implied a b=true -> (8<=whenAt b<=70)%nat /\ fire (x+19) (whenAt b).
Proof.
  unfold implied,pays,hits. rewrite !andb_true_iff,!Nat.leb_le,Z.eqb_eq.
  intros B A [[[X Y] W] U]. split;[lia|]. apply open_row.
  exists b. split;[exact B|]. split;[easy|].
  assert (E:x mod size (width a)=tail a mod size (width a)).
  { rewrite <-A,Z.mod_mod by (pose proof (pos (width a));lia). easy. }
  rewrite (stable_low _ _ _ _ (less _ _ _ _ W E));exact U.
Qed.

Theorem move x q : fire x q ->
  (x mod 128=78 /\ (8<=q<=70)%nat) \/
  (x mod 128=59 /\ (q=9%nat \/ exists r,(8<=r<=70)%nat /\ fire (x+19) r)).
Proof.
  rewrite open_row. intros [a [I [<- A]]].
  pose proof rules as K. rewrite forallb_forall in K. specialize (K a I).
  unfold route,pays in K.
  rewrite andb_true_iff,Nat.leb_le,orb_true_iff,!andb_true_iff,!Z.eqb_eq,
     !Nat.leb_le,orb_true_iff,Nat.eqb_eq,existsb_exists in K.
  destruct K as [W [B|[T [V|[b [J Y]]]]]].
  - left. destruct B as [B U]. split;[|exact U]. rewrite <-A in B.
    now rewrite Z.mod_mod_divide in B by (apply (small 7);lia).
  - right. split;[|now left]. rewrite <-A in T.
    now rewrite Z.mod_mod_divide in T by (apply (small 7);lia).
  - right. split.
    + rewrite <-A in T. now rewrite Z.mod_mod_divide in T by (apply (small 7);lia).
    + right. exists (whenAt b). exact (send _ _ _ J A Y).
Qed.

Lemma positions x i : entry x -> (i<44)%nat ->
   (x+Z.of_nat i) mod 128=47+Z.of_nat i.
Proof.
  unfold entry. intros E L. rewrite Z.add_mod by lia. rewrite E.
  rewrite (Z.mod_small (Z.of_nat i)),Z.mod_small by lia. easy.
Qed.
Theorem reduce x : clear x <-> quick x.
Proof.
  split.
  - intro C. split.
    + apply initial. intros i I. exact (proj1 (C i I)).
    + split.
      * exact (proj2 (C 12%nat ltac:(lia)) 9%nat ltac:(lia)).
      * intros q Q. exact (proj2 (C 31%nat ltac:(lia)) q ltac:(lia)).
  - intros [E [odd even]] i L. split;[exact (proj2 (initial x) E i L)|].
    intros q Q T. pose proof (positions x i E L) as M.
    destruct (move _ _ T) as [[A B]|[A [B|[r [R F]]]]].
    + apply (even q B). now replace 31 with (Z.of_nat i) by lia.
    + subst q. apply odd. now replace 12 with (Z.of_nat i) by lia.
    + apply (even r R). now replace (x+31) with (x+Z.of_nat i+19) by lia.
Qed.

Lemma paid_once x q : fire x q -> marked x q=true.
Proof.
  unfold fire,charge. rewrite same. destruct (marked x q);intuition discriminate.
Qed.
Lemma no_row x : existsb (hits x) book=false -> forall r,~fire x r.
Proof.
  intros H r A. apply paid_once in A. unfold marked in A.
  apply existsb_exists in A. destruct A as [a [I T]]. apply andb_true_iff in T.
  enough (X:existsb (hits x) book=true) by congruence.
  apply existsb_exists. exists a. tauto.
Qed.
Lemma clear_test x : entry x -> ~fire (x+12) 9 -> existsb (hits (x+31)) book=false ->
   clear x.
Proof.
  intros T J P. apply reduce. split;[easy|]. split;[easy|].
  intros q Q. apply no_row. exact P.
Qed.
Lemma evaluated x q : charge x q=tag x q.
Proof. unfold charge,tag;now rewrite same. Qed.
Lemma hold x y : x mod size 76=y mod size 76 -> clear x -> clear y.
Proof.
  intros K H. apply reduce in H. apply reduce. destruct H as [E [A B]].
  assert (P:entry y).
  { change (y mod size 7=47). rewrite <-(less x y 7%nat 76%nat ltac:(lia) K). exact E. }
  split;[exact P|]. split.
  - unfold fire in *. rewrite evaluated,<- (determine _ _ (stable_low _ _ _ 12 K)).
    now rewrite <-evaluated.
  - intros q Q. specialize (B q Q). unfold fire in *.
    rewrite evaluated,<- (determine _ _ (stable_low _ _ _ 31 K)). now rewrite <-evaluated.
Qed.

Definition enough p := forall s t:nat,
  Z.of_nat s mod size p=Z.of_nat t mod size p ->
    (clear (Z.of_nat s) <-> clear (Z.of_nat t)).
Theorem price p : enough p <-> (76<=p)%nat.
Proof.
  split.
  - intro T. destruct (le_dec 76 p) as [L|L];[easy|exfalso].
    set (x:=7699581298329487665199). set (y:=x+size 75).
    specialize (T (Z.to_nat x) (Z.to_nat y)).
    rewrite !Z2Nat.id in T by (unfold x,y;pose proof (pos 75);lia).
    assert (K:x mod size p=y mod size p) by (apply (less _ _ _ 75);[lia|vm_compute;reflexivity]).
    assert (A:clear x) by (apply clear_test;vm_compute;reflexivity||discriminate).
    pose proof (proj1 (T K) A) as C. apply reduce in C.
    apply (proj2 (proj2 C) 70%nat ltac:(lia)). vm_compute. reflexivity.
  - intros L s t E. split;apply hold;apply (less _ _ _ p L);auto.
Qed.
