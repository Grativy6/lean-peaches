(* Signed grid, checked against the natural count and evaluated by
   updating a finite prefix of a Pascal row for the worked example. *)
From Stdlib Require Import List ZArith PeanoNat Arith Lia.
Require Import PublicCounter ShiftedRow TwinLag OddSpacing.
Require RowScale.
Import ListNotations.
Open Scope nat_scope.

Definition natural k n q t :=
  RowScale.ways n k + t*(RowScale.ways (n+q) k - RowScale.ways n k).
Lemma growth k n q : RowScale.ways n k<=RowScale.ways (n+q) k.
Proof.
  induction q as [|q I];[now rewrite Nat.add_0_r|].
  rewrite Nat.add_succ_r. destruct k;[apply Nat.le_refl|rewrite RowScale.legal;lia].
Qed.
Theorem forecast_ok k n q t : forecast k n q t=Z.of_nat (natural k n q t).
Proof.
  unfold natural,forecast,step. rewrite !read_row,Nat2Z.inj_add,Nat2Z.inj_mul,Nat2Z.inj_sub
    by apply growth. ring.
Qed.
Lemma agreement x y d :
  (unit d|Z.of_nat y-Z.of_nat x)%Z <-> x mod pow d=y mod pow d.
Proof.
  pose proof (power d) as P. unfold unit. split.
  - intros [c C]. apply Nat2Z.inj. rewrite !Nat2Z.inj_mod.
    replace (Z.of_nat y) with (Z.of_nat x+c*Z.of_nat (pow d))%Z by lia.
    now rewrite Z_mod_plus_full.
  - intro H. apply (f_equal Z.of_nat) in H. rewrite !Nat2Z.inj_mod in H.
    exists (Z.of_nat y/Z.of_nat (pow d)-Z.of_nat x/Z.of_nat (pow d))%Z.
    rewrite !Z.mod_eq in H by lia. nia.
Qed.
Theorem fits_ok k n q t d :
  fits k n q t d <-> natural k n q t mod pow d=RowScale.ways (n+q*t) k mod pow d.
Proof. unfold fits,difference. rewrite read_row,forecast_ok. apply agreement. Qed.

Lemma one n : RowScale.ways n 1=n+1.
Proof. destruct n;[reflexivity|]. pose proof (RowScale.middle n);lia. Qed.
Lemma straight k n q t (K:k<=1) :
    forecast k n q t=row (n+q*t) (S k).
Proof.
  rewrite forecast_ok,read_row. f_equal. unfold natural.
  destruct k as [|[|j]];[cbn [RowScale.ways];nia|rewrite !one;nia|lia].
Qed.

Fixpoint add_near (p:Z) (xs:list Z) :=
  match xs with []=>[] | x::ys=>(p+x)%Z::add_near x ys end.
Fixpoint table n width :=
  match n with
  | O=>repeat 1%Z width
  | S i=>add_near 0%Z (table i width)
  end.
Lemma stay p xs : length (add_near p xs)=length xs.
Proof. revert p;induction xs;intro p;cbn;auto. Qed.
Lemma size n w : length (table n w)=w.
Proof. induction n;cbn [table];[apply repeat_length|now rewrite stay]. Qed.
Lemma at_index j p xs (I:j<length xs) :
    nth j (add_near p xs) 0%Z=(nth j (p::xs) 0%Z+nth j xs 0%Z)%Z.
Proof.
  revert p xs I. induction j as [|j ih];intros p [|x xs] I;cbn [length] in I;try lia.
  - reflexivity.
  - apply ih;lia.
Qed.
Lemma table_ok n w : forall j,j<w -> nth j (table n w) 0%Z=row n (S j).
Proof.
  induction n as [|n ih];intros j I.
  - cbn [table]. revert j I. induction w as [|w A];intros [|j] I;try lia.
    + reflexivity.
    + exact (A j ltac:(lia)).
  - cbn [table]. rewrite at_index by (rewrite size;lia).
    rewrite ih by lia. destruct j as [|j].
    + rewrite !row1. reflexivity.
    + change (nth j (table n w) 0%Z+row n (S (S j))=row n (S (S j))+row n (S j))%Z.
      rewrite ih by lia. ring.
Qed.
Definition value k n := nth k (table n (S k)) 0%Z.
Theorem read k n : value k n=row n (S k).
Proof. apply table_ok;lia. Qed.
