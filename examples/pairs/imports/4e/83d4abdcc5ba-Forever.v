(* Transfer from a certificate at a fixed common depth B to every
   finer reading. The two-way sum then recovers the coarser levels. *)
From Stdlib Require Import Arith PeanoNat ZArith List Lia.
Require Import PublicCounter TwinLag OddSpacing AddressSum BranchCount.
Require Roster PriceKit.

Definition checked k m j B c :=
  forallb (fun i=>match forest k m B (Z.of_nat i*unit j)%Z with
                  | Some d=>Nat.eqb d c
                  | None=>false end) (seq 0 (pow (B-j))).

Definition holds k j B c := forall b y, B<=b -> (unit j | y)%Z -> total k b y=c.

Lemma reconstruct j B y (W:j<=B) (D:(unit j|y)%Z) :
  exists i,i<pow (B-j) /\ (unit B|y-Z.of_nat i*unit j)%Z.
Proof.
  destruct D as [d ->]. set (v:=unit (B-j)). pose proof (positive (B-j)) as P.
  fold v in P. pose proof (Z.mod_pos_bound d v P) as A.
  exists (Z.to_nat (d mod v)). split.
  - unfold v,unit in A |- *. lia.
  - assert (E:unit B=(v*unit j)%Z).
    { unfold v,unit,pow. rewrite <-Nat2Z.inj_mul,<-Nat.pow_add_r. now rewrite Nat.sub_add. }
    rewrite E,Z2Nat.id by lia. exists (d/v)%Z. rewrite Z.mod_eq by lia. ring.
Qed.

Theorem higher k m j B c (M:Nat.log2 k=S m) (A:block m<=k) (L:k<2*block m)
    (W:j<=B) (C:checked k m j B c=true) : holds k j B c.
Proof.
  intros b y P D. destruct (reconstruct _ _ _ W D) as (i&I&E).
  unfold checked in C. rewrite forallb_forall in C.
  specialize (C i ltac:(apply in_seq;lia)).
  destruct (forest k m B (Z.of_nat i*unit j)%Z) eqn:F;[|discriminate].
  apply Nat.eqb_eq in C;subst n. exact (all_rows k m B _ c M A L F b y P E).
Qed.

Lemma down k j B c (K:0<k) (L:j<=B) (H:holds k j (S B) c) : holds k j B c.
Proof.
  intros b y P D. destruct (Nat.eq_dec b B) as [->|Q];[|apply H;[lia|exact D]].
  pose proof (fork k B y K) as E. rewrite (H _ y (Nat.le_refl _) D) in E.
  assert (J:(unit j | y+unit B)%Z) by (apply Z.divide_add_r;[assumption|now apply shrink]).
  rewrite (H _ _ (Nat.le_refl _) J) in E. lia.
Qed.

Theorem forever k m j B c (K:0<k) (M:Nat.log2 k=S m) (A:block m<=k) (L:k<2*block m)
    (W:j<=B) (C:checked k m j B c=true) : holds k j j c.
Proof.
  pose proof (higher k m j B c M A L W C) as E. clear C.
  induction W as [|B W ih];[exact E|]. apply ih. now apply down.
Qed.

Lemma count_at k j c (K:0<k) (H:holds k j j c) b y (B:j<=b) (D:Nat.divide (pow j) y) :
   Roster.size k b b y=c.
Proof.
  unfold Roster.size. rewrite PriceKit.diagonal by assumption. rewrite reduce.
  apply H;[exact B|]. destruct D as [r ->]. rewrite Nat2Z.inj_mul.
  exists (Z.of_nat r). reflexivity.
Qed.

Theorem fourteen : holds 14 12 12 60.
Proof. apply (forever 14 2 12 12 60);vm_compute;auto;lia. Qed.
Theorem three : holds 3 6 6 17.
Proof. apply (forever 3 0 6 6 17);vm_compute;auto;lia. Qed.
Theorem seven : holds 7 9 9 167.
Proof. apply (forever 7 1 9 12 167);vm_compute;auto;lia. Qed.
Theorem eighteen : holds 18 10 10 168.
Proof. apply (forever 18 3 10 12 168);vm_compute;auto;lia. Qed.
