(* A full-period table certified by the #083 tree. Two short
   patterns identify a phase modulo half the period. *)
From Stdlib Require Import ZArith List Arith Lia Bool.
Require PriceKit Roster.

Open Scope Z_scope.
Definition sites := Roster.base 14 12.
Definition has (xs:list Z) x := existsb (Z.eqb (x mod 32768)) xs.
Definition on x := has sites x=true.
Definition flash n := PriceKit.shows 14 12 0 n.

Theorem read n : flash n <-> on (Z.of_nat n).
Proof.
  unfold on,has. rewrite existsb_exists.
  set (r:=(n mod PriceKit.span 14 12)%nat).
  assert (E:Z.of_nat n mod 32768=Z.of_nat r).
  { unfold r. rewrite Nat2Z.inj_mod. f_equal. }
  rewrite E. split.
  - intro H. exists (Z.of_nat r). split;[|apply Z.eqb_refl].
    exact (proj2 (proj2 (Roster.before 14 12 ltac:(lia)) (Z.of_nat r))
       (ex_intro _ n (conj H eq_refl))).
  - intros (x&I&Q). apply Z.eqb_eq in Q; subst x.
    destruct (proj1 (proj2 (Roster.before 14 12 ltac:(lia)) (Z.of_nat r)) I) as (m&M&N).
    apply Nat2Z.inj in N. unfold flash,PriceKit.shows. rewrite <-M.
    exact (PriceKit.stable 14 12 ltac:(lia) n m (eq_sym N)).
Qed.

Definition check xs x :=
  (Bool.eqb (has xs (x+17)) (x mod 16384 =? 12) &&
   Bool.eqb (has xs (x+3)) (x mod 16384 =? 8203) &&
   Bool.eqb (has xs (x+16384)) (negb ((x mod 16384 =? 10248) || (x mod 16384 =? 13319))))%bool.
Lemma tab : forallb (check sites) sites=true.
Proof. vm_compute;reflexivity. Qed.
Lemma constants : on 12 /\ on 16396 /\ on 8203 /\ on 24587 /\ on 10248 /\ on 29703.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma push p n d : p<>0 -> (n mod p+d) mod p=(n+d) mod p.
Proof.
  intro P. rewrite (Z.add_mod n d p), (Z.add_mod (n mod p) d p),Z.mod_mod by lia. reflexivity.
Qed.
Lemma reduce n : (n mod 32768) mod 16384=n mod 16384.
Proof.
  rewrite (Z.mod_eq n 32768) by lia.
  replace (n-32768*(n/32768)) with (n+(-(2*(n/32768)))*16384) by ring. apply Z_mod_plus_full.
Qed.
Lemma halves n : n mod 32768=n mod 16384 \/ n mod 32768=n mod 16384+16384.
Proof.
  rewrite <-(reduce n). set (x:=n mod 32768).
  pose proof (Z.mod_pos_bound n 32768 ltac:(lia));fold x in H.
  destruct (Z_lt_ge_dec x 16384).
  - left. now rewrite Z.mod_small by lia.
  - right. replace x with ((x-16384)+1*16384) at 2 by ring. rewrite Z_mod_plus_full,Z.mod_small by lia. lia.
Qed.
Lemma tagged n : on n ->
 (on (n+17) <-> n mod 16384=12) /\ (on (n+3) <-> n mod 16384=8203) /\
 (on (n+16384) <-> ~(n mod 16384=10248 \/ n mod 16384=13319)).
Proof.
  intro O. unfold on,has in O. apply existsb_exists in O as (x&I&E).
  apply Z.eqb_eq in E. subst x. pose proof tab as T.
  apply forallb_forall with (x:=n mod 32768) in T;[|exact I].
  unfold check,has in T. rewrite !push,!reduce in T by lia.
  rewrite !Bool.andb_true_iff,!Bool.eqb_true_iff in T.
  unfold on,has. destruct T as [[A B] C]. rewrite A,B,C.
  rewrite Bool.negb_true_iff,Bool.orb_false_iff,!Z.eqb_eq,!Z.eqb_neq. tauto.
Qed.

Lemma congr n r (E:n mod 32768=r mod 32768) : on n <-> on r.
Proof. unfold on,has. now rewrite E. Qed.

Lemma tag17 n : on n /\ on (n+17) <-> n mod 16384=12.
Proof.
  split;[intros [H Q];exact (proj1 (proj1 (tagged n H)) Q)|].
  intro A. assert (H:on n).
  { destruct constants as [U [V _]].
    destruct (halves n) as [E|E];rewrite A in E.
    - exact (proj2 (congr n 12 E) U).
    - exact (proj2 (congr n 16396 E) V). }
  split;[assumption|exact (proj2 (proj1 (tagged n H)) A)].
Qed.

Lemma tag3 n : on n /\ on (n+3) <-> n mod 16384=8203.
Proof.
  split;[intros [H Q];exact (proj1 (proj1 (proj2 (tagged n H))) Q)|].
  intro A. assert (H:on n).
  { destruct constants as [_ [_ [U [V _]]]].
    destruct (halves n) as [E|E];rewrite A in E.
    - exact (proj2 (congr n 8203 E) U).
    - exact (proj2 (congr n 24587 E) V). }
  split;[assumption|exact (proj2 (proj1 (proj2 (tagged n H))) A)].
Qed.

Lemma turn n : on (n+16384+16384) <-> on n.
Proof.
  apply congr. replace (n+16384+16384) with (n+1*32768) by ring. apply Z_mod_plus_full.
Qed.
Lemma opposite n : (on n <-> on (n+16384)) <->
    ~(n mod 16384=10248 \/ n mod 16384=13319).
Proof.
  destruct (Bool.bool_dec (has sites n) true) as [H|H].
  - change (on n) in H. pose proof (proj2 (proj2 (tagged n H))). tauto.
  - change (~on n) in H. destruct (Bool.bool_dec (has sites (n+16384)) true) as [F|F].
    + change (on (n+16384)) in F. pose proof (proj2 (proj2 (tagged _ F))) as J.
      rewrite turn in J.
      replace (n+16384) with (n+1*16384) in J by ring. rewrite Z_mod_plus_full in J. tauto.
    + change (~on (n+16384)) in F.
      assert (T:~(n mod 16384=10248 \/ n mod 16384=13319)).
      { destruct constants as (_&_&_&_&L&R). intros [A|A];destruct (halves n) as [E|E];rewrite A in E.
        - exact (H (proj2 (congr n 10248 E) L)).
        - apply F. refine (proj2 (congr _ 10248 _) L).
          rewrite <- (push 32768 n 16384 ltac:(lia)),E. reflexivity.
        - apply F. refine (proj2 (congr _ 29703 _) R).
          rewrite <- (push 32768 n 16384 ltac:(lia)),E. reflexivity.
        - exact (H (proj2 (congr n 29703 E) R)). }
      tauto.
Qed.
