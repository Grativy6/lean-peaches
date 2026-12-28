From Stdlib Require Import ZArith Lia List Bool Arith MSets.MSetPositive.
Require FlatRoster DeeperRows RowScale.
Import ListNotations.
Require Import ResidueRow TurnsScreen LiftLabels LabelProgram.
Require Import AllExponents FiniteDivisors FixedDivisors.
Local Open Scope nat_scope.
Local Open Scope bool_scope.

Inductive quiz : Type := done (r:nat) | ask (d:nat) (yes no:quiz).
Fixpoint answer b T := match T with
  | done r => r
  | ask d y n => if asks b d then answer b y else answer b n end.
Fixpoint depth T := match T with
  | done _ => 0
  | ask _ y n => S (Nat.max (depth y) (depth n)) end.
Fixpoint path b T := match T with
  | done _ => []
  | ask d y n => d::(if asks b d then path b y else path b n) end.
Fixpoint cap T := match T with
  | done _ => 0
  | ask d y n => Nat.max d (Nat.max (cap y) (cap n)) end.
Definition valid m T := forall b,observed m b -> answer b T=b mod m.
Definition six :=
  ask 2
    (ask 4
      (ask 8
        (ask 16 (ask 32 (ask 3 (done 0) (done 32)) (done 16)) (done 8))
        (ask 3 (done 12) (done 4)))
      (ask 3 (done 6) (ask 5 (done 10) (ask 7 (done 14) (done 2)))))
    (ask 3
      (ask 9 (done 9) (ask 5 (done 15) (done 3)))
      (ask 5 (done 5) (ask 7 (done 7) (ask 11 (done 11) (ask 13 (done 13) (done 1)))))).

Lemma follow b c T (h:forall d, In d (path b T) -> asks b d=asks c d) :
    answer b T=answer c T.
Proof.
  induction T as [r|d y Y n N];[easy|]. cbn [path] in h;cbn [answer].
  rewrite <-(h d (or_introl eq_refl)).
  destruct (asks b d);[apply Y|apply N];intros q m;apply h;right;exact m.
Qed.
Lemma track b T : length (path b T)<=depth T /\ forall d,In d (path b T) -> d<=cap T.
Proof.
  induction T as [r|d y Y n N];[cbn [depth path length In];intuition lia|].
  destruct Y as [a b0], N as [c e].
  cbn [path cap depth length];destruct (asks b d);split;try lia;
    intros q [<-|m];try lia;[specialize (b0 q m)|specialize (e q m)];lia.
Qed.
Lemma from_tree m T (ok:valid m T) : resolves m (cap T).
Proof.
  intros b c u v h;rewrite <-(ok _ u),<-(ok _ v). apply follow.
  intros d a;apply same_query,h;exact (proj2 (track b T) d a).
Qed.

Lemma forced m T (large:32<m) (ok:valid m T) : incl firstSix (path 1 T).
Proof.
  intros d l. destruct (in_dec Nat.eq_dec d (path 1 T));[easy|].
  destruct (pair _ _ _ large (proj1 (forallb_forall _ _) test6 d l)) as [a [b [ne t]]].
  exfalso;apply ne. rewrite <-(ok _ a),<-(ok _ b). apply follow.
  intros q m';apply same_query,t;congruence.
Qed.
Lemma table : depth six=6 /\ forallb (fun r => (answer r six=?r) &&
    forallb (fun d=>existsb (Nat.eqb d) eleven) (path r six)) tags=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem adaptive m (t:tight m) (paid:baseDiv m) : valid m six.
Proof.
  intros b h. pose proof (proj1 (forallb_forall _ _) (proj2 table) (b mod m)
    (proj2 (in_tags _) (t b h))) as u.
  rewrite andb_true_iff,Nat.eqb_eq,forallb_forall in u.
  destruct u as [x f].
  transitivity (answer (b mod m) six);[symmetry;apply follow|easy].
  intros d k;symmetry;apply read_mod. apply all_tests in paid;apply paid,lookup,f;easy.
Qed.
Theorem price_tree m k (large:32<m) (t:tight m) :
    (exists T, valid m T /\ depth T<=k) <-> baseDiv m /\ 6<=k.
Proof.
  split.
  - intros [T [ok bound]]. split.
    + exact (necessary _ _ large (from_tree _ _ ok)).
    + assert (nd:NoDup firstSix).
      { assert (E:nodup Nat.eq_dec firstSix=firstSix) by (vm_compute;reflexivity).
        rewrite <-E;apply NoDup_nodup. }
      pose proof (NoDup_incl_length nd (forced _ _ large ok)) as K.
      change (6<=length (path 1 T)) in K. pose proof (proj1 (track 1 T));lia.
  - intros [div hi]. exists six;split;[apply adaptive;easy|rewrite (proj1 table);easy].
Qed.
