(* Check 45 possible quotients against 90 shared exponent classes.
   Residues use arbitrary-precision binary integers. *)
From Stdlib Require Import Arith PeanoNat ZArith List Lia Bool.
Import ListNotations.
Open Scope Z_scope.

Definition moduli : list Z := [9;25;11;61;73;7;109;13;151].
Definition budget := 16507174258575.
Definition base l u := 201601*u^2+678226*l*u+6735.
Definition scale (n:nat) := 2^Z.of_nat n.
Definition agrees d n u j := (d | base (scale n) u - scale n ^2*j).

Definition choices d := map (fun x => (Z.of_nat x*Z.of_nat x+1357782735) mod d)
                           (seq 0 (Z.to_nat d)).
Definition chart := map (fun d=>(d,choices d)) moduli.
Definition squareTest j e (row:Z*list Z) :=
  let '(d,opts) := row in
  let target := ((114997626769+201601*j)*4^Z.of_nat e) mod d in
  existsb (Z.eqb target) opts.
Definition passesAll j e := forallb (squareTest j e) chart.

Lemma empty :
    forallb (fun h=>forallb (fun e=>negb (passesAll (79+1024*Z.of_nat h) e))
          (seq 0 90)) (seq 0 45)=true.
Proof. vm_compute. reflexivity. Qed.

Lemma rules :
    forallb (fun d=> (1<?d) && (budget mod d =? 0) && (4^90 mod d =? 1)) moduli=true.
Proof. vm_compute. reflexivity. Qed.

Lemma power_one d a (hd:1<d) (step:a mod d=1) q :
    a^Z.of_nat q mod d=1.
Proof.
  induction q.
  - change (1 mod d=1). apply Z.mod_small;lia.
  - rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia.
    rewrite Zmult_mod,IHq,step,Z.mul_1_l. apply Z.mod_small;lia.
Qed.

Lemma cycle d (hd:1<d) (fixed:4^90 mod d=1) n :
    4^Z.of_nat n mod d=4^Z.of_nat (n mod 90) mod d.
Proof.
  pose proof (Nat.div_mod n 90 ltac:(lia)) as part.
  assert (decomp:Z.of_nat n=90*Z.of_nat (n/90)+Z.of_nat (n mod 90)) by lia.
  rewrite decomp at 1.
  rewrite Z.pow_add_r,Z.pow_mul_r by lia.
  rewrite Zmult_mod, (power_one d _ hd fixed),Z.mul_1_l,Z.mod_mod by lia.
  reflexivity.
Qed.

Theorem sound n u j (ok:agrees budget n u j) : passesAll j (n mod 90)=true.
Proof.
  unfold passesAll. apply forallb_forall. intros row in_table.
  unfold chart in in_table. apply in_map_iff in in_table. destruct in_table as [d [eqr hd]].
  subst row. cbv beta iota delta [squareTest] zeta.
  pose proof (proj1 (forallb_forall _ _) rules d hd) as r.
  repeat rewrite andb_true_iff in r.
  destruct r as [[large divides] fixed].
  apply Z.ltb_lt in large. apply Z.eqb_eq in divides,fixed.
  apply Z.mod_divide in divides; [|lia].
  pose proof (Z.divide_trans _ _ _ divides ok) as local.
  set (x:=201601*u+339113*scale n).
  assert (move:(d | x*x+1357782735-(114997626769+201601*j)*4^Z.of_nat n)).
  { destruct local as [z eq]. exists (201601*z).
    assert (sq:4^Z.of_nat n=scale n^2).
    { unfold scale. change ((2^2)^Z.of_nat n=(2^Z.of_nat n)^2).
      rewrite <-!Z.pow_mul_r by lia. rewrite Z.mul_comm;reflexivity. }
    rewrite sq. unfold base in eq. unfold x.
    rewrite <- Z.mul_assoc, <- eq. ring. }
  apply Z.mod_divide in move;[|lia].
  rewrite Zminus_mod in move.
  assert (same:(x*x+1357782735) mod d=((114997626769+201601*j)*4^Z.of_nat n) mod d).
  { pose proof (Z.mod_pos_bound (x*x+1357782735) d ltac:(lia)).
    pose proof (Z.mod_pos_bound ((114997626769+201601*j)*4^Z.of_nat n) d ltac:(lia)).
    apply Z.mod_divide in move;[|lia]. destruct move as [z eq]. destruct (Z.lt_trichotomy z 0) as [neg|[zero|pos]]; nia. }
  apply existsb_exists. exists ((x*x+1357782735) mod d). split.
  - unfold choices. apply in_map_iff. exists (Z.to_nat (x mod d)).
    pose proof (Z.mod_pos_bound x d ltac:(lia)).
    split;[|apply in_seq;lia]. rewrite Z2Nat.id by lia.
    rewrite <-Zplus_mod_idemp_l, Zmult_mod_idemp_l,Zmult_mod_idemp_r,Zplus_mod_idemp_l.
    reflexivity.
  - apply Z.eqb_eq. rewrite same.
    rewrite <-Zmult_mod_idemp_r, <- (cycle d large fixed n), Zmult_mod_idemp_r.
    reflexivity.
Qed.

Theorem ten n u j (low:0<j) (small:j<=46111) (last:j mod 1024=79) :
    ~ agrees budget n u j.
Proof.
  intro ok.
  pose proof (Z.div_mod j 1024 ltac:(lia)) as eq.
  assert (hj:In (Z.to_nat (j/1024)) (seq 0 45)) by (apply in_seq;lia).
  assert (hn:In (n mod 90)%nat (seq 0 90)) by
    (apply in_seq;pose proof (Nat.mod_upper_bound n 90 ltac:(lia));lia).
  pose proof (proj1 (forallb_forall _ _) empty _ hj) as h.
  pose proof (proj1 (forallb_forall _ _) h _ hn) as stop.
  replace (79+1024*Z.of_nat (Z.to_nat (j/1024))) with j in stop by lia.
  rewrite (sound n u j ok) in stop. discriminate.
Qed.
