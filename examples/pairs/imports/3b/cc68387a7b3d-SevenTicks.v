(* Starting with all unequal pairs modulo eight, both phases lift.
   Diagonal pairs never create new ties between different extensions. *)
From Stdlib Require Import Arith ZArith PeanoNat List Lia.
Require Import PublicCounter ShiftedRow.
Require PriceKit Roster WorstStart BinaryRows AddressSum.
Import ListNotations.

Definition Q d := span_at 14 d.
Definition see d n := PriceKit.reading 14 d n.
Definition agree d t u v := forall i,i<t -> see d (u+i)=see d (v+i).
Definition solves d t := forall u v,agree d t u v <-> u mod Q d=v mod Q d.

Lemma positive_q d : 0<Q d.
Proof. apply PriceKit.span_pos. Qed.
Lemma twice d : Q (S d)=Q d+Q d.
Proof. apply PriceKit.span_step. Qed.
Lemma upper d t u v (H:u mod Q d=v mod Q d) : agree d t u v.
Proof.
  intros i I. apply PriceKit.stable;[lia|].
  rewrite (Nat.Div0.add_mod u i),(Nat.Div0.add_mod v i). unfold Q,PriceKit.span in *. now rewrite H.
Qed.
Lemma lower d b t u v (L:d<=b) (H:agree b t u v) : agree d t u v.
Proof.
  intros i I. specialize (H _ I).
  assert (R:forall n,(n mod pow b) mod pow d=n mod pow d).
  { intro n. destruct (OddArithmetic.big_dvd d b L) as [j J].
    change (pow b=j*pow d) in J.
    rewrite J,Nat.mul_comm,Nat.Div0.mod_mul_r,(Nat.mul_comm (pow d)),Nat.Div0.mod_add,Nat.Div0.mod_mod.
    reflexivity. }
  unfold see,PriceKit.reading,PriceKit.cap in *.
  now rewrite <- (R (BinaryRows.count (u+i) 14)),H,R.
Qed.

Lemma half_flip d n : see (S d) (n+Q d)=see (S d) n <-> (row n 7 mod 2=0)%Z.
Proof.
  destruct (lift 3 d n 15 ltac:(vm_compute;lia)) as [q H].
  unfold error in H. change (row (n+Q d)%nat 15%nat-row n 15%nat-row n 7%nat*unit d=q*unit (S d))%Z in H.
  unfold see,PriceKit.reading.
  rewrite <-Nat.eqb_eq. change (PriceKit.test 14 (S d) (BinaryRows.count n 14) (n+Q d)=true <->
    (row n 7 mod 2=0)%Z).
  rewrite AddressSum.low_filter,AddressSum.low_spec, Z.mod_divide by lia.
  unfold BinaryRows.count. rewrite <-read_row. change (S 14) with 15 in *.
  rewrite unit_step in *. split;intros [r R].
  - exists (r-q)%Z. apply (proj1 (Z.mul_cancel_r _ _ (unit d) ltac:(pose proof (positive d);lia))). nia.
  - exists (q+r)%Z. rewrite R in H;nia.
Qed.

Lemma away d u v (S0:agree (S d) 7 u v)
    (A:u mod Q (S d)=u mod Q d) (B:v mod Q (S d)=u mod Q d+Q d) : False.
Proof.
  destruct (WorstStart.odd_within u 6) as [i [I J]].
  assert (C:(u+Q d) mod Q (S d)=v mod Q (S d)).
  { rewrite (Nat.Div0.add_mod u (Q d)),A,B,twice.
    pose proof (positive_q d). pose proof (Nat.mod_upper_bound u (Q d) ltac:(lia)).
    now rewrite (Nat.mod_small (Q d)),Nat.mod_small by lia. }
  pose proof (upper (S d) 7 _ _ C i ltac:(lia)) as E.
  rewrite <-(S0 i ltac:(lia)) in E.
  replace (u+Q d+i) with (u+i+Q d) in E by lia. apply half_flip in E. lia.
Qed.

Lemma diagonal d u v (H:agree (S d) 7 u v) (e:u mod Q d=v mod Q d) :
  u mod Q (S d)=v mod Q (S d).
Proof.
  pose proof (Roster.pair 14 d u) as U. pose proof (Roster.pair 14 d v) as V.
  change (u mod Q (S d)=u mod Q d \/ u mod Q (S d)=u mod Q d+Q d) in U.
  change (v mod Q (S d)=v mod Q d \/ v mod Q (S d)=v mod Q d+Q d) in V.
  destruct U as [U|U],V as [V|V];try lia.
  - exfalso. exact (away d u v H U ltac:(lia)).
  - exfalso. exact (away d v u (fun i l=>eq_sym (H i l)) V ltac:(lia)).
Qed.

Definition sample d n :=
   (BinaryRows.amount 14 n mod PolynomialRows.bits d)%Z.
Definition check d u v :=
  forallb (fun i=>Z.eqb (sample d (u+Z.of_nat i)%Z) (sample d (v+Z.of_nat i)%Z)) (seq 0 7).

Lemma sample_ok d n : sample d (Z.of_nat n)=Z.of_nat (see d n).
Proof.
  unfold sample,see,PriceKit.reading,PriceKit.cap. rewrite BinaryRows.exact_amount,BinaryRows.cast_pow.
  now rewrite Nat2Z.inj_mod.
Qed.

Lemma check_ok d u v :
  check d (Z.of_nat u) (Z.of_nat v)=true <-> agree d 7 u v.
Proof.
  unfold check,agree. rewrite forallb_forall. split;intros H i I.
  - specialize (H i ltac:(apply in_seq;lia)).
    rewrite Z.eqb_eq,<- !Nat2Z.inj_add,!sample_ok in H. lia.
  - apply in_seq in I. rewrite Z.eqb_eq,<- !Nat2Z.inj_add,!sample_ok,H by lia. reflexivity.
Qed.

Definition lifts d z :=
  let '(x,y):=z in let q:=BinaryRows.period 14 d in [(x,y);(x+q,y);(x,y+q);(x+q,y+q)]%Z.
Fixpoint bad d :=
  match d with
  | O=>flat_map (fun i=>map (fun j=>(Z.of_nat i,Z.of_nat j))
           (filter (fun j=>negb (i=?j)) (seq 0 8))) (seq 0 8)
  | S b=>filter (fun z=>check (S b) (fst z) (snd z)) (flat_map (lifts b) (bad b))
  end.

Lemma remains d u v (H:agree d 7 u v) (E:u mod Q d<>v mod Q d) :
    In (Z.of_nat (u mod Q d),Z.of_nat (v mod Q d)) (bad d).
Proof.
  induction d as [|d ih].
  - change (Q 0) with 8 in *.
    pose proof (Nat.mod_upper_bound u 8 ltac:(lia)). pose proof (Nat.mod_upper_bound v 8 ltac:(lia)).
    change (In (Z.of_nat (u mod 8), Z.of_nat (v mod 8))
      (flat_map (fun i=>map (fun j=>(Z.of_nat i,Z.of_nat j))
           (filter (fun j=>negb (i=?j)) (seq 0 8))) (seq 0 8))).
    apply in_flat_map. exists (u mod 8). split;[apply in_seq;lia|].
    apply in_map_iff. exists (v mod 8). split;[reflexivity|].
    rewrite filter_In,in_seq,Bool.negb_true_iff,Nat.eqb_neq. lia.
  - specialize (ih (lower d (S d) _ _ _ ltac:(lia) H)
      (fun x=>E (diagonal _ _ _ H x))).
    cbn [bad]. apply filter_In. split.
    + apply in_flat_map. exists (Z.of_nat (u mod Q d), Z.of_nat (v mod Q d)).
      split;[assumption|]. cbn [lifts]. rewrite BinaryRows.period_nat.
      change (span_at 14 d) with (Q d).
      destruct (Roster.pair 14 d u) as [A|A],(Roster.pair 14 d v) as [B|B];
        unfold PriceKit.span in A,B;fold (Q d) in A,B;fold (Q (S d)) in A,B;
        rewrite A,B;rewrite ?Nat2Z.inj_add;cbn [In];tauto.
    + cbn [fst snd]. apply check_ok.
      intro i. intro l. rewrite (upper (S d) 7 (u mod Q (S d)) u (Nat.Div0.mod_mod u _) i l),
        (upper (S d) 7 (v mod Q (S d)) v (Nat.Div0.mod_mod v _) i l).
      exact (H i l).
Qed.

Lemma empty : bad 9=[].
Proof. vm_compute. reflexivity. Qed.

Lemma enough d (D:9<=d) : solves d 7.
Proof.
  assert (E:bad d=[]) by (induction D as [|j D I];[exact empty|cbn [bad];now rewrite I]).
  intros u v. split;[|apply upper].
  intros H. destruct (Nat.eq_dec (u mod Q d) (v mod Q d)) as [L|L];[exact L|].
  pose proof (remains d u v H L). now rewrite E in H0.
Qed.

Lemma eight : agree 8 7 7 1032.
Proof. apply check_ok. vm_compute;reflexivity. Qed.

Theorem exact_precision d : solves d 7 <-> 9<=d.
Proof.
  split;[|apply enough]. intro H. destruct (le_dec 9 d);[assumption|exfalso].
  pose proof (proj1 (H 7 1032) (lower d 8 _ _ _ ltac:(lia) eight)) as E.
  apply (f_equal (fun n=>n mod Q 0)) in E.
  unfold Q in E.
  rewrite (PriceKit.span_normal 14 0 d ltac:(lia)),
     (PriceKit.span_normal 14 0 d ltac:(lia)) in E.
  discriminate.
Qed.

Lemma six d : agree (S d) 6 17 (17+Q d).
Proof.
  intros i l. replace (17+Q d+i) with (17+i+Q d) by lia.
  symmetry. apply half_flip. change ((row (17+i) 7) mod 2=0)%Z.
  do 6 (destruct i as [|i];[vm_compute;reflexivity|]);lia.
Qed.

Theorem ticks d t (D:9<=d) : solves d t <-> 7<=t.
Proof.
  split.
  - intro H. destruct d;[lia|]. destruct (le_dec 7 t);[assumption|exfalso].
    pose proof (proj1 (H 17 (17+Q d)) (fun i l=>six d i ltac:(lia))) as E.
    assert (B:32<=Q d).
    { change (OddArithmetic.power 5<=OddArithmetic.power (3+d)). apply OddArithmetic.mono;lia. }
    rewrite twice,!Nat.mod_small in E by lia. lia.
  - intros H u v. split;[|apply upper].
    intro A. apply (proj1 (enough d D u v)). intros i l. apply A;lia.
Qed.
