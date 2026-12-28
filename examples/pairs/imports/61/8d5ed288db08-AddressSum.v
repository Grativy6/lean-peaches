(* Room A, #095. Count inside a branch using signed arithmetic.
   Zero means the target and the actual reading coincide at the requested width. *)
From Stdlib Require Import Arith PeanoNat ZArith List Lia.
Require Import PublicCounter TwinLag OddSpacing.
Require PriceKit BinaryRows ShiftedRow.

Fixpoint tally (n:nat) (f:nat->nat) :=
  match n with O=>0 | S j=>tally j f+f j end.
Lemma tally_eq a f g : (forall i, f i=g i) -> tally a f=tally a g.
Proof. intro E. induction a;[reflexivity|cbn [tally];now rewrite IHa,E]. Qed.
Lemma uniform a f c : (forall i,f i=c) -> tally a f=a*c.
Proof. intro E. induction a;[reflexivity|cbn [tally];rewrite IHa,E;lia]. Qed.
Lemma plus a f g :
  tally a (fun i=>f i+g i)=tally a f+tally a g.
Proof. induction a;[reflexivity|cbn [tally];lia]. Qed.
Lemma append a b f :
  tally (a+b) f=tally a f+tally b (fun i=>f (a+i)).
Proof.
  induction b as [|b ih].
  - cbn [tally]. now rewrite !Nat.add_0_r.
  - rewrite Nat.add_succ_r. cbn [tally]. rewrite ih. lia.
Qed.
Lemma by_two a f :
  tally (2*a) f=tally a (fun i=>f (2*i))+tally a (fun i=>f (2*i+1)).
Proof.
  induction a as [|a I];[reflexivity|].
  replace (2*S a) with (S (S (2*a))) by lia.
  cbn [tally]. rewrite I. rewrite Nat.add_1_r. lia.
Qed.
Lemma group p q f :
  tally (p*q) f=tally p (fun i=>tally q (fun j=>f (i+p*j))).
Proof.
  induction q as [|q I].
  - rewrite Nat.mul_0_r. cbn [tally].
    rewrite (uniform p (fun _=>0) 0 ltac:(intros;reflexivity));now rewrite Nat.mul_0_r.
  - rewrite Nat.mul_succ_r,append,I. cbn [tally]. rewrite plus. f_equal. apply tally_eq.
    intro i. now rewrite Nat.add_comm.
Qed.

Definition low d x := Z.eqb (x mod unit d)%Z 0.
Definition score d x := if low d x then 1 else 0.
Definition matches k b (y:Z) n := score b (row n (S k)-y)%Z.
Definition total k b y := tally (PriceKit.span k b) (matches k b y).
Definition count k m a n b y :=
  tally (pow (b-a)) (fun t=>matches k b y (n+stride m a*t)).

Lemma low_spec d x : low d x=true <-> (unit d | x)%Z.
Proof. unfold low. rewrite Z.eqb_eq. apply Z.mod_divide. pose proof (positive d);lia. Qed.

Lemma low_move d x y (D:(unit d|x-y)%Z) : low d x=low d y.
Proof.
  destruct D as [q E]. unfold low.
  replace x with (y+q*unit d)%Z by lia. now rewrite Z_mod_plus_full.
Qed.
Lemma low_filter k b y n : PriceKit.test k b y n=low b (row n (S k)-Z.of_nat y)%Z.
Proof.
  unfold PriceKit.test,PriceKit.reading,PriceKit.cap,BinaryRows.count.
  rewrite ShiftedRow.read_row.
  apply Bool.eq_true_iff_eq. rewrite Nat.eqb_eq,low_spec.
  pose proof (power b) as P. unfold unit. split.
  - intro H. apply (f_equal Z.of_nat) in H. rewrite !Nat2Z.inj_mod in H.
    rewrite !Z.mod_eq in H by lia.
    exists (Z.of_nat (RowScale.ways n k)/Z.of_nat (pow b)-Z.of_nat y/Z.of_nat (pow b))%Z. nia.
  - intros [q Q]. apply Nat2Z.inj. rewrite !Nat2Z.inj_mod.
    replace (Z.of_nat (RowScale.ways n k)) with (Z.of_nat y+q*Z.of_nat (pow b))%Z by lia.
    now rewrite Z_mod_plus_full.
Qed.
Lemma reduce k b y : length (PriceKit.rows k b y)=total k b (Z.of_nat y).
Proof.
  unfold PriceKit.rows,total. generalize (PriceKit.span k b). induction n.
  - reflexivity.
  - rewrite seq_S,filter_app,length_app. cbn [tally]. rewrite IHn. f_equal.
    cbn [filter]. rewrite low_filter,Nat.add_0_l. unfold matches,score. destruct low;reflexivity.
Qed.
Lemma census k m b y (M:Nat.log2 k=S m) :
   total k b y=tally (block m) (fun i=>count k m 0 i b y).
Proof.
  unfold total,PriceKit.span,ShiftedRow.span_at,pow. rewrite M,Nat.pow_add_r,group.
  unfold count,stride,block,pow. rewrite !Nat.sub_0_r,!Nat.add_0_r. reflexivity.
Qed.
Lemma divide k m a n b y (L:a<b) :
  count k m a n b y=count k m (S a) n b y+count k m (S a) (n+stride m a) b y.
Proof.
  unfold count. replace (pow (b-a)) with (2*pow (b-S a)).
  2:{ replace (b-a) with (S (b-S a)) by lia. reflexivity. }
  rewrite by_two. assert (D:stride m (S a)=2*stride m a).
  { unfold stride. rewrite Nat.add_succ_r. reflexivity. }
  rewrite D. f_equal;apply tally_eq;intro i;f_equal;ring.
Qed.

Definition order v D := exists s:Z,D=((2*s+1)*unit v)%Z.
Lemma flag v q : score (S v) (q*unit v)%Z =
   if Z.eqb (q mod 2)%Z 0 then 1 else 0.
Proof.
  unfold score. assert (E:low (S v) (q*unit v)=Z.eqb (q mod 2)%Z 0).
  { apply Bool.eq_true_iff_eq. rewrite low_spec,unit_step,Z.eqb_eq,Z.mod_divide by lia.
    split;intros [z Z];exists z.
    - pose proof (positive v) as H. apply (proj1 (Z.mul_cancel_r _ _ (unit v) ltac:(lia))). nia.
    - rewrite Z. ring. }
  now rewrite E.
Qed.

Lemma together v z D (H:order v D) : score (S v) z+score (S v) (z+D)=score v z.
Proof.
  destruct H as [s H]. destruct (low v z) eqn:E.
  - unfold score at 3. rewrite E. apply low_spec in E as [q ->].
    rewrite H, <-Z.mul_add_distr_r,!flag.
    pose proof (Z.mod_pos_bound q 2 ltac:(lia)).
    pose proof (Z.div_mod q 2 ltac:(lia)).
    pose proof (Z.mod_pos_bound (q+(2*s+1)) 2 ltac:(lia)).
    pose proof (Z.div_mod (q+(2*s+1)) 2 ltac:(lia)).
    destruct (Z.eqb_spec (q mod 2) 0),(Z.eqb_spec ((q+(2*s+1)) mod 2) 0);lia.
  - assert (I:forall x, low v x=false -> score (S v) x=0).
    { intros x T. unfold score. destruct (low (S v) x) eqn:Q;[|reflexivity].
      exfalso. apply low_spec in Q. apply Bool.not_true_iff_false in T.
      apply T,low_spec. eapply Z.divide_trans;[apply (shrink v (S v));lia|assumption]. }
    rewrite (I z E),I.
    + unfold score. now rewrite E.
    + rewrite (low_move v (z+D) z);[assumption|exists (2*s+1)%Z;lia].
Qed.

Lemma children k b y n :
  matches k (S b) y n + matches k (S b) (y+unit b)%Z n=matches k b y n.
Proof.
  unfold matches. replace (row n (S k)-(y+unit b))%Z with (row n (S k)-y+ -unit b)%Z by ring.
  apply together. exists (-1)%Z. ring.
Qed.

Lemma fork k b y (P:0<k) :
 total k (S b) y+total k (S b) (y+unit b)%Z = 2*total k b y.
Proof.
  unfold total. rewrite <-plus. erewrite tally_eq.
  2:{ intros i. exact (children k b y i). }
  rewrite PriceKit.span_step,append.
  replace (2*tally (PriceKit.span k b) (matches k b y)) with
    (tally (PriceKit.span k b) (matches k b y)+tally (PriceKit.span k b) (matches k b y)) by lia.
  f_equal. apply tally_eq. intro i. unfold matches,score.
  rewrite Nat.add_comm. apply (f_equal (fun b:bool=>if b then 1 else 0)). apply low_move.
  replace (row (i+PriceKit.span k b) (S k)-y-(row i (S k)-y))%Z with
    (row (i+PriceKit.span k b) (S k)-row i (S k))%Z by ring.
  exact (ShiftedRow.period_row k i b P).
Qed.
