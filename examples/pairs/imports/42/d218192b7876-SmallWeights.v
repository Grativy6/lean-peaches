(* Reuse the low bits of the same interpolation weights at every leaf.
   The division routine emits digits from the low end. The denominator
   is the odd part of the next, small, positive interpolation index. *)
From Stdlib Require Import Arith List ZArith Lia Ring.
Require Import PolynomialRows SplitRows Segment RawPrefix ScaledRows.
Import ListNotations.
Open Scope Z_scope.

Fixpoint digits (p:nat) (j x:Z) :=
 match p with
 | O=>0
 | S q=>if Z.odd x then Z.succ_double (digits q j (Z.div2 (x-j)))
        else Z.double (digits q j (Z.div2 x))
 end.

Lemma digits_ok p j x : (exists a,j=2*a+1) -> (bits p | j*digits p j x-x).
Proof.
  intros [a A]. revert x;induction p as [|q I];intro x;[apply Z.divide_1_l|].
  cbn [digits]. rewrite twice. destruct (Z.odd x) eqn:E.
  - destruct (I (Z.div2 (x-j))) as [u U]. exists u.
    rewrite Z.succ_double_spec.
    apply Z.odd_spec in E as [b B].
    assert (R:2*Z.div2 (x-j)=x-j).
    { replace (x-j) with ((b-a)*2) by lia.
      rewrite Z.div2_div,Z.div_mul by lia;ring. }
    transitivity (2*(j*digits q j (Z.div2 (x-j))-Z.div2 (x-j)));[|rewrite U;ring].
    nia.
  - destruct (I (Z.div2 x)) as [u U]. exists u.
    rewrite Z.double_spec.
    assert (R:2*Z.div2 x=x).
    { assert (T:Z.even x=true) by (rewrite <-Z.negb_odd,E;reflexivity).
      apply Z.even_spec in T as [b B]. rewrite B,Z.div2_div.
      rewrite (Z.mul_comm 2 b),Z.div_mul by lia;ring. }
    transitivity (2*(j*digits q j (Z.div2 x)-Z.div2 x));[|rewrite U;ring].
    nia.
Qed.

Lemma next_weight k i :
   Z.of_nat (S i)*weight k (S i)=(-2)*(Z.of_nat k-Z.of_nat i)*weight k i.
Proof.
  apply (Z.mul_reg_l _ _ (fact i)).
  - induction i;[easy|]. cbn [fact]. apply Z.neq_mul_0;split;lia.
  - pose proof (stepW k i) as T. unfold powerW in T. cbn [fact] in T.
    transitivity (Z.of_nat (S i)*fact i*weight k (S i));[ring|rewrite T;ring].
Qed.

(* Drop the common powers of two before reading the quotient. *)
Lemma odd_part j : j<>0 -> exists a,j/bits (depth j)=2*a+1.
Proof.
  intro J;destruct (extract _ J) as [a A]. exists a.
  replace j with ((2*a+1)*bits (depth j)) at 1 by (rewrite Z.mul_comm;exact (eq_sym A)).
  apply Z.div_mul,nonzero.
Qed.

Definition divide_next p j x :=
   let d:=depth j in
   digits (p-d)%nat (Z.shiftr j (Z.of_nat d)) (Z.shiftr x (Z.of_nat d)).
Lemma quotient p j x y : j<>0 -> (depth j<=p)%nat ->
    (bits p|x-j*y) -> (bits (p-depth j)|divide_next p j x-y).
Proof.
  intros N L [q T]. set (d:=depth j) in *.
  pose proof (odd_part j N) as [a A].
  assert (D:j=(2*a+1)*bits d).
  { destruct (extract _ N) as [m M].
    fold d in A. rewrite M in A at 1.
    fold d in M,A. rewrite (Z.mul_comm (bits d)),Z.div_mul in A by apply nonzero.
    rewrite <-A,(Z.mul_comm _ (bits d));exact M. }
  assert (E:bits p=bits (p-d)*bits d) by (rewrite <-concat;f_equal;lia).
  assert (B:x/bits d=q*bits (p-d)+(2*a+1)*y).
  { replace x with ((q*bits (p-d)+(2*a+1)*y)*bits d) by
      (rewrite D,E in T;nia). apply Z.div_mul,nonzero. }
  unfold divide_next;fold d. rewrite !Z.shiftr_div_pow2 by lia.
  fold (bits d). fold d in A. rewrite A,B.
  set (t:=q*bits _+_).
  pose proof (digits_ok (p-d) (2*a+1) t (ex_intro _ a eq_refl)) as U.
  apply (discard _ a).
  replace ((2*a+1)*(digits (p-d) (2*a+1) t-y)) with
      ((2*a+1)*digits (p-d) (2*a+1) t-t+q*bits (p-d)) by (unfold t;ring).
  apply Z.divide_add_r;[exact U|apply Z.divide_factor_r].
Qed.

(* The cost of all divisions up to n is the order of n!. We compute
   that cost from the small indices only; no factorial is evaluated. *)
Fixpoint bill n :=
 match n with O=>O | S i=>(depth (Z.of_nat n)+bill i)%nat end.

Fixpoint previous b target n : nat * list Z :=
 match n with
 | O=>(target,[1])
 | S i=>
   let '(p,ws):=previous b target i in
   let j:=Z.of_nat (S i) in
   let t:=(-2)*(b-Z.of_nat i)*hd 0 ws in
   ((p-depth j)%nat,divide_next p j t::ws)
 end.

Definition aligned k R n ws :=
 length ws=S n /\
 forall i,(i<=n)%nat -> (bits R | nth (n-i) ws 0-weight k i).

Lemma previous_ok k p n : (bill n<=p)%nat ->
   let '(q,ws):=previous (Z.of_nat k) p n in
   p=(q+bill n)%nat /\ aligned k q n ws.
Proof.
  induction n as [|n I];intro H.
  - cbn [bill previous]. split;[lia|]. split;[easy|]. intros i L;replace i with O by lia.
    cbn [nth]. unfold weight;rewrite FlatRoster.left. change (bits p | 0);apply Z.divide_0_r.
  - cbn [bill] in H. specialize (I ltac:(lia)).
    cbn [previous]. destruct (previous _ _ _) as [q ws].
    destruct I as [A [U T]]. split;[cbn [bill];lia|].
    split;[cbn;lia|]. intros i L.
    destruct (Nat.eq_dec i (S n)) as [->|B].
    + rewrite Nat.sub_diag;cbn [nth]. apply quotient;[lia|lia|].
      rewrite next_weight. rewrite <-Z.mul_sub_distr_l.
      apply Z.divide_mul_r. specialize (T n (le_n _)).
      rewrite Nat.sub_diag in T;destruct ws;exact T.
    + replace (S n-i)%nat with (S (n-i)) by lia.
      cbn [nth]. apply (lower _ q);[lia|apply T;lia].
Qed.

Definition table b p n := snd (previous b (p+bill n)%nat n).

Theorem certified k p n : aligned k p n (table (Z.of_nat k) p n).
Proof.
  pose proof (previous_ok k (p+bill n) n ltac:(lia)) as T.
  unfold table;destruct (previous _ _ _) as [q ws];cbn [snd].
  destruct T as [A X];replace p with q by lia;exact X.
Qed.

Lemma restrict k p n m ws : aligned k p n ws -> (m<=n)%nat ->
   aligned k p m (skipn (n-m) ws).
Proof.
  intros [L T] B;split.
  - rewrite length_skipn;lia.
  - intros i I. rewrite nth_skipn.
    replace (n-m+(m-i))%nat with (n-i)%nat by lia;apply T;lia.
Qed.

Lemma strip_head k p n w ws : aligned k p (S n) (w::ws) ->
   (bits p|w-weight k (S n)) /\ aligned k p n ws.
Proof.
  intros [L T];split.
  - specialize (T (S n) (le_n _));rewrite Nat.sub_diag in T;exact T.
  - split;[cbn in L;lia|]. intros i H;specialize (T i ltac:(lia)).
    replace (S n-i)%nat with (S (n-i)) in T by lia;exact T.
Qed.
