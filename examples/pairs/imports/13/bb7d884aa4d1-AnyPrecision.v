(* For any fixed precision, arrange the tests jointly at arbitrary height.
   Odd periods are obtained from two equal residues of powers of two. *)
From Stdlib Require Import ZArith Arith PeanoNat List Lia.
Require Import DialTable QuotientTen.
Open Scope Z_scope.

Lemma next n : scale (S n)=2*scale n.
Proof. unfold scale. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia;reflexivity. Qed.
Lemma add_scale n t : scale (n+t)=scale n*scale t.
Proof. unfold scale. rewrite Nat2Z.inj_add,Z.pow_add_r by lia;reflexivity. Qed.

Lemma twice M z (odd:Z.Odd M) (hit:(M|2*z)) : (M|z).
Proof.
  destruct odd as [b hb]. destruct hit as [v hv].
  exists (z-b*v).
  replace ((z-b*v)*M) with (z*M-b*(v*M)) by ring.
  rewrite <-hv,hb;ring.
Qed.
Lemma cancel M n z (odd:Z.Odd M) (hit:(M|scale n*z)) : (M|z).
Proof.
  induction n;[change (M|1*z) in hit;rewrite Z.mul_1_l in hit;exact hit|]. rewrite next,<-Z.mul_assoc in hit.
  apply IHn,twice;assumption.
Qed.

Lemma duplicate (f:nat->Z) l (distinct:NoDup l) :
    (exists i j, (i<j)%nat /\ f i=f j) \/ NoDup (map f l).
Proof.
  induction distinct as [|i l fresh clean ih].
  - right;constructor.
  - destruct ih as [done|free];[left;assumption|].
    destruct (in_dec Z.eq_dec (f i) (map f l)) as [h|h].
    + left. apply in_map_iff in h. destruct h as [j [eq member]].
      destruct (Nat.lt_trichotomy i j) as [small|[same|big]].
      * exists i,j. split;[assumption|symmetry;assumption].
      * subst;contradiction.
      * exists j,i;auto.
    + right;constructor;assumption.
Qed.

Lemma period M (pos:0<M) (odd:Z.Odd M) :
    exists d, (0<d)%nat /\ (M | scale d-1).
Proof.
  pose (f:=fun n=>scale n mod M).
  destruct (duplicate f _ (seq_NoDup (S (Z.to_nat M)) 0)) as [[i [j [small eq]]]|free].
  - exists (j-i)%nat. split;[lia|].
    apply (cancel M i _ odd).
    rewrite Z.mul_sub_distr_l,Z.mul_1_r,<-add_scale.
    replace (i+(j-i))%nat with j by lia.
    apply Z.mod_divide;[lia|]. unfold f in eq.
    rewrite Zminus_mod,eq,Z.sub_diag,Z.mod_0_l by lia. reflexivity.
  - assert (subset:incl (map f (seq 0 (S (Z.to_nat M))))
                        (map Z.of_nat (seq 0 (Z.to_nat M)))).
    { intros y mem. apply in_map_iff in mem. destruct mem as [i [eq _]].
      unfold f in eq. pose proof (Z.mod_pos_bound (scale i) M pos).
      apply in_map_iff. exists (Z.to_nat y). split; [lia|apply in_seq;lia]. }
    pose proof (NoDup_incl_length free subset) as impossible.
    rewrite !length_map,!length_seq in impossible;lia.
Qed.

Lemma copies M d (hit:(M | scale d-1)) q : (M | scale (d*q)-1).
Proof.
  induction q.
  - rewrite Nat.mul_0_r. change (M|0); apply Z.divide_0_r.
  - rewrite Nat.mul_succ_r,add_scale.
    replace (scale (d*q)*scale d-1) with
        ((scale (d*q)-1)*scale d+(scale d-1)) by ring.
    apply Z.divide_add_r; [apply Z.divide_mul_l|];assumption.
Qed.

Lemma lift_odd M (live:0<M) (odd:Z.Odd M) h :
    exists u, 0<u /\ Z.Odd u /\ (M|u) /\ (scale (h+3) | 15+449*u^2).
Proof.
  induction h.
  - exists M. split;[assumption|]. split;[exact odd|]. split; [apply Z.divide_refl|].
    destruct odd as [w e]. change (8|15+449*M^2). rewrite e.
    destruct (Z.Even_or_Odd w) as [[x eq]|[x eq]];rewrite eq.
    + exists (58+898*x^2+449*x);ring.
    + exists (507+898*x^2+1347*x);ring.
  - destruct IHh as [u [pos [par [div [c eq]]]]].
    replace (S h+3)%nat with (S (h+3)) by lia. rewrite next.
    destruct (Z.Even_or_Odd c) as [[v ec]|[v ec]].
    + exists u. split;[assumption|]. split;[exact par|]. split; [exact div|]. exists v. rewrite eq,ec. ring.
    + exists (u+scale (h+2)*M). split;[pose proof (grows (h+2));nia|]. split.
      * destruct par as [b hb]. replace (h+2)%nat with (S (h+1)) by lia.
        rewrite next. exists (b+scale (h+1)*M);nia.
      * split; [apply Z.divide_add_r;[exact div|apply Z.divide_factor_r]|].
        assert (ev:Z.Even (c+449*u*M+449*scale (h+1)*M^2)).
        { destruct odd as [w ew]. destruct par as [b eb].
          replace (h+1)%nat with (S h) by lia. rewrite next,ec,ew,eb.
          exists (v+225+449*b+449*w+898*b*w+449*scale h*(2*w+1)^2). ring. }
        destruct ev as [y ey]. exists y.
        replace (15+449*(u+scale (h+2)*M)^2) with
          ((15+449*u^2)+2*449*u*scale (h+2)*M+449*(scale (h+2)*M)^2) by ring.
        rewrite eq.
        replace (h+3)%nat with (S (S (h+1))) by lia.
        replace (h+2)%nat with (S (h+1)) by lia.
        rewrite !next.
        replace (y*(2*(2*(2*scale (h+1))))) with ((2*y)*(2*(2*scale (h+1)))) by ring.
        rewrite <-ey. ring.
Qed.

Lemma join M h x (odd:Z.Odd M) (lo:(scale h|x)) (cycle:(M|x)) : (scale h*M|x).
Proof.
  destruct lo as [q eq]. rewrite eq,Z.mul_comm in cycle.
  destruct (cancel M h q odd cycle) as [w kw]. exists w. rewrite eq,kw. ring.
Qed.

Lemma earlier h n (le:(h<=n)%nat) : (scale h|scale n).
Proof.
  replace n with ((n-h)+h)%nat by lia. rewrite add_scale. apply Z.divide_factor_r.
Qed.

Theorem nine M (pos:0<M) (odd:Z.Odd M) h first :
    exists n u, (first<=n)%nat /\ 0<u /\ Z.Odd u /\ 15*u<scale n /\
        agrees (scale h*M) n u 6735.
Proof.
  destruct (lift_odd M pos odd h) as [u [live [par [slot sq]]]].
  destruct (period M pos odd) as [d [start cyclic]].
  set (n:=(d*(first+h+Z.to_nat (15*u)))%nat).
  assert (enough:(first+h+Z.to_nat (15*u)<=n)%nat) by (unfold n;nia).
  exists n,u. split;[lia|]. split;[exact live|]. split; [exact par|].
  split;[pose proof (grows n);lia|].
  apply join;[assumption| |].
  - assert (pay:(scale h|scale n)) by (apply earlier;lia).
    assert (low:(scale h|15+449*u^2)).
    { apply (Z.divide_trans _ (scale (h+3)) _);[apply earlier;lia|exact sq]. }
    replace (base (scale n) u) with (449*(15+449*u^2)+678226*scale n*u)
      by (unfold base;ring).
    apply Z.divide_sub_r.
    + apply Z.divide_add_r;[apply Z.divide_mul_r;exact low|].
      apply Z.divide_mul_l,Z.divide_mul_r;exact pay.
    + rewrite Z.pow_2_r. apply Z.divide_mul_l,Z.divide_mul_l;exact pay.
  - assert (one:(M|scale n-1)) by (unfold n;apply copies;assumption).
    replace (base (scale n) u - scale n^2*6735) with
      ((201601*u+678226*scale n)*u - (scale n-1)*(scale n+1)*6735)
      by (unfold base;ring).
    apply Z.divide_sub_r; [apply Z.divide_mul_r;exact slot|].
    apply Z.divide_mul_l,Z.divide_mul_l. exact one.
Qed.
