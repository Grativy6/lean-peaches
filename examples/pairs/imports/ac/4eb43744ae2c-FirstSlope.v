From Stdlib Require Import Arith ZArith Lia.
Require Import NaturalOrder PolynomialRows SplitRows HighFactors SmallSlot.
Open Scope Z_scope.

(* This pointwise relation determines its second argument uniquely. *)
Definition tangent (f t:curve) := forall x h, exists r,
   f (x+h)-f x=h*(t x+h*r).
Lemma unique f t u : tangent f t -> tangent f u -> forall x,t x=u x.
Proof.
  intros T U x. set (h:=1+Z.abs (t x-u x)).
  assert (H:0<h) by (unfold h;lia).
  destruct (T x h) as [a A]. destruct (U x h) as [b B].
  rewrite A in B. apply Z.mul_cancel_l in B;[|lia].
  assert (C:(h|Z.abs (t x-u x))).
  { apply Z.divide_abs_r. exists (b-a). rewrite Z.mul_sub_distr_r;lia. }
  destruct (Z.eq_dec (t x) (u x));[assumption|].
  pose proof (Z.divide_pos_le _ (Z.abs (t x-u x)) ltac:(apply Z.abs_pos;lia) C). unfold h in *;lia.
Qed.

Lemma descend d a f : shape d a f ->
   exists t,tangent f t /\ shape (d-1) (Z.of_nat d*a) t.
Proof.
  revert f. induction d;intros f F.
  - exists (fun _=>0). split.
    + intros x h. exists 0. rewrite !F;ring.
    + exact (null_shape _).
  - destruct F as [g [G E]]. destruct (IHd _ G) as [t [T J]].
    exists (fun x=>g x+x*t x). split.
    + intros x h. destruct (T x h) as [n N]. exists (t x+(x+h)*n).
      rewrite (E (x+h)),(E x). replace (g (x+h)) with (g x+h*(t x+h*n)) by lia. ring.
    + replace (S d-1)%nat with d by lia.
      assert (P:shape d (Z.of_nat d*a) (fun x=>x*t x)).
      { destruct d.
        - intro x. rewrite (J x). change (x*0=0). ring.
        - replace (S d-1)%nat with d in J by lia.
          apply (horner _ _ _ _ 0 J);intro;ring. }
      replace (Z.of_nat (S d)*a) with (a+Z.of_nat d*a) by (rewrite Nat2Z.inj_succ;ring).
      exact (combine _ _ _ _ _ G P).
Qed.
Lemma derivative d a f t : shape d a f -> tangent f t ->
   shape (d-1) (Z.of_nat d*a) t.
Proof.
  intros F T. destruct (descend _ _ _ F) as [u [U G]].
  exact (like _ _ _ _ G (unique _ _ _ U T)).
Qed.
Lemma stable d f x h : within d f -> (h | f (x+h)-f x).
Proof.
  intros [a A]. destruct (descend _ _ _ A) as [t [T J]].
  destruct (T x h) as [r R]. exists (t x+h*r);rewrite R;ring.
Qed.

Lemma peel d a f x : shape (S d) a f ->
  exists g,shape d a g /\ forall y,f y-f x=(y-x)*g y.
Proof.
  revert f. induction d;intros f [g [G E]].
  - exists g;split;[exact G|]. intro y;rewrite (E y),(E x),(G y),(G x);ring.
  - destruct (IHd _ G) as [t [T A]]. exists (fun y=>g x+y*t y).
    split;[apply (horner _ _ _ _ (g x) T);easy|].
    intro y;rewrite (E y),(E x).
    replace (g y) with (g x+(y-x)*t y) by (specialize (A y);lia). ring.
Qed.

Lemma not_deep x d : ~(bits d|x) <-> x<>0 /\ (depth x<d)%nat.
Proof. split;[apply far|]. intros [N L] D;apply (high_dvd _ _ N) in D;lia. Qed.

(* One test of a visible slope gives both the local precision bound
   and the long common ending needed for two hits. *)
Lemma chord f t q x h : tangent f t -> ~(bits q|t x) -> (bits q|h) ->
   exists a, a<>0 /\ (depth a<q)%nat /\ f (x+h)-f x=h*a.
Proof.
  intros T V H. destruct (T x h) as [r R]. exists (t x+h*r).
  assert (A:~(bits q|t x+h*r)).
  { intro D;apply V. replace (t x) with ((t x+h*r)-h*r) by ring.
    apply Z.divide_sub_r;[exact D|now apply Z.divide_mul_l]. }
  apply far in A;tauto.
Qed.
Lemma short_step f t q x a :
  tangent f t -> ~(bits q|t x) -> (q<=a)%nat -> (bits (a+q)|f x) ->
  ~(bits (a+q)|f (x+bits a)).
Proof.
  intros T V A P D.
  destruct (chord _ _ _ _ _ T V (raise_bits _ _ A)) as [u [U [L E]]].
  pose proof (Z.divide_sub_r _ _ _ D P) as M.
  rewrite E,concat in M. apply Z.mul_divide_cancel_l in M;[|apply nonzero].
  apply (high_dvd u _ U) in M;lia.
Qed.
Lemma long_step f t q x y d :
  tangent f t -> ~(bits q|t x) -> (bits q|y-x) ->
  (bits (d+q)|f x) -> (bits (d+q)|f y) -> (bits d|y-x).
Proof.
  intros T V H A B.
  destruct (chord _ _ _ _ _ T V H) as [u [U [L E]]].
  replace (x+(y-x)) with y in E by ring.
  apply (strip _ _ _ (d+q)%nat U);[lia|].
  rewrite Z.mul_comm,<-E;now apply Z.divide_sub_r.
Qed.
Lemma slope_limit k : (0<k)%nat ->
  exists t,tangent (poly k) t /\ ~valued k t.
Proof.
  intro K. destruct (descend k _ _ (from_grade _ _ _ _ _ (monic k))) as [t [T F]].
  exists t;split;auto.
  apply (no_smaller k (k-1) ltac:(lia) t).
  exists (Z.of_nat k*1);split;[lia|exact F].
Qed.
