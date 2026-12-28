(* An ordinary integer version of the prefix identity from #116. *)
From Stdlib Require Import ZArith Lia Arith Ring.
Require Import PolynomialRows SplitRows ThreeCorners Segment ScaledRows WordScale.
Open Scope Z_scope.

Fixpoint prefix k n x :=
  match n with
  | O=>1
  | S i=>(x-Z.of_nat n)*prefix k i x+weight k n*falling n x
  end.
Lemma segment_at k n x : part k n (C x)=C (prefix k n x).
Proof.
  induction n;[reflexivity|].
  cbn [part prefix]. rewrite IHn,poles_at,cplus,ctimes,cminus,ctimes;reflexivity.
Qed.
Lemma top k x : prefix k k x=phase k*poly k x.
Proof. apply cinj. rewrite <-segment_at,interpolate,amount_at,ctimes;reflexivity. Qed.
Lemma top_bits k x n : (bits n|prefix k k x) <-> (bits n|poly k x).
Proof.
  rewrite top;split;[|apply Z.divide_mul_r].
  intro A. replace (poly k x) with (phase k*(phase k*poly k x)).
  - now apply Z.divide_mul_r.
  - rewrite Z.mul_assoc. unfold phase. rewrite <-Z.pow_mul_l.
    change (1^Z.of_nat k*poly k x=poly k x). rewrite Z.pow_1_l by lia;ring.
Qed.

Lemma s_const k : smooth (fun _=>k).
Proof. intros x h;rewrite Z.sub_diag;apply Z.divide_0_r. Qed.
Lemma s_id : smooth (fun t=>t).
Proof. intros x h;exists 1;ring. Qed.
Lemma s_mul f g : smooth f -> smooth g -> smooth (fun t=>f t*g t).
Proof.
  intros A B x h. destruct (A x h) as [a U], (B x h) as [b V].
  exists (a*g (x+h)+b*f x).
  replace (f (x+h)*g (x+h)-f x*g x) with
    ((f (x+h)-f x)*g (x+h)+f x*(g (x+h)-g x)) by ring.
  rewrite U,V;ring.
Qed.
Lemma s_add f g : smooth f -> smooth g -> smooth (fun t=>f t+g t).
Proof.
  intros A B x h. destruct (A x h) as [a U], (B x h) as [b V].
  exists (a+b);rewrite Z.mul_add_distr_r,<-U,<-V;ring.
Qed.
Lemma s_sub f g : smooth f -> smooth g -> smooth (fun t=>f t-g t).
Proof.
  intros A B x h. destruct (A x h) as [a U], (B x h) as [b V].
  exists (a-b);rewrite Z.mul_sub_distr_r,<-U,<-V;ring.
Qed.

Create HintDb smooth_db.
#[export] Hint Resolve s_const s_id s_mul s_add s_sub : smooth_db.
Lemma smooth_fall c : smooth (falling c).
Proof.
  induction c;[exact (s_const 1)|].
  change (smooth (fun x=>(x-Z.of_nat c)*falling c x)).
  auto 6 with smooth_db.
Qed.
Lemma smooth_prefix k c : smooth (prefix k c).
Proof.
  induction c;[exact (s_const 1)|].
  change (smooth (fun x=>(x-Z.of_nat (S c))*prefix k c x+weight k (S c)*falling (S c) x)).
  auto 7 using smooth_fall with smooth_db.
Qed.
Lemma smooth_disk f a d : smooth f -> smooth (disk f a d).
Proof.
  intros F t h. unfold disk;rewrite Z.mul_add_distr_l,Z.add_assoc.
  destruct (F (a+bits d*t) (bits d*h)) as [u U]. exists (u*bits d);rewrite U;ring.
Qed.

Definition powerW k i := fact i*weight k i.
Lemma exactW k i : powerW k i = phase i*bits i*falling i (Z.of_nat k).
Proof. unfold powerW,weight;rewrite fall_eq;ring. Qed.
Lemma stepW k i : powerW k (S i)=(-2)*(Z.of_nat k-Z.of_nat i)*powerW k i.
Proof.
  rewrite !exactW,twice;unfold phase;rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia.
  cbn [falling];ring.
Qed.
