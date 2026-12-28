(* Homogeneous integer evaluation with an arbitrary common denominator.
   A point of order h is (2^h*u)/v with u and v odd. *)
From Stdlib Require Import Arith PeanoNat ZArith Lia.
Open Scope Z_scope.
Definition Form := Z->Z->Z.
Definition two (i:nat) := 2^Z.of_nat i.
Definition power (x:Z) (i:nat) := x^Z.of_nat i.

Inductive shape : nat -> Z -> Form -> Prop :=
| initial : forall c f, (forall x y, f x y=c) -> shape 0 c f
| extend : forall n a f c g, shape n a g ->
    (forall x y, f x y = c*power y (S n)+x*g x y) -> shape (S n) a f.

Definition reads (n q:nat) (f:Form) (h:nat) :=
   exists u v, Z.Odd u /\ Z.Odd v /\ (two (q+n*h)|f (two h*u) v).
Definition rising (h:nat->nat) :=
   forall i j, (i<j)%nat -> (h i<h j)%nat.

Lemma plus i j : two (i+j)=two i*two j.
Proof. unfold two. rewrite Nat2Z.inj_add,Z.pow_add_r by lia;reflexivity. Qed.
Lemma next i : two (S i)=2*two i.
Proof. unfold two. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia;reflexivity. Qed.
Lemma next_p x i : power x (S i)=x*power x i.
Proof. unfold power. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia;reflexivity. Qed.
Lemma positive n : 0<two n.
Proof. unfold two. apply Z.pow_pos_nonneg;lia. Qed.
Lemma before i j (le:(i<=j)%nat) : (two i|two j).
Proof. replace j with ((j-i)+i)%nat by lia. rewrite plus. apply Z.divide_factor_r. Qed.

Lemma odd_cancel q d z (odd:Z.Odd d) (hit:(two q|d*z)) : (two q|z).
Proof.
  revert z hit. induction q as [|q ih]; intros z hit.
  - change (1|z);apply Z.divide_1_l.
  - rewrite next in hit. destruct hit as [y eq]. destruct odd as [b eb].
    set (s:=y*two q-b*z).
    assert (tw:z=2*s) by (unfold s;rewrite eb in eq;nia).
    assert (split:(two q|d*s)) by (exists y;rewrite tw in eq;nia).
    destruct (ih s split) as [w ew]. exists w. rewrite next,tw,ew;ring.
Qed.
Lemma odd_mul a b (p:Z.Odd a) (q:Z.Odd b) : Z.Odd (a*b).
Proof. destruct p as [x eq],q as [y ey]. exists (2*x*y+x+y). rewrite eq,ey;ring. Qed.
Lemma odd_power n v (par:Z.Odd v) : Z.Odd (power v n).
Proof.
  induction n. exists 0;reflexivity.
  rewrite next_p;apply odd_mul;assumption.
Qed.

Lemma scaling n a f (ok:shape n a f) s :
    shape n (s*a) (fun x y=>s*f x y).
Proof.
  induction ok as [c f eq|n a f c g sh ih H].
  - constructor. intros. rewrite eq. reflexivity.
  - eapply extend with (c:=s*c) (g:=fun x y=>s*g x y);[assumption|].
    intros. rewrite H. ring.
Qed.

Lemma increment n a f (ok:shape (S n) a f) d :
    shape (S n) a (fun x y=>d*power y (S n)+f x y).
Proof.
  inversion ok as [|m b F c g sh eq];subst.
  eapply extend with (c:=d+c) (g:=g);[assumption|]. intros x y. rewrite eq;ring.
Qed.

(* Homogeneous form of dividing out the point (x/b).
   The top coefficient is multiplied by the odd power b^n. *)
Theorem drop n a f (ok:shape (S n) a f) x b :
    exists g, shape n (power b n*a) g /\
      forall u v, (b*u-x*v)*g u v=power b (S n)*f u v-power v (S n)*f x b.
Proof.
  revert a f ok. induction n as [|n ih];intros a f ok;
    inversion ok as [|m w P c g sh eq];subst.
  - inversion sh as [l H C|];subst.
    exists (fun _ _=>a). split.
    + change (shape 0 (1*a) (fun _ _=>a)). rewrite Z.mul_1_l. constructor;reflexivity.
    + intros. rewrite !eq,!C,!next_p. unfold power. rewrite !Nat2Z.inj_0,!Z.pow_0_r; ring.
  - destruct (ih _ _ sh) as [q [sq diff]].
    exists (fun u v=>g x b*power v (S n)+u*(b*q u v)). split.
    + rewrite next_p,<-Z.mul_assoc.
      eapply extend with (g:=fun u v=>b*q u v) (c:=g x b); [exact (scaling _ _ _ sq b)|].
      intros;reflexivity.
    + intros u v. rewrite (eq u v),(eq x b).
      rewrite (next_p v (S n)),(next_p b (S n)).
      replace ((b*u-x*v)*(g x b*power v (S n)+u*(b*q u v))) with
        ((b*u-x*v)*(g x b*power v (S n))+b*u*((b*u-x*v)*q u v)) by ring.
      rewrite diff. ring.
Qed.

Lemma difference h H u v w b (sep:(h<H)%nat) (ou:Z.Odd u) (ob:Z.Odd b) :
    exists d, Z.Odd d /\ b*(two h*u)-(two H*w)*v=two h*d.
Proof.
  destruct (before (S h) H sep) as [y eq].
  rewrite next in eq. exists (b*u-2*y*w*v). split.
  - destruct (odd_mul b u ob ou) as [z good]. exists (z-y*w*v). rewrite good;ring.
  - rewrite eq;ring.
Qed.

Lemma descend n r (f g:Form) h H w b (ob:Z.Odd b)
    (upper:(two (r+S n*H)|f (two H*w) b)) (sep:(h<H)%nat)
    (diff:forall u v, (b*u-two H*w*v)*g u v=power b (S n)*f u v-power v (S n)*f (two H*w) b)
    (paid:reads (S n) r f h) : reads n r g h.
Proof.
  destruct paid as [u [v [ou [ov low]]]].
  exists u,v. split;[exact ou|]. split;[exact ov|].
  destruct (difference h H u v w b sep ou ob) as [d [od eq]].
  apply (odd_cancel _ d _ od).
  assert (raw:(two (r+S n*h)|(b*(two h*u)-two H*w*v)*g (two h*u) v)).
  { rewrite diff. apply Z.divide_sub_r.
    - apply Z.divide_mul_r;exact low.
    - apply Z.divide_mul_r. eapply Z.divide_trans;[|exact upper].
      apply before; nia. }
  rewrite eq, <-Z.mul_assoc in raw.
  replace (r+S n*h)%nat with (h+(r+n*h))%nat in raw by nia.
  rewrite plus in raw.
  destruct raw as [s pay]. exists s.
  apply (Z.mul_reg_l _ _ (two h) ltac:(pose proof (positive h);lia)).
  rewrite pay;ring.
Qed.

Theorem leading n a f r h (ok:shape n a f) (inc:rising h)
    (many:forall i, (i<=n)%nat -> reads n r f (h i)) : (two r|a).
Proof.
  revert a f ok many. induction n as [|n ih];intros a f ok many.
  - inversion ok as [c P eq|];subst. destruct (many 0%nat ltac:(lia)) as [x [y [_ [_ price]]]].
    rewrite eq in price. replace (r+0*h 0%nat)%nat with r in price by lia. exact price.
  - destruct (many (S n) ltac:(lia)) as [w [b [_ [ob paid]]]].
    destruct (drop _ _ _ ok (two (h (S n))*w) b) as [g [lower diff]].
    apply (odd_cancel _ _ _ (odd_power n b ob)).
    apply (ih _ g lower). intros i low. apply (descend n r f g _ _ _ b ob paid).
    + apply inc;lia.
    + assumption.
    + apply many;lia.
Qed.

(* Construct homogeneous products having roots at any n listed orders. *)
Lemma factor n a f (ok:shape n a f) t :
    shape (S n) a (fun u v=>(u-t*v)*f u v).
Proof.
  induction ok as [a f eq|n a f c g sh ih eq].
  - eapply extend with (c:=-t*a) (g:=f);[constructor;assumption|].
    intros u v. rewrite eq,next_p. change (power v 0) with 1. ring.
  - eapply extend with (c:=-t*c)
       (g:=fun u v=>c*power v (S n)+(u-t*v)*g u v).
    + exact (increment _ _ _ ih c).
    + intros u v. rewrite eq,(next_p v (S n));ring.
Qed.

Fixpoint product (h:nat->nat) (n:nat) (x y:Z) :=
   match n with
   | O => 1
   | S t => (x-two (h t)*y)*product h t x y
   end.
Lemma monic h n : shape n 1 (product h n).
Proof.
  induction n.
  - constructor. reflexivity.
  - exact (factor _ _ _ IHn (two (h n))).
Qed.

Lemma has_root h n i (low:(i<n)%nat) : product h n (two (h i)) 1=0.
Proof.
  induction n; [lia|].
  cbn [product]. destruct (Nat.eq_dec i n).
  - subst;ring.
  - rewrite IHn by lia;ring.
Qed.
