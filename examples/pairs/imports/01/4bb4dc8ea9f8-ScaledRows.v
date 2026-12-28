(* Low coefficients that also control every integer difference quotient.
   At scale r, a stationary reading is odd and a moving reading has odd slope. *)
From Stdlib Require Import ZArith Lia Arith Ring.
Require Import PolynomialRows SplitRows.
Open Scope Z_scope.

Definition line := Z -> Z.
Definition digit (b:bool) : Z := if b then 1 else 0.
Definition smooth (f:line) := forall t h, (h | f (t+h)-f t).
Definition deep (r:nat) (f:line) :=
   (bits r | f 0) /\ forall t h,(bits r * h | f (t+h)-f t).
Definition slope (r:nat) (b:bool) (f:line) :=
   (exists z, f 0=bits r*z /\ (b=false -> exists j,z=1+2*j)) /\
   (forall t h, exists w, f (t+h)-f t=bits r*h*(digit b+2*w)).

Lemma at_zero r b f : slope r b f -> forall t,exists z,
    f t=bits r*z /\ (b=false -> exists j,z=1+2*j).
Proof.
  intros [[a [A U]] D] t.
  destruct (D 0 t) as [w W]; rewrite Z.add_0_l in W.
  exists (a+t*(digit b+2*w));split.
  - rewrite Z.mul_add_distr_l,<-A,Z.mul_assoc,<-W. ring.
  - intro B;destruct (U B) as [j J];exists (j+t*w);subst b. unfold digit;nia.
Qed.

Lemma at_deep r f : deep r f -> forall t,(bits r | f t).
Proof.
  intros [[a A] D] t.
  destruct (D 0 t) as [w W]. rewrite Z.add_0_l in W.
  exists (a+w*t); rewrite Z.mul_add_distr_r,<-A.
  replace (w*t*bits r) with (w*(bits r*t)) by ring; rewrite <-W;ring.
Qed.

Lemma deep_down r s f : (s<=r)%nat -> deep r f -> deep s f.
Proof.
  intros E [A D]. split;[eapply lower;eauto|].
  intros t h. eapply Z.divide_trans; [|apply D].
  apply Z.mul_divide_mono_r, raise_bits,E.
Qed.

Lemma times_dvd a b c d : (a|c) -> (b|d) -> (a*b | c*d).
Proof. intros [x ->] [y ->];exists (x*y);ring. Qed.

Lemma deep_times i j f g : deep i f -> deep j g ->
   deep (i+j) (fun t=>f t*g t).
Proof.
  intros F G;unfold deep. rewrite concat;split.
  - apply times_dvd;[apply F|apply G].
  - intros t h. replace (f (t+h)*g (t+h)-f t*g t) with
       ((f (t+h)-f t)*g (t+h)+f t*(g (t+h)-g t)) by ring.
    apply Z.divide_add_r.
    + replace (bits i*bits j*h) with (bits i*h*bits j) by ring.
      apply times_dvd;[apply F|apply at_deep,G].
    + rewrite <- Z.mul_assoc. apply times_dvd;[apply at_deep,F|apply G].
Qed.

Lemma deep_const r z : (bits r|z) -> deep r (fun _=>z).
Proof. intro D;split;[assumption|intros;rewrite Z.sub_diag;apply Z.divide_0_r]. Qed.

Lemma deep_slope i b f : slope i b f -> deep i f.
Proof.
  intros [[z [G _]] T]. split;[exists z;rewrite G;ring|].
  intros x h. destruct (T x h) as [u U]. exists (digit b+2*u);rewrite U;ring.
Qed.

Lemma slope_same i b f g : slope i b f -> (forall t, f t=g t) -> slope i b g.
Proof.
  intros [[x [X Z]] D] E. split.
  - exists x; rewrite <-E;auto.
  - intros t h;rewrite <-!E. apply D.
Qed.
Lemma deep_same i f g : deep i f -> (forall t, f t=g t) -> deep i g.
Proof.
  intros [A D] E. split;[rewrite <-E|intros;rewrite <-!E];auto.
Qed.

Lemma preserve i b f g : slope i b f -> deep (S i) g -> slope i b (fun t=>f t+g t).
Proof.
  intros [[x [X Z]] D] [[m M] P]. split.
  - exists (x+2*m). rewrite twice in M. split.
    + rewrite X,M;ring.
    + intro B. destruct (Z B) as [u U]. exists (u+m). rewrite U;ring.
  - intros t h. destruct (D t h) as [u U]. destruct (P t h) as [v V].
    exists (u+v). rewrite twice in V.
    replace (f (t+h)+g (t+h)-(f t+g t)) with ((f (t+h)-f t)+(g (t+h)-g t)) by ring.
    rewrite U,V. ring.
Qed.

Lemma one_live i j b f g : slope i b f -> slope j false g ->
  slope (i+j) b (fun t=>f t*g t).
Proof.
  intros F G. unfold slope;rewrite concat;split.
  - destruct (at_zero _ _ _ F 0) as [a [A U]], (at_zero _ _ _ G 0) as [z [Z V]].
    exists (a*z);split;[rewrite A,Z;ring|].
    intro B;destruct (U B) as [p P], (V eq_refl) as [q Q].
    exists (p+q+2*p*q). rewrite P,Q;ring.
  - intros t h. destruct (at_zero _ _ _ F t) as [a [A _]],
      (at_zero _ _ _ G (t+h)) as [z [Z V]], (V eq_refl) as [r R].
    destruct (proj2 F t h) as [u U],(proj2 G t h) as [v V'].
    exists (u+digit b*r+2*u*r+a*v). cbn [digit] in V'.
    replace (f (t+h)*g (t+h)-f t*g t) with
         ((f (t+h)-f t)*g (t+h)+ f t*(g (t+h)-g t)) by ring.
    rewrite U,V',A,Z,R;ring.
Qed.

Lemma multiply i j b c f g : slope i b f -> slope j c g ->
   (b=true -> c=false) -> slope (i+j) (b||c) (fun t=>f t*g t).
Proof.
  intros F G M. destruct c.
  - destruct b;[discriminate (M eq_refl)|].
    rewrite Nat.add_comm. eapply slope_same;[exact (one_live _ _ _ _ _ G F)|intros;ring].
  - now rewrite Bool.orb_false_r;apply one_live.
Qed.

(* Removing a known common factor, including its odd part. *)
Lemma undo i k c b f : smooth f -> c<>0 -> depth c=k ->
   slope (i+k) b (fun t=>c*f t) -> slope i b f.
Proof.
  intros smoothF N E [[a [A U]] D]. subst k. destruct (extract c N) as [u H].
  split.
  - assert (L:(bits i|f 0)) by (eapply (strip c _ _ _ N);[apply le_n|exists a;rewrite A;ring]).
    destruct L as [w W]. exists w;split;[rewrite W;ring|].
    intro B;destruct (U B) as [s S0]. exists (s-u*w).
    rewrite concat in A. rewrite H in A at 1. rewrite W,S0 in A.
    assert (Y: (2*u+1)*w=1+2*s).
    { apply (Z.mul_reg_l _ _ (bits i*bits (depth c)));[apply Z.neq_mul_0;split;apply nonzero|].
      transitivity (bits (depth c)*(2*u+1)*(w*bits i));[ring|rewrite A;ring]. }
    nia.
  - intros t h. destruct (D t h) as [z Z0].
    rewrite concat in Z0. rewrite <-Z.mul_sub_distr_l in Z0.
    rewrite H in Z0 at 1.
    assert (Y:(2*u+1)*(f (t+h)-f t)=bits i*h*(digit b+2*z)).
    { apply (Z.mul_reg_l _ _ (bits (depth c)));[apply nonzero|].
      rewrite Z.mul_assoc,Z0;ring. }
    destruct (Z.eq_dec h 0) as [->|P].
    { exists 0;rewrite Z.add_0_r;ring. }
    destruct (smoothF t h) as [w W].
    assert (V:(2*u+1)*w=bits i*(digit b+2*z)).
    { apply (Z.mul_reg_r _ _ h P). rewrite <-Z.mul_assoc,<-W,Y;ring. }
    assert (Q:(bits i|w)).
    { apply (discard i u). rewrite V;apply Z.divide_factor_l. }
    destruct Q as [s S0]. exists (z-u*s). rewrite W,S0. rewrite S0 in V.
    transitivity ((2*u+1)*(s*bits i)*h-2*u*s*bits i*h);[ring|rewrite V;ring].
Qed.
