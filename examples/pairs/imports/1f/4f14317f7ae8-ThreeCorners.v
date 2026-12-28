(* Integer pairs u+v*w with w^2+w+1=0. A factor with nonzero
   residue modulo 2 is a unit for the tests at all higher levels. *)
From Stdlib Require Import Arith Lia ZArith Ring.
Require Import PolynomialRows SplitRows.
Open Scope Z_scope.

Record E := pt { x0:Z; x1:Z }.
Definition C z := pt z 0.
Definition wp x y := pt (x0 x+x0 y) (x1 x+x1 y).
Definition wt x y :=
  pt (x0 x*x0 y - x1 x*x1 y) (x0 x*x1 y+x1 x*x0 y-x1 x*x1 y).
Definition wn x := pt (-x0 x) (-x1 x).
Definition ws x y := wp x (wn y).
Infix "+@" := wp (at level 50, left associativity).
Infix "-@" := ws (at level 50, left associativity).
Infix "*@" := wt (at level 40, left associativity).
Lemma ringE : ring_theory (C 0) (C 1) wp wt ws wn eq.
Proof.
  constructor;intros;repeat match goal with x:E |- _=>destruct x end;
    unfold ws,wp,wt,wn,C;cbn [x0 x1];f_equal;ring.
Qed.
Add Ring corners : ringE.
Lemma cplus x y : C (x+y)=C x+@C y.
Proof. reflexivity. Qed.
Lemma ctimes x y : C (x*y)=C x*@C y.
Proof. unfold C,wt;cbn [x0 x1];f_equal;ring. Qed.
Lemma cminus x y : C (x-y)=C x-@C y.
Proof. reflexivity. Qed.
Lemma cinj x y : C x=C y -> x=y.
Proof. intro Q;now inversion Q. Qed.
Lemma scaleE b x : C b*@x=pt (b*x0 x) (b*x1 x).
Proof. unfold C,wt;cbn [x0 x1];f_equal;ring. Qed.
Lemma cancelE b x y : b<>0 -> C b*@x=C b*@y -> x=y.
Proof. intros B H. rewrite !scaleE in H. destruct x,y;cbn [x0 x1] in H. inversion H;f_equal;nia. Qed.
Definition high (i:nat) z := exists v,z=C (bits i)*@v.
Definition near (i:nat) x y := high i (x-@y).
Definition unit z := ~(high 1 z).
Definition layer i z := exists v,unit v /\ z=C (bits i)*@v.

Lemma high_iff i z : high i z <-> (bits i|x0 z) /\ (bits i|x1 z).
Proof.
  split.
  - intros [w ->]. rewrite scaleE. cbn [x0 x1]. split;apply Z.divide_factor_l.
  - destruct z as [a b]. cbn [x0 x1]. intros [[u U] [v V]].
    exists (pt u v). rewrite scaleE. cbn [x0 x1];f_equal;nia.
Qed.
Lemma high_c i z : high i (C z) <-> (bits i|z).
Proof. rewrite high_iff. cbn [C x0 x1]. split;[tauto|intro;split;auto;apply Z.divide_0_r]. Qed.
Lemma high_add i x y : high i x -> high i y -> high i (x+@y).
Proof. intros [a ->] [b ->]. exists (a+@b);ring. Qed.
Lemma high_sub i x y : high i x -> high i y -> high i (x-@y).
Proof. intros [a ->] [b ->]. exists (a-@b);ring. Qed.
Lemma high_right i x y : high i x -> high i (x*@y).
Proof. intros [a ->]. exists (a*@y);ring. Qed.
Lemma high_left i x y : high i y -> high i (x*@y).
Proof. intro Y. rewrite (Rmul_comm ringE);now apply high_right. Qed.

Definition norm z := x0 z*x0 z-x0 z*x1 z+x1 z*x1 z.
Lemma norm_mul x y : norm (x*@y)=norm x*norm y.
Proof. unfold norm,wt;cbn [x0 x1];ring. Qed.
Lemma odd_norm z : unit z <-> Z.Odd (norm z).
Proof.
  unfold unit,norm. rewrite high_iff.
  change (~((2|x0 z) /\ (2|x1 z)) <-> Z.Odd (x0 z*x0 z-x0 z*x1 z+x1 z*x1 z)).
  split.
  - intro H. pose proof (Z.div_mod (x0 z) 2 ltac:(lia)).
    pose proof (Z.div_mod (x1 z) 2 ltac:(lia)).
    pose proof (Z.mod_pos_bound (x0 z) 2 ltac:(lia)).
    pose proof (Z.mod_pos_bound (x1 z) 2 ltac:(lia)).
    assert (B: x0 z mod 2=0 \/ x0 z mod 2=1) by lia.
    assert (D: x1 z mod 2=0 \/ x1 z mod 2=1) by lia.
    assert (N:x0 z mod 2=0 -> x1 z mod 2=0 -> False).
    { intros;apply H;split;apply Z.mod_divide;lia. }
    assert (W:forall x,x mod 2=1 -> Z.Odd x).
    { intros x X. exists (x/2);pose proof (Z.div_mod x 2 ltac:(lia));lia. }
    apply W. destruct B as [A|A];destruct D as [E|E];try tauto.
    all: rewrite Z.add_mod,Zminus_mod,(Z.mul_mod (x0 z) (x0 z)),(Z.mul_mod (x0 z) (x1 z)),(Z.mul_mod (x1 z) (x1 z)),A,E by lia;reflexivity.
  - intros [a A] [[p P] [q Q]]. rewrite P,Q in A.
    replace (p*2*(p*2)-p*2*(q*2)+q*2*(q*2)) with (4*(p*p-p*q+q*q)) in A by ring;lia.
Qed.
Lemma unit_times x y : unit x -> unit y -> unit (x*@y).
Proof.
  rewrite !odd_norm,norm_mul. intros [a ->] [b ->]. exists (2*a*b+a+b);ring.
Qed.
Lemma product i j x y : layer i x -> layer j y -> layer (i+j) (x*@y).
Proof.
  intros [a [A ->]] [b [B ->]].
  exists (a*@b). split;[now apply unit_times|rewrite concat,ctimes;ring].
Qed.
Lemma layer_exact i z : layer i z -> high i z /\ ~high (S i) z.
Proof.
  intros [a [A ->]]. split;[now exists a|]. intros [b B].
  rewrite twice,ctimes in B.
  apply A. exists b. change (a=C 2*@b).
  apply (cancelE (bits i) _ _ (nonzero _)). rewrite B;ring.
Qed.
Lemma split_layer i z : high i z -> ~high (S i) z -> layer i z.
Proof.
  intros [a ->] H. exists a;split;[|reflexivity]. intros [b B].
  apply H;exists b. change (a=C 2*@b) in B. rewrite twice,ctimes,B;ring.
Qed.

Lemma high_down i j z : (i<=j)%nat -> high j z -> high i z.
Proof. rewrite !high_iff. intros H [U V]. split;now apply (lower _ _ _ H). Qed.

Lemma layer_transport i z y : layer i z -> near (S i) y z -> layer i y.
Proof.
  intros A B. destruct (layer_exact _ _ A) as [G H]. apply split_layer.
  - replace y with (y-@z+@z) at 1 by ring.
    apply high_add;[apply (high_down _ (S i));[lia|exact B]|exact G].
  - intro U;apply H. replace z with (y-@(y-@z)) at 1 by ring. now apply high_sub.
Qed.
Lemma same_layer i j z : layer i z -> layer j z -> i=j.
Proof.
  intros L R. destruct (layer_exact _ _ L) as [X U]. destruct (layer_exact _ _ R) as [Y V].
  destruct (Nat.lt_trichotomy i j) as [H|[H|H]];auto.
  - exfalso;exact (U (high_down _ _ _ H Y)).
  - exfalso;exact (V (high_down _ _ _ H X)).
Qed.
Lemma simple : layer 0 (C 1).
Proof. apply split_layer;rewrite high_c;[apply Z.divide_1_l|intros [u U];change (1=u*2) in U;lia]. Qed.
Lemma base i : layer i (C (bits i)).
Proof. exists (C 1). split;[unfold unit;exact (proj2 (layer_exact _ _ simple))|ring]. Qed.

Definition omega := pt 0 1.
Definition focus a d := C a+@C (bits d)*@omega.
Fixpoint height x d :=
  match d with O=>O | S j=>if x mod 2=?0 then S (height (x/2) j) else O end.
Fixpoint trimmed x d :=
  match d with O=>focus x 0 | S j=>if x mod 2=?0 then trimmed (x/2) j else focus x (S j) end.
Lemma low_height x d : (height x d<=d)%nat.
Proof.
  revert x;induction d;intro x;[easy|]. cbn [height]. destruct (x mod 2=?0);[apply le_n_S,IHd|lia].
Qed.
Lemma raw x d :
   unit (trimmed x d) /\ focus x d=C (bits (height x d))*@trimmed x d.
Proof.
  revert x;induction d;intro x;cbn [trimmed height].
  - split.
    + unfold unit;rewrite high_iff. intros [_ [u U]].
      change (1=u*2) in U;lia.
    + change (focus x O=C 1*@focus x O). ring.
  - destruct (Z.eqb_spec (x mod 2) 0) as [E|N].
    + destruct (IHd (x/2)) as [A B];split;[assumption|].
      rewrite twice,ctimes,<- (Rmul_assoc ringE),<-B.
      unfold focus. rewrite twice,ctimes.
      replace (C x) with (C 2*@C (x/2)) by
        (rewrite <-ctimes;f_equal;pose proof (Z.div_mod x 2 ltac:(lia));lia). ring.
    + split;[|change (focus x (S d)=C 1*@focus x (S d));ring].
      unfold unit,focus;rewrite high_iff,scaleE. intros [U _]. cbn [omega C wp x0 x1] in U.
      replace (x+bits (S d)*0) with x in U by ring. now apply N,Z.mod0_divide.
Qed.

Lemma factor_read a d r :
  layer (height (a-r) d) (focus a d-@C r).
Proof.
  destruct (raw (a-r) d) as [U H]. exists (trimmed (a-r) d).
  split;[exact U|]. rewrite <-H. unfold focus;rewrite cminus;ring.
Qed.

(* Each linear factor pays one unit at exactly one child whenever
   it paid an extra unit at the current address. *)
Theorem balance x d :
  (3*height x (S d) = height x d + height x (S (S d)) +
     height (x+bits (S d)) (S (S d)))%nat.
Proof.
  revert x;induction d as [|d I];intro x.
  - assert (B: bits 1=2) by reflexivity. rewrite B.
    assert (V:(x+2)/2=x/2+1) by (apply (Z.div_add x 1 2);lia).
    assert (U:(x+2) mod 2=x mod 2) by (apply (Z.mod_add x 1 2);lia).
    cbn [height]. rewrite V,U. destruct (Z.eqb_spec (x mod 2) 0);[|reflexivity].
    pose proof (Z.div_mod (x/2) 2 ltac:(lia)).
    pose proof (Z.div_mod (x/2+1) 2 ltac:(lia)).
    pose proof (Z.mod_pos_bound (x/2) 2 ltac:(lia)).
    pose proof (Z.mod_pos_bound (x/2+1) 2 ltac:(lia)).
    destruct (Z.eqb_spec (x/2 mod 2) 0);
      destruct (Z.eqb_spec ((x/2+1) mod 2) 0);lia.
  - set (p:=bits (S (S d))).
    assert (R:(x+p) mod 2=x mod 2).
    { unfold p;rewrite twice,Z.mul_comm. apply Z.mod_add;lia. }
    assert (Y:(x+p)/2=x/2+bits (S d)).
    { unfold p. rewrite twice,Z.mul_comm. apply Z.div_add;lia. }
    unfold height at 1 2 3 4;fold height.
    rewrite R,Y. destruct (x mod 2=?0) eqn:E.
    + specialize (I (x/2)). cbn [height] in I;lia.
    + reflexivity.
Qed.
