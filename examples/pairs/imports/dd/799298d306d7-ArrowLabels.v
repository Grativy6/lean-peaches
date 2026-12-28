(* Every coordinate of a ticket has the same sqrt(2) contribution.
   The last two labels multiply the two horizontal vectors. *)
From Stdlib Require Import Reals Psatz Arith ZArith Ring.
Require Import ArrowRadicals ArrowFrame.
Open Scope Z_scope.
Record label := mark { a0:Z; a5:Z; b0:Z; b5:Z; c0:Z; c5:Z; h2:Z; ha:Z; hb:Z }.
Definition empty := mark 0 0 0 0 0 0 0 0 0.
Definition mix x y := mark (a0 x+a0 y) (a5 x+a5 y) (b0 x+b0 y) (b5 x+b5 y)
   (c0 x+c0 y) (c5 x+c5 y) (h2 x+h2 y) (ha x+ha y) (hb x+hb y).
Definition times k x := mark (k*a0 x) (k*a5 x) (k*b0 x) (k*b5 x)
   (k*c0 x) (k*c5 x) (k*h2 x) (k*ha x) (k*hb x).
Definition diff x y := mix x (times (-1) y).
Open Scope R_scope.

Definition entry a b c := IZR a+IZR b*sqrt 5+IZR c*sqrt 2.
Definition plain t := pt (entry (a0 t) (a5 t) (h2 t))
  (entry (b0 t) (b5 t) (h2 t)) (entry (c0 t) (c5 t) (h2 t)).
Definition openMark A B t := add (plain t) (turn A B (IZR (ha t)) (IZR (hb t))).
Definition actual A B t := mul (1/12) (openMark A B t).

Lemma ext x y : px x=px y -> py x=py y -> pz x=pz y -> x=y.
Proof. destruct x,y;cbn;intros;subst;easy. Qed.

Ltac open_coords :=
  unfold actual,openMark,turn,plain,entry,add,mul,zero in *;
  cbn [px py pz a0 a5 b0 b5 c0 c5 h2 ha hb];
  repeat first [rewrite plus_IZR|rewrite mult_IZR|rewrite minus_IZR|rewrite opp_IZR].
Lemma actual_add A B x y :
   actual A B (mix x y)=add (actual A B x) (actual A B y).
Proof. unfold mix;apply ext;open_coords;ring. Qed.
Lemma actual_times A B k x :
   actual A B (times k x)=mul (IZR k) (actual A B x).
Proof. unfold times;apply ext;open_coords;ring. Qed.
Lemma actual_diff A B x y :
   actual A B (diff x y)=sub (actual A B x) (actual A B y).
Proof. unfold diff,sub;rewrite actual_add,actual_times;reflexivity. Qed.
Lemma actual_zero A B : actual A B empty=zero.
Proof. unfold empty;apply ext;open_coords;ring. Qed.

Lemma area x y z :
  entry x y z ^ 2 = (IZR x)^2+5*(IZR y)^2+2*IZR x*IZR y*sqrt 5+
     2*(IZR z)^2+2*(IZR x+IZR y*sqrt 5)*IZR z*sqrt 2.
Proof.
  unfold entry.
  replace ((IZR x+IZR y*sqrt 5+IZR z*sqrt 2)^2) with
    (IZR x^2+(sqrt 5)^2*IZR y^2+2*IZR x*IZR y*sqrt 5+
      (sqrt 2)^2*IZR z^2+2*(IZR x+IZR y*sqrt 5)*IZR z*sqrt 2) by ring.
  rewrite rad5,rad2;ring.
Qed.
Lemma immobile a b c d e f i j :
    norm (pt (entry a b 0) (entry c d 0) (entry e f 0))=
     144*IZR i^2+168*IZR j^2+(126*IZR i^2-72*IZR i*IZR j)*sqrt 5+
       (-54*IZR i^2+72*IZR j^2)*sqrt 2+6*(3*IZR i-2*IZR j)^2*sqrt 5*sqrt 2 ->
    i=0%Z /\ j=0%Z.
Proof.
  intro T. unfold norm in T;cbn [px py pz] in T. rewrite !area in T.
  assert (E:v (a^2+5*b^2+c^2+5*d^2+e^2+5*f^2-144*i^2-168*j^2)
     (2*a*b+2*c*d+2*e*f-126*i^2+72*i*j) (54*i^2-72*j^2) (-6*(3*i-2*j)^2)=0).
  { unfold v. repeat first [rewrite plus_IZR|rewrite minus_IZR|rewrite mult_IZR|
      rewrite <- (pow_IZR _ 2)]. lra. }
  destruct (free _ _ _ _ E) as [_ [_ [C D]]].
  clear - C D. apply Z.eq_mul_0 in D as [D|D];[discriminate|].
  apply Z.pow_eq_0 in D;[|lia]. assert (3*i=2*j)%Z by lia.
  assert ((3*i)^2=(2*j)^2)%Z by now rewrite H.
  replace ((3*i)^2)%Z with (9*i^2)%Z in H0 by ring.
  replace ((2*j)^2)%Z with (4*j^2)%Z in H0 by ring.
  assert (X:(i^2=0)%Z) by lia. apply Z.pow_eq_0 in X;lia.
Qed.
Lemma vanish A B x : frame A B -> actual A B x=zero -> x=empty.
Proof.
  destruct x as [a b c d e f t i j]. intros F X.
  unfold actual,openMark,plain in X. cbn [a0 a5 b0 b5 c0 c5 h2 ha hb] in X.
  set (u:=turn A B (IZR i) (IZR j)) in *.
  pose proof (plane _ _ (IZR i) (IZR j) F) as L. fold u in L.
  unfold horizontal,u,turn,add,mul in L;cbn [px py pz] in L. unfold mul,add,zero in X;cbn [px py pz] in X.
  injection X as X Y Z0.
  assert (T:v (a+c+e) (b+d+f) (3*t) 0=0).
  { unfold v. rewrite !plus_IZR,mult_IZR. unfold entry in X,Y,Z0. lra. }
  destruct (free _ _ _ _ T) as [_ [_ [G _]]]. assert (t=0)%Z by lia. subst t.
  pose proof (gram _ _ (IZR i) (IZR j) F) as U. fold u in U.
  assert (P:norm (pt (entry a b 0) (entry c d 0) (entry e f 0))=norm u).
  { unfold norm,u,turn,add,mul;cbn [px py pz]. nra. }
  rewrite <-P in U. destruct (immobile _ _ _ _ _ _ _ _ U) as [I J].

  rewrite I,J in X,Y,Z0. cbn [px py pz] in X,Y,Z0.
  assert (Z1:forall p q,entry p q 0=0 -> p=0%Z /\ q=0%Z).
  { intros p q E. assert (G0:v p q 0 0=0) by (unfold v,entry in *;lra).
    destruct (free _ _ _ _ G0);tauto. }
  destruct (Z1 a b ltac:(lra)) as [-> ->],(Z1 c d ltac:(lra)) as [-> ->],(Z1 e f ltac:(lra)) as [-> ->].
  subst i j;easy.
Qed.
Lemma by_fields x y :
  a0 x=a0 y -> a5 x=a5 y -> b0 x=b0 y -> b5 x=b5 y -> c0 x=c0 y -> c5 x=c5 y -> h2 x=h2 y -> ha x=ha y -> hb x=hb y -> x=y.
Proof. destruct x,y;cbn;intros;subst;easy. Qed.
Lemma cancel x y : (x+ -1*y=0)%Z -> x=y.
Proof. lia. Qed.
Theorem inject A B x y : frame A B -> actual A B x=actual A B y -> x=y.
Proof.
  intros H K. assert (D:actual A B (diff x y)=zero).
  { rewrite actual_diff,K. unfold sub,add,mul,zero. cbn [px py pz]. apply ext;cbn [px py pz];ring. }
  apply vanish in D;[|exact H].
  apply by_fields;apply cancel;
    [exact (f_equal a0 D)|exact (f_equal a5 D)|exact (f_equal b0 D)|exact (f_equal b5 D)|exact (f_equal c0 D)|exact (f_equal c5 D)|exact (f_equal h2 D)|exact (f_equal ha D)|exact (f_equal hb D)].
Qed.
