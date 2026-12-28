(* Room A, 26 December. The recurrence comes from the original
   Window.Seven study. Factor the seventh-power remainder before lifting.
   The cubic uses Room B's common-multiple theorem. *)
From Stdlib Require Import ZArith Lia Arith List.
Require OddArithmetic ShortPrice PolynomialRows RowScale SevenLamps.
Import ListNotations.
Open Scope Z_scope.

Definition P := (Z*Z)%type.
Definition plus (u v:P) : P := (fst u+fst v, snd u+snd v).
Definition times (u v:P) : P :=
  (fst u*fst v-2*snd u*snd v, fst u*snd v+snd u*fst v+snd u*snd v).
Definition scale (c:Z) (u:P) : P := (c*fst u,c*snd u).
Definition one : P := (1,0).
Definition step (u:P) : P := (-2*snd u, fst u+snd u).

Fixpoint seq (n:nat) : P :=
  match n with O=>one | S i=>step (seq i) end.
Fixpoint power (u:P) (n:nat) : P :=
  match n with O=>one | S i=>times (power u i) u end.
Definition two (e:nat) := 2^(Z.of_nat e).

Lemma succ_two e : two (S e)=2*two e.
Proof.
  unfold two. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. reflexivity.
Qed.

Lemma combine n m : seq (n+m)=times (seq n) (seq m).
Proof.
  induction m as [|m ih].
  - rewrite Nat.add_0_r. destruct (seq n). cbn [seq].
    unfold times,one. cbn [fst snd]. f_equal;ring.
  - rewrite Nat.add_succ_r. cbn [seq]. rewrite ih.
    destruct (seq n), (seq m). unfold step,times. cbn [fst snd]. f_equal;ring.
Qed.

Lemma multiple n j : seq (n*j)=power (seq n) j.
Proof.
  induction j as [|j ih].
  - now rewrite Nat.mul_0_r.
  - rewrite Nat.mul_succ_r, combine,ih. reflexivity.
Qed.

Lemma descent e : forall a b:Z,
   (a+b) mod 2=1 -> a*(a+b)+2*b*b=two e ->
   seq e=(a,b) \/ seq e=(-a,-b).
Proof.
  induction e as [|e ih]; intros a b odd norm.
  - change (a*(a+b)+2*b*b=1) in norm.
    assert (square : (2*a+b)*(2*a+b)+7*b*b=4) by nia.
    assert (pos : 0<=(2*a+b)*(2*a+b)) by apply Z.square_nonneg.
    assert (b=0) by nia. subst b. change ((1,0)=(a,0) \/ (1,0)=(-a,-0)).
    assert (a=1 \/ a= -1) by nia. destruct H;subst;[left|right];reflexivity.
  - rewrite succ_two in norm.
    assert (E : a*(a+b) mod 2=0).
    { replace (a*(a+b)) with ((two e-b*b)*2) by nia. apply Z.mod_mul. lia. }
    rewrite Z.mul_mod,odd,Z.mul_1_r,Z.mod_mod in E by lia.
    set (j:=a/2). assert (A : a=2*j).
    { unfold j. pose proof (Z.div_mod a 2 ltac:(lia)). lia. }
    assert (Q : (b+j + -j) mod 2=1).
    { replace (b+j + -j) with b by ring.
      rewrite Z.add_mod, E, Z.add_0_l, Z.mod_mod in odd by lia. exact odd. }
    assert (N : (b+j)*(b+j + -j)+2*(-j)*(-j)=two e).
    { rewrite A in norm. nia. }
    destruct (ih _ _ Q N) as [y|y];cbn [seq];rewrite y;unfold step;cbn [fst snd].
    + left. f_equal;lia.
    + right. f_equal;lia.
Qed.

Lemma step_two n : seq (n+2) = times (seq n) (-2,1).
Proof.
  apply combine.
Qed.

Lemma odd_index j :
    fst (seq (2*j+3)) mod 4=2 /\ snd (seq (2*j+3)) mod 4=3.
Proof.
  induction j as [|j ih]; [split;reflexivity|].
  replace (2*S j+3)%nat with (2*j+3+2)%nat by lia.
  rewrite step_two. unfold times. cbn [fst snd].
  destruct ih as [A B]. pose proof (Z.div_mod (fst (seq (2*j+3))) 4 ltac:(lia)).
  pose proof (Z.div_mod (snd (seq (2*j+3))) 4 ltac:(lia)).
  set (a:=fst (seq (2*j+3))/4). set (b:=snd (seq (2*j+3))/4).
  split; symmetry.
  + apply Z.mod_unique with (q:=-2*a-2*b-3);unfold a,b;lia.
  + apply Z.mod_unique with (q:=a-b-1);unfold a,b;lia.
Qed.

Lemma step_three j :
  let u:=seq (3*j) in
  (fst u-1-3*snd u) mod 7=0 /\ (snd u+Z.of_nat j) mod 7=0.
Proof.
  induction j as [|j ih];[split;reflexivity|].
  rewrite Nat.mul_succ_r, combine, Nat2Z.inj_succ.
  change ((fst (times (seq (3*j)) (-2,-1))-1-3*snd (times (seq (3*j)) (-2,-1))) mod 7=0 /\
          (snd (times (seq (3*j)) (-2,-1))+Z.succ (Z.of_nat j)) mod 7=0).
  unfold times. cbn [fst snd]. cbn zeta in ih.
  destruct (seq (3*j)) as [a b]. cbn [fst snd] in *.
  destruct ih as [A B]. apply Z.mod_divide in A,B;try lia.
  destruct A as [v A],B as [w B]. split;apply Z.mod_divide;try lia.
  + exists (v+2*b). lia.
  + exists (-v+w-b). lia.
Qed.

(* For x=u*(p,q), p=3q mod 7, x²=7u²y. After removing 1+7x,
   divide the binomial tail structurally, with no division of coordinates. *)
Definition tail (x:P) :=
  plus (21,0) (plus (scale 35 x) (plus (scale 35 (power x 2))
    (plus (scale 21 (power x 3)) (plus (scale 7 (power x 4)) (power x 5))))).
Definition short (u:Z) (x y:P) :=
  plus (3,0) (plus (scale 5 x) (plus (scale 5 (power x 2))
     (plus (scale 3 (power x 3)) (plus (power x 4) (times (scale (u*u) y) (power x 3)))))).

Lemma assoc a b c : times a (times b c) = times (times a b) c.
Proof. destruct a,b,c. unfold times. cbn [fst snd]. f_equal;ring. Qed.
Lemma pow_plus x n m : power x (n+m)=times (power x n) (power x m).
Proof.
  induction m as [|m ih].
  - rewrite Nat.add_0_r. cbn [power]. destruct (power x n).
    unfold times,one. cbn [fst snd]. f_equal;ring.
  - rewrite Nat.add_succ_r. cbn [power]. rewrite ih,assoc. reflexivity.
Qed.
Lemma balanced x : power x 4 = times (power x 2) (power x 2).
Proof. exact (pow_plus x 2 2). Qed.
Lemma first x : power x 1=x.
Proof. destruct x. cbn [power]. unfold times,one. cbn [fst snd]. f_equal;ring. Qed.

Lemma binomial7 (x:P) :
  power (plus one x) 7 = plus (plus one (scale 7 x)) (times (times x x) (tail x)).
Proof.
  pose proof (pow_plus (plus one x) 4 3) as H. pose proof (pow_plus x 3 2) as L.
  cbn [Nat.add] in H,L. unfold tail. rewrite H,L,!balanced.
  assert (cube : forall y, power y 3=times (times y y) y).
  { intro y. change (times (times (power y 1) y) y=times (times y y) y). now rewrite first. }
  assert (square : forall y, power y 2=times y y).
  { intro y. change (times (power y 1) y=times y y). now rewrite first. }
  rewrite !cube,!square. destruct x. unfold times,plus,scale,one. cbn [fst snd]. f_equal; ring.
Qed.

Lemma tail7 (x y:P) u (square : times x x=scale (7*u*u) y) :
  tail x=scale 7 (short u x y).
Proof.
  assert (H : power x 5 = times (times x x) (power x 3)).
  { pose proof (pow_plus x 2 3) as L. cbn [Nat.add] in L. rewrite L.
    change (power x 2) with (times (power x 1) x).
    now rewrite first. }
  unfold tail,short. rewrite H,square. destruct x,y.
  rewrite balanced. cbn [power]. unfold plus,times,scale,one. cbn [fst snd]. f_equal;ring.
Qed.

Lemma raise7 u q r :
  let p:=3*q+7*r in
  exists a b, power (1+u*p,u*q) 7=(1+7*u*(p+7*a),7*u*(q+7*b)).
Proof.
  intro p. set (x:=(u*p,u*q)).
  set (y:=(q*q+6*r*q+7*r*r, q*q+2*r*q)).
  assert (H : times x x=scale (7*u*u) y).
  { unfold x,y,p,times,scale. cbn [fst snd]. f_equal;ring. }
  replace (1+u*p,u*q) with (plus one x) by (unfold plus,one,x;cbn [fst snd];f_equal;ring).
  rewrite binomial7, H, (tail7 x y u H).
  set (z:=short u x y). exists (u*fst (times y z)),(u*snd (times y z)).
  unfold x,plus,one,scale,times. cbn [fst snd]. f_equal;ring.
Qed.
