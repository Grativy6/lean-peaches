From Stdlib Require Import Arith ZArith Lia List.
Require Import PolynomialRows SplitRows FixedCosts SlopeBudget Toggle
   MoveTriple ReadIndex Triples DigitPair.
Open Scope Z_scope.
Local Opaque local.

Lemma reduce a b : a mod 4=b mod 4 -> a mod 2=b mod 2.
Proof.
  intro E. pose proof (Z.div_mod a 4 ltac:(lia)).
  pose proof (Z.div_mod b 4 ltac:(lia)).
  replace a with (b+(2*(a/4-b/4))*2) by lia. rewrite Z.mod_add;lia.
Qed.
Lemma equal_tag p c l q u v w :
  c mod 4=u mod 4 -> l mod 4=v mod 4 -> q mod 4=w mod 4 ->
  tag p c l q=tag p u v w.
Proof.
  intros C L Q. unfold tag. apply same_result;[|apply reduce;auto].
  rewrite (Z.add_mod _ _ 4), (Z.add_mod c),!(Z.mul_mod p l),!(Z.mul_mod (p*p) q),
    C,L,Q,<-!Z.mul_mod,<-!Z.add_mod by lia.
  rewrite (Z.add_mod (u mod 4+(p*v) mod 4)),<-(Z.add_mod u (p*v)),<-Z.add_mod by lia. easy.
Qed.
Lemma equal_go p l v : l mod 4=v mod 4 -> follow p l=follow p v.
Proof. intro E. unfold follow. rewrite Z.add_mod,E,<- Z.add_mod by lia;easy. Qed.

Lemma append_zero b s : append b s O=b.
Proof. unfold append,extension. rewrite Nat.mul_0_l,Nat.add_0_r. easy. Qed.
Lemma append_more b s i j :
   append (append b s i) (S s) j=append b s (i+4*j).
Proof.
  unfold append,extension. replace (inputAt (S s)) with (2+inputAt s)%nat by
    (unfold inputAt;lia).
  rewrite Nat.pow_add_r. change (2^2)%nat with 4%nat. ring.
Qed.

Inductive action := lost | separate | carry (right go:bool) | bad.
Definition direction u v l :=
   match u,v with
   | O,O => lost
   | 1%nat,1%nat => separate
   | 2%nat,O => carry false (follow 0 l)
   | O,2%nat => carry true (follow 1 l)
   | _,_=> bad
   end.
Definition plan c l q a (i:nat) :=
   let x:=c+a*Z.of_nat i in direction (tag 0 x l q) (tag 1 x l q) l.

Definition side b s y p u :=
    forall j, mark (append b (S s) j) (child y s p) (S s) u.
Definition rule b s y act :=
  match act with
  | lost => side b s y 0 O /\ side b s y 1 O
  | separate => side b s y 0 1%nat /\ side b s y 1 1%nat
  | carry false go => side b s y 0 2%nat /\ side b s y 1 O /\
                       live b (S s) (child y s 0) go
  | carry true go => side b s y 0 O /\ side b s y 1 2%nat /\
                       live b (S s) (child y s 1) go
  | bad => False
  end.

Lemma routes b s y go : live b s y go -> (s<41)%nat ->
  exists c l q a, (0<=c<4 /\ 0<=l<4 /\ (q=1 \/ q=3) /\ (a=1 \/ a=3)) /\
    go=(l mod 2 =? 0) /\ forall i, plan c l q a i<>bad ->
      rule (append b s i) s y (plan c l q a i).
Proof.
  intros [Y [S0 [c [l [q [F G]]]]]] D.
  destruct (copy _ _ _ _ _ _ S0 F) as [a [A V]].
  exists (c mod 4),(l mod 4),(q mod 4),(a mod 4).
  assert (odd:forall r,r mod 2=1 -> r mod 4=1 \/ r mod 4=3).
  { intros r h. pose proof (Z.mod_pos_bound r 4 ltac:(lia)).
    pose proof (reduce (r mod 4) r ltac:(rewrite Z.mod_mod by lia;easy)).
    pose proof (Z.div_mod (r mod 4) 2 ltac:(lia)). lia. }
  split.
  { split;[apply Z.mod_pos_bound;lia|]. split;[apply Z.mod_pos_bound;lia|].
    split;apply odd;[apply F|easy]. }
  assert (M:(l mod 4) mod 2=l mod 2) by (apply reduce;rewrite Z.mod_mod by lia;easy).
  rewrite M. split;[exact G|].
  intro i. unfold plan. set (x:=c mod 4+a mod 4*Z.of_nat i).
  assert (each:forall p, 0<=p<2 -> side (append b s i) s y p (tag p x (l mod 4) (q mod 4)) /\
      (tag p x (l mod 4) (q mod 4)=2%nat ->
         live (append b s i) (S s) (child y s p) (follow p (l mod 4)))).
  { intros p P.
    assert (one:forall j,
       mark (append (append b s i) (S s) j) (child y s p) (S s) (tag p x (l mod 4) (q mod 4)) /\
       (tag p x (l mod 4) (q mod 4)=2%nat ->
        live (append (append b s i) (S s) j) (S s) (child y s p) (follow p (l mod 4)))).
    { intro j. rewrite append_more.
      destruct (V (i+4*j)%nat) as [u [v [w [B [U [E H]]]]]].
      assert (X:u mod 4=x mod 4).
      { rewrite U. unfold x. rewrite Nat2Z.inj_add,Nat2Z.inj_mul.
        change (Z.of_nat 4) with 4.
        replace (c+a*(Z.of_nat i+4*Z.of_nat j)) with ((c+a*Z.of_nat i)+(a*Z.of_nat j)*4) by ring.
        rewrite Z.mod_add,(Z.add_mod_idemp_l c), (Z.add_mod c (a mod 4*Z.of_nat i)),Z.mul_mod_idemp_l,<-Z.add_mod by lia.
        reflexivity. }
      pose proof (take_step _ s _ _ _ _ _ ltac:(lia) Y P B) as T.
      rewrite (equal_tag p u v w x (l mod 4) (q mod 4) X ltac:(rewrite Z.mod_mod by lia;auto)
          ltac:(rewrite Z.mod_mod by lia;auto)),
        (equal_go p v (l mod 4) ltac:(rewrite Z.mod_mod by lia;auto)) in T. exact T. }
    split;[intro j;exact (proj1 (one j))|].
    specialize (one O). rewrite append_zero in one. exact (proj2 one). }
  destruct (each 0 ltac:(lia)) as [H0 L], (each 1 ltac:(lia)) as [H1 R].
  destruct (tag 0 x (l mod 4) (q mod 4)) as [|[|[|m]]],
           (tag 1 x (l mod 4) (q mod 4)) as [|[|[|n]]];cbn [direction rule];try tauto.
Qed.
