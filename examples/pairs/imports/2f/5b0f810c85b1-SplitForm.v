(* Work with integer-coefficient expressions on the two-coordinate ring.
   If k-1 distinct endings lift far enough, a monic degree-k polynomial
   agrees with a product of k linear factors at the requested precision. *)
From Stdlib Require Import List Lia Arith ZArith Ring.
Require Import PolynomialRows SplitRows ThreeCorners.
Import ListNotations.
Open Scope Z_scope.

Definition expression := E -> E.
Fixpoint form (d:nat) (a:Z) (f:expression) :=
  match d with
  | O=>forall x,f x=C a
  | S i=>exists c g,form i a g /\ forall x,f x=C c+@x*@g x
  end.
Lemma scalar d a f : form d a f -> forall r,exists z,f (C r)=C z.
Proof.
  revert f. induction d;intros f H r.
  - exists a;apply H.
  - destruct H as [c [g [G J]]]. destruct (IHd g G r) as [z T].
    exists (c+r*z). rewrite J,T,cplus,ctimes. reflexivity.
Qed.
Lemma same d a f g : form d a f -> (forall x,f x=g x) -> form d a g.
Proof.
  intros F G. destruct d.
  - intro x;rewrite <-G;apply F.
  - destruct F as [c [u [U E]]]. exists c,u;split;[assumption|intro;rewrite <-G;auto].
Qed.
Lemma zero_form d : form d 0 (fun _=>C 0).
Proof. induction d;[easy|]. exists 0,(fun _=>C 0). split;[exact IHd|intro;ring]. Qed.
Lemma up d a f : form d a f -> form (S d) 0 f.
Proof.
  revert f. induction d;intros f H.
  - exists a,(fun _=>C 0);split;[easy|]. intro x;rewrite H;ring.
  - destruct H as [c [g [G E]]]. exists c,g;split;auto.
Qed.
Lemma plus_form d a b f g : form d a f -> form d b g ->
   form d (a+b) (fun x=>f x+@g x).
Proof.
  revert f g. induction d;intros f g F G.
  - intro x;rewrite F,G,cplus;reflexivity.
  - destruct F as [c [u [U J]]]. destruct G as [e [v [V K]]].
    exists (c+e),(fun x=>u x+@v x). split;[now apply IHd|].
    intro x. rewrite J,K,cplus;ring.
Qed.
Lemma mul_const d a f c : form d a f -> form d (c*a) (fun x=>C c*@f x).
Proof.
  revert f;induction d;intros f H.
  - intro x;rewrite H,ctimes;reflexivity.
  - destruct H as [b [g [G E]]].
    exists (c*b),(fun x=>C c*@g x). split;[now apply IHd|].
    intro x;rewrite E,ctimes;ring.
Qed.
Lemma mul_factor d a f c : form d a f -> form (S d) a (fun x=>(x-@C c)*@f x).
Proof.
  intro H. assert (T:form (S d) a (fun x=>x*@f x)).
  { exists 0,f;split;[assumption|intro;ring]. }
  pose proof (plus_form _ _ _ _ _ T (up _ _ _ (mul_const _ _ _ (-c) H))) as U.
  rewrite Z.add_0_r in U. eapply same;[exact U|].
  intro x. replace (-c) with (0-c) by ring. rewrite cminus;ring.
Qed.

Lemma lower_form d a f r : form (S d) a f ->
   exists g,form d a g /\ forall x,f x-@f (C r)=(x-@C r)*@g x.
Proof.
  revert f. induction d;intros f [c [g [G H]]].
  - exists g;split;[exact G|]. intro x. rewrite H,H,(G x),(G (C r));ring.
  - destruct (IHd _ G) as [t [T U]].
    destruct (scalar _ _ _ G r) as [b B].
    exists (fun x=>C b+@x*@t x). split;[exists b,t;easy|].
    intro x. rewrite H,H. specialize (U x).
    replace (g x) with (g (C r)+@(x-@C r)*@t x) by (rewrite <-U;ring).
    rewrite B;ring.
Qed.

Lemma determine d a f (xs:list Z) : form d a f -> NoDup xs ->
   length xs=S d -> (forall x, In x xs -> f (C x)=C 0) ->
   forall z, f z=C 0.
Proof.
  revert f xs. induction d;intros f [|r xs] F H L A;try discriminate.
  - intro z. rewrite (F z). rewrite <- (F (C r)). apply A;now left.
  - inversion H;subst. destruct (lower_form d _ _ r F) as [g [G J]].
    pose proof (A r (or_introl eq_refl)) as B.
    assert (Y:forall z,g z=C 0).
    { apply (IHd g xs G);[assumption|cbn [length] in L;lia|].
      intros x X. assert (N:x-r<>0) by (intro ZZ;assert (r=x) by lia;subst r;contradiction).
      apply (cancelE _ _ _ N). rewrite cminus,<-J,B,(A x (or_intror X));ring. }
    intro z. specialize (J z). rewrite B,Y in J.
    replace (f z) with (f z-@C 0) by ring. rewrite J;ring.
Qed.

Lemma same_values d a b f g : form d a f -> form d b g ->
  (forall i,(i<=d)%nat -> f (C (Z.of_nat i))=g (C (Z.of_nat i))) ->
  forall z,f z=g z.
Proof.
  intros F G H. pose proof (plus_form _ _ _ _ _ F (mul_const _ _ _ (-1) G)) as P.
  set (xs:=map Z.of_nat (seq 0 (S d))).
  assert (N:NoDup xs).
  { apply NoDup_map_NoDup_ForallPairs;[intros x y _ _;lia|apply seq_NoDup]. }
  assert (L:length xs=S d) by (unfold xs;rewrite length_map,length_seq;reflexivity).
  assert (Y:forall x, In x xs -> f (C x)+@C (-1)*@g (C x)=C 0).
  { intros x X. apply in_map_iff in X. destruct X as [i [<- I]];apply in_seq in I.
    rewrite (H i ltac:(lia)). change (-1) with (0-1). rewrite cminus;ring. }
  intro z. pose proof (determine _ _ _ _ P N L Y z) as A.
  replace (f z) with (g z+@(f z+@C (-1)*@g z)) by
    (change (-1) with (0-1);rewrite cminus;ring).
  rewrite A;ring.
Qed.

Fixpoint factors (rs:list Z) (z:E) :=
  match rs with []=>C 1 | r::t=>(z-@C r)*@factors t z end.
Definition separate (q:nat) (xs:list Z) := NoDup (map (fun x=>x mod bits q) xs).
Lemma distinct q x y : x mod bits q<>y mod bits q -> ~(bits q|x-y).
Proof.
  intros N [v V]. apply N. replace x with (y+v*bits q) by lia.
  apply Z.mod_add,nonzero.
Qed.
Theorem factor_list xs M q f :
   form (S (length xs)) 1 f -> separate q xs ->
   (forall x,In x xs -> high (M+q*length xs) (f (C x))) ->
   exists rs,length rs=S (length xs) /\ forall z,near M (f z) (factors rs z).
Proof.
  revert f;induction xs as [|r xs I];intros f F S0 H.
  - destruct F as [b [g [G E]]]. exists [-b];split;[reflexivity|]. intro z.
    unfold near. cbn [factors]. rewrite E,(G z).
    replace (-b) with (0-b) by ring;rewrite cminus.
    exists (C 0);ring.
  - destruct (lower_form (S (length xs)) _ _ r F) as [g [G E]].
    unfold separate in S0. cbn [map] in S0. inversion S0 as [|? ? N W];subst.
    pose proof (H r (or_introl eq_refl)) as B.
    assert (T:forall x,In x xs -> high (M+q*length xs) (g (C x))).
    { intros x X. pose proof (high_sub _ _ _ (H x (or_intror X)) B) as R.
      rewrite E,<-cminus in R.
      assert (D:x mod bits q<>r mod bits q).
      { intro Y. apply N. rewrite <-Y. apply in_map_iff;exists x;auto. }
      destruct (far _ _ (distinct _ _ _ D)) as [U V].
      destruct (scalar _ _ _ G x) as [v A]. rewrite A,<-ctimes,high_c in R.
      rewrite A,high_c. eapply strip;[exact U| |exact R]. cbn [length]. nia. }
    destruct (I g G W T) as [rs [L J]]. exists (r::rs).
    split;[cbn [length];lia|]. intro z;unfold near;cbn [factors].
    replace (f z-@(z-@C r)*@factors rs z)
      with (f (C r)+@(z-@C r)*@(g z-@factors rs z)) by
        (replace ((z-@C r)*@(g z-@factors rs z)) with
          ((z-@C r)*@g z-@(z-@C r)*@factors rs z) by ring;rewrite <-E;ring).
    apply high_add;[eapply high_down;[|exact B];lia|apply high_left,J].
Qed.
