(* A first-order expansion on an integer residue class.
   The same slope works on every chord in the class, modulo its width. *)
From Stdlib Require Import ZArith Lia.
Require Import PolynomialRows PairCut.
Require RowScale OddArithmetic.
Open Scope Z_scope.

Definition slope (a:Z) (f:Z->Z) (b:Z) : Prop :=
  forall p x y, (p|x-a) -> (p|y-a) ->
     exists r, f y-f x=(y-x)*(b+p*r).

Lemma constant a : slope a (fun _=>1) 0.
Proof. intros p x y U V. exists 0; ring. Qed.

Lemma rise a f b : slope a f b -> forall x,exists t,f x=f a+(x-a)*t.
Proof.
  intros H x. destruct (H 1 a x (Z.divide_1_l _) (Z.divide_1_l _)) as [r R].
  exists (b+1*r). lia.
Qed.
Lemma times a f b j : slope a f b ->
    slope a (fun z=>(z-j)*f z) (f a+(a-j)*b).
Proof.
  intros H p x y X Y. destruct (H p x y X Y) as [r R].
  destruct (rise _ _ _ H x) as [v V].
  destruct X as [c C]. destruct Y as [d D].
  exists (c*v+d*b+(y-j)*r).
  replace ((y-j)*f y-(x-j)*f x) with
    ((y-j)*(f y-f x)+(y-x)*f x) by ring.
  rewrite R,V,C. replace (d*b) with (b*d) by ring.
  replace (p*(c*v+b*d+(y-j)*r)) with
    (c*p*v+b*(d*p)+(y-j)*(p*r)) by ring.
  rewrite <-D; ring.
Qed.
Lemma plus a f b g c j : slope a f b -> slope a g c ->
    slope a (fun z=>f z+j*g z) (b+j*c).
Proof.
  intros L R p x y X Y. destruct (L _ _ _ X Y) as [r A].
  destruct (R _ _ _ X Y) as [s B]. exists (r+j*s).
  replace (f y+j*g y-(f x+j*g x)) with ((f y-f x)+j*(g y-g x)) by ring.
  rewrite A,B;ring.
Qed.

Fixpoint du (a:Z) (k:nat) := match k with
| O=>0 | S i=>falling i a+(a-Z.of_nat i)*du a i end.
Fixpoint dp (a:Z) (k:nat) := match k with
| O=>0 | S i=>du a k+Z.of_nat k*dp a i end.
Lemma du_ok a k : slope a (falling k) (du a k).
Proof. induction k;[exact (constant a)|exact (times a _ _ _ IHk)]. Qed.
Lemma dp_ok a k : slope a (poly k) (dp a k).
Proof. induction k;[exact (constant a)|exact (plus a _ _ _ _ _ (du_ok a (S k)) IHk)]. Qed.

Lemma du_pos a k : Z.of_nat k<=a ->
    0<falling k a /\ 0<=du a k /\ ((0<k)%nat -> 0<du a k).
Proof.
  induction k;[cbn;lia|]. intros A. destruct (IHk ltac:(lia)) as [U [V W]].
  cbn [du falling]. assert (0<a-Z.of_nat k) by lia. repeat split;intros;nia.
Qed.
Lemma dp_pos a k : Z.of_nat k<=a -> 0<=dp a k /\ ((0<k)%nat -> 0<dp a k).
Proof.
  induction k;[cbn;lia|]. intros H. destruct (IHk ltac:(lia)) as [U V].
  pose proof (proj2 (proj2 (du_pos a _ H)) ltac:(lia)) as E.
  cbn [dp]. split;intros;nia.
Qed.

Lemma initial_count k : poly k (Z.of_nat k)=fact k*bits k.
Proof.
  rewrite poly_eq,RowScale.all. unfold OddArithmetic.power. rewrite Nat2Z.inj_pow. reflexivity.
Qed.
