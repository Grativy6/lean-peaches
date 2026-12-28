From Stdlib Require Import Arith PeanoNat ZArith List Bool Lia.
Require Import PolynomialRows Pinch.
Import ListNotations.
Open Scope Z_scope.

(* Store the first coefficients modulo 2^m. The tail has no hypothesis. *)
Definition agrees m x a := (bits m | x-a).
Fixpoint tracks m (xs:list Z) (f:Z->Z) :=
  match xs with
  | []=>True
  | a::tail=>exists u g,agrees m u a /\ (forall t,f t=u+t*g t) /\ tracks m tail g
  end.

Lemma refl m x : agrees m x x.
Proof. unfold agrees;rewrite Z.sub_diag;apply Z.divide_0_r. Qed.
Lemma cut m x a : agrees m x a -> agrees m x (low m a).
Proof.
 intros h. unfold agrees in *. replace (x-low m a) with ((x-a)+(a-low m a)) by ring.
 apply Z.divide_add_r;auto using keep.
Qed.
Lemma plus m x a y b : agrees m x a -> agrees m y b -> agrees m (x+y) (a+b).
Proof.
 unfold agrees. intros h k. replace (x+y-(a+b)) with (x-a+(y-b)) by ring.
 exact (Z.divide_add_r _ _ _ h k).
Qed.
Lemma weight m x a z : agrees m x a -> agrees m (z*x) (z*a).
Proof.
 unfold agrees. intro h. rewrite <-Z.mul_sub_distr_l. now apply Z.divide_mul_r.
Qed.
Lemma lower m n x a : (n<=m)%nat -> agrees m x a -> agrees n x a.
Proof. apply drop. Qed.
Lemma starts m n : tracks m (1::repeat 0 n) (fun _=>1).
Proof.
 assert (e:tracks m (repeat 0 n) (fun _=>0)).
 { induction n;[exact I|]. exists 0,(fun _=>0). split; [apply refl|].
   split;[intro;ring|assumption]. }
 exists 1,(fun _=>0). split; [apply refl|]. split;[intro;ring|assumption].
Qed.

(* The carried term at the next place comes from the linear factor. *)
Fixpoint twist m a b c (xs:list Z) :=
  match xs with
  | []=>[]
  | x::tail=>low m (c+a*x)::twist m a b (b*x) tail
  end.
Fixpoint combine m d (xs ys:list Z) :=
  match xs,ys with
  | x::u,y::v=>low m (d*x+y)::combine m d u v
  | _,_=>[]
  end.
Lemma twisted m a b xs : forall f c u,tracks m xs f -> agrees m u c ->
    tracks m (twist m a b c xs) (fun t=>u+(a+b*t)*f t).
Proof.
 induction xs as [|x xs ih];intros f c u h k;[exact I|].
 destruct h as [v [g [eq [e p]]]].
 exists (u+a*v),(fun t=>b*v+(a+b*t)*g t). split.
 - apply cut,plus;[exact k|now apply weight].
 - split;[intro t;rewrite e;ring|]. apply ih;[auto|now apply weight].
Qed.
Lemma combined m d xs : forall ys f g,tracks m xs f -> tracks m ys g ->
   tracks m (combine m d xs ys) (fun t=>d*f t+g t).
Proof.
 induction xs as [|x xs ih];intros [|y ys] f g h k;try exact I.
 destruct h as [u [p [a [e w]]]]. destruct k as [v [q [b [f1 r]]]].
 exists (d*u+v),(fun t=>d*p t+q t). split.
 - apply cut,plus;[now apply weight|assumption].
 - split;[intro t;rewrite e,f1;ring|]. exact (ih ys p q w r).
Qed.

(* Specialization at a multiple of four. Each further term pays two bits. *)
Fixpoint vanish (w:nat) (xs:list Z) : bool :=
  match w,xs with
  | O,_=>true
  | S _,[]=>false
  | S _,x::tail=>(low w x=?0) && vanish (w-2)%nat tail
  end.
Lemma zero_test d x : low d x=0 <-> (bits d|x).
Proof. rewrite lo. apply Z.mod_divide,nonzero. Qed.

Lemma vanishes m xs f : tracks m xs f -> forall w,(w<=m)%nat -> vanish w xs=true ->
    forall t,(bits w|f (4*t)).
Proof.
 revert f. induction xs as [|x xs ih];intros f h [|w] bound ok t;try apply Z.divide_1_l.
 - discriminate.
 - destruct h as [u [g [a [e z]]]]. cbn [vanish] in ok.
   rewrite andb_true_iff,Z.eqb_eq,zero_test in ok. destruct ok as [a0 tail].
   rewrite e. apply Z.divide_add_r.
   + apply (Z.divide_add_cancel_r _ (-x));[apply Z.divide_opp_r;auto|].
     replace (-x+u) with (u-x) by ring. exact (lower m (S w) u x bound a).
   + pose proof (ih g z ((S w)-2)%nat ltac:(lia) tail t) as p.
     apply drop with (2+(S w-2))%nat;[lia|].
     rewrite concat. change (4*bits (S w-2)|4*t*g (4*t)).
     rewrite <-Z.mul_assoc. apply Z.mul_divide_mono_l,Z.divide_mul_r;auto.
Qed.
