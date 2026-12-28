(* Uniform coefficient bounds from values at distinct fixed points.
   Take a divided difference to remove a point and one degree. *)
From Stdlib Require Import Reals Psatz List Arith ZArith.
Require Import ComplexPairs.
Import ListNotations.
Open Scope R_scope.

Fixpoint fall (p:list C) z : list C :=
  match p with
  | []=>[]
  | _::q=>match q with []=>[] | _::_=>eval q z::fall q z end
  end.

Lemma len p z : length (fall p z)=Nat.pred (length p).
Proof.
  induction p as [|a s ih];[reflexivity|].
  destruct s as [|b s];[reflexivity|].
  change (S (length (fall (b::s) z))=S (length s)). now rewrite ih.
Qed.

Lemma relation a f g z y t (h:sub f g=mul (sub z y) t) :
  sub (add a (mul z f)) (add a (mul y g))=mul (sub z y) (add f (mul y t)).
Proof.
  destruct a,f,g,z,y,t. unfold sub,mul,add in *. cbn [fst snd] in *.
  injection h as x b. f_equal.
  - nra.
  - nra.
Qed.

Theorem difference p z y :
    sub (eval p z) (eval p y)=mul (sub z y) (eval (fall p z) y).
Proof.
  induction p as [|a s ih].
  - cbn [eval fall]. unfold sub,mul,real;cbn [fst snd];f_equal;ring.
  - destruct s as [|b s].
    + cbn [eval fall]. unfold sub,mul,real,add;cbn [fst snd];f_equal;ring.
    + change (sub (add a (mul z (eval (b::s) z))) (add a (mul y (eval (b::s) y)))=
        mul (sub z y) (add (eval (b::s) z) (mul y (eval (fall (b::s) z) y)))).
      exact (relation _ _ _ _ _ _ ih).
Qed.

Lemma away z qs (absent:~In z qs) :
    exists D:R,0<=D /\ forall y,In y qs -> 4<=size (sub z y)*D.
Proof.
  induction qs as [|y qs ih];[exists 0;split;[lra|intros _ []]|].
  assert (nz:0<size (sub z y)) by (apply diff_size;intro;apply absent;now left).
  destruct (ih ltac:(intro h;apply absent;now right)) as [d [pd dist]].
  assert (pos:0< /size (sub z y)) by (apply Rinv_0_lt_compat;assumption).
  exists (d+4*/size (sub z y));split;[lra|].
  intros t [<-|h].
  - pose proof (Rinv_r _ (Rgt_not_eq _ _ nz)). nra.
  - specialize (dist _ h). pose proof (pos_size (sub z t));nra.
Qed.

Lemma remove p z c : eval (c::p) z=add c (mul z (eval p z)).
Proof. reflexivity. Qed.
Lemma single p z c : c=sub (eval (c::p) z) (mul z (eval p z)).
Proof. rewrite remove. destruct c. unfold sub,add;cbn [fst snd];f_equal;ring. Qed.

Lemma recover p z L (nz:0<=L) (here:size (eval p z)<=L)
    (rest:forall x,In x (fall p z) -> size x<=L) :
    forall a,In a p -> size a <= 2*(L+size z*L).
Proof.
  induction p as [|c p ih];[intros a []|].
  assert (tail:size (eval p z)<=L).
  { destruct p as [|b p].
    - change (size (real 0)<=L);rewrite real_size;nra.
    - apply rest;now left. }
  intros a [<-|mem].
  - rewrite (single p z c) at 1. eapply Rle_trans;[apply upper|]. rewrite prod_size.
    pose proof (pos_size z);nra.
  - apply ih;[exact tail| |assumption].
    intros x h. apply rest. destruct p;[contradiction|now right].
Qed.

Theorem interpolate qs (nd:NoDup qs) :
    exists K:R,0<=K /\ forall p B, length p=length qs -> 0<=B ->
       (forall z,In z qs -> size (eval p z)<=B) ->
       forall a,In a p->size a<=K*B.
Proof.
  induction nd as [|z qs fresh _ ih].
  - exists 0;split;[lra|]. intros p B l _ _ a m. destruct p;[contradiction|discriminate].
  - destruct ih as [k [pk bound]]. destruct (away _ _ fresh) as [d [pd far]].
    set (u:=1+k*d). pose proof (pos_size z).
    assert (big:1<=u) by (unfold u;nra).
    exists (2*(u+size z*u)). split;[nra|].
    intros p B l pos all a m.
    assert (one:size (eval p z)<=B) by (apply all;now left).
    assert (small:forall y, In y qs -> size (eval (fall p z) y) <= d*B).
    { intros y hy. pose proof (all y (in_cons _ _ _ hy)) as two.
      pose proof (upper (eval p z) (eval p y)) as cost.
      rewrite difference,prod_size in cost.
      specialize (far _ hy).
      assert (dist:0<size (sub z y)) by (pose proof (pos_size (sub z y));nra).
      apply (Rmult_le_reg_l (size (sub z y)));[assumption|].
      rewrite <-Rmult_assoc. nra. }
    replace (2*(u+size z*u)*B) with (2*(u*B+size z*(u*B))) by ring.
    apply (recover p z);[nra|nra| |assumption].
    intros x mem. assert (l0:length (fall p z)=length qs) by (now rewrite len,l).
    pose proof (bound _ (d*B) l0 ltac:(nra) small x mem).
    unfold u;nra.
Qed.
