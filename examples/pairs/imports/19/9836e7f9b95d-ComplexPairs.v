(* The two coordinates of a complex number. Squared magnitude is enough. *)
From Stdlib Require Import Reals Psatz List Arith ZArith.
Require Import QuadraticFrame.
Import ListNotations.
Open Scope R_scope.

Definition C := (R*R)%type.
Definition real (a:R) : C := (a,0).
Definition add (a b:C) : C := (fst a+fst b,snd a+snd b).
Definition sub (a b:C) : C := (fst a-fst b,snd a-snd b).
Definition mul (a b:C) : C :=
  (fst a*fst b-snd a*snd b,fst a*snd b+snd a*fst b).
Definition size (a:C) := (fst a)^2+(snd a)^2.
Definition star (a:C) : C := (fst a,-snd a).

Lemma prod_size a b : size (mul a b)=size a*size b.
Proof. unfold size,mul;cbn [fst snd];ring. Qed.
Lemma real_size a : size (real a)=a^2.
Proof. unfold size,real;cbn [fst snd];ring. Qed.
Lemma pos_size a : 0<=size a.
Proof. unfold size. nra. Qed.
Lemma proper_size a : a<>real 0 -> 0<size a.
Proof.
  destruct a as [x y]. unfold size,real;cbn [fst snd].
  intros nz. destruct (Req_dec x 0), (Req_dec y 0);try nra. subst;contradiction.
Qed.
Lemma diff_size a b : a<>b -> 0<size (sub a b).
Proof.
  intros lt. apply proper_size. destruct a as [x y],b as [u v].
  unfold sub,real;cbn [fst snd]. intro e. injection e as a b.
  replace x with u in lt by lra. replace y with v in lt by lra. contradiction.
Qed.
Lemma upper a b : size (sub a b)<=2*(size a+size b).
Proof.
  unfold size,sub;cbn [fst snd].
  pose proof (Rle_0_sqr (fst a+fst b)). pose proof (Rle_0_sqr (snd a+snd b)).
  unfold Rsqr in *. nra.
Qed.

Fixpoint eval (l:list C) (z:C) : C :=
  match l with []=>real 0 | a::s=>add a (mul z (eval s z)) end.
Definition ofZ (n:Z) := real (IZR n).
Definition value (f:list Z) := eval (map ofZ f).
Lemma at_nil z : value [] z=real 0.
Proof. reflexivity. Qed.
Lemma at_cons a p z : value (a::p) z=add (ofZ a) (mul z (value p z)).
Proof. reflexivity. Qed.

Lemma reflected f z : value f (star z)=star (value f z).
Proof.
  induction f as [|a p ih].
  - rewrite !at_nil. unfold real,star;cbn [fst snd];f_equal;ring.
  - rewrite !at_cons,ih. unfold add,mul,star,ofZ,real;cbn [fst snd]. f_equal;ring.
Qed.
Lemma size_star f z : size (value f (star z))=size (value f z).
Proof. rewrite reflected. unfold size,star;cbn [fst snd];ring. Qed.

Definition inside (q:quad) := snd q - (fst q/2)^2.
Definition upperRoot (q:quad) : C := (fst q/2,sqrt (inside q)).
Definition expand (qs:list quad) := flat_map (fun q=>[upperRoot q;star (upperRoot q)]) qs.

Lemma height q (disc:fst q^2<4*snd q) : 0<inside q /\ 0<snd (upperRoot q).
Proof.
  assert (a:0<inside q) by (unfold inside;nra).
  split;[exact a|apply sqrt_lt_R0,a].
Qed.
Lemma embed f q (disc:fst q^2<4*snd q) :
  value f (upperRoot q)=
    add (real (fst (reduce2 f q))) (mul (upperRoot q) (real (snd (reduce2 f q)))).
Proof.
  pose proof (proj1 (height q disc)).
  pose proof (sqrt_sqrt (inside q) ltac:(lra)) as sq.
  induction f as [|b f ih].
  - rewrite at_nil. change (reduce2 [] q) with (0,0).
    unfold add,mul,real;cbn [fst snd];f_equal;ring.
  - rewrite at_cons,ih.
    change (reduce2 (b::f) q) with
      (IZR b-snd q*snd (reduce2 f q),fst (reduce2 f q)+fst q*snd (reduce2 f q)).
    destruct (reduce2 f q) as [x y].
    unfold add,mul,upperRoot,ofZ,real;cbn [fst snd]. f_equal.
    + pose proof (f_equal (fun a=>a*y) sq) as e. cbv beta in e.
      unfold inside in *. nra.
    + field.
Qed.
Lemma roots f qs (ok:Forall (genuine f) qs) z (m:In z (expand qs)) :
    value f z=real 0.
Proof.
  apply in_flat_map in m. destruct m as [q [p i]].
  rewrite Forall_forall in ok. destruct (ok q p) as [d t].
  pose proof (embed f q d) as e. rewrite t in e.
  assert (zero:value f (upperRoot q)=real 0).
  { rewrite e. unfold add,mul,real;cbn [fst snd];f_equal;ring. }
  destruct i as [<-|[<-|[]]];[exact zero|].
  rewrite reflected,zero. unfold star,real;cbn [fst snd];f_equal;ring.
Qed.
Lemma number qs : length (expand qs)=(2*length qs)%nat.
Proof.
  induction qs;[reflexivity|].
  change (S (S (length (expand qs)))=2*S (length qs))%nat. lia.
Qed.

Lemma distinct f qs (ok:Forall (genuine f) qs) (e:NoDup (map fst qs)) :
    NoDup (expand qs).
Proof.
  induction qs as [|q qs ih];[constructor|].
  inversion ok as [|u l a rest];subst. inversion e as [|u l absent nd];subst.
  assert (diff:forall z,In z (expand qs)->fst z<>fst q/2).
  { intros z m eq. apply in_flat_map in m. destruct m as [r [h cases]].
    apply absent. apply in_map_iff. exists r. split;[|exact h].
    destruct cases as [<-|[<-|[]]];change (fst r/2=fst q/2) in eq;lra. }
  change (NoDup (upperRoot q::star (upperRoot q)::expand qs)).
  constructor.
  - intros [same|m].
    + pose proof (proj2 (height q (proj1 a))).
      apply (f_equal snd) in same. change (-snd (upperRoot q)=snd (upperRoot q)) in same. lra.
    + exact (diff _ m eq_refl).
  - constructor;[intro m;exact (diff _ m eq_refl)|now apply ih].
Qed.
