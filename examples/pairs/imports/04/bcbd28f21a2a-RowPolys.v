(* A small polynomial evaluator for the four finite tests. Coefficients
   are in increasing degree. All reductions are justified at the row x. *)
From Stdlib Require Import List ZArith Lia.
Require Import PolynomialRows.
Open Scope Z_scope.
Import ListNotations.

Fixpoint val (x:Z) (f:list Z) := match f with
| [] => 0 | a::q => a+x*val x q end.
Fixpoint add (f g:list Z) := match f, g with
| [], _ => g | _, [] => f | a::p,b::q => a+b :: add p q end.
Definition scale (c:Z) := map (Z.mul c).
Fixpoint mul (f g:list Z) := match f with
| [] => [] | a::p => add (scale a g) (0::mul p g) end.

Lemma add_at x f g : val x (add f g) = val x f + val x g.
Proof. revert g. induction f;intros [|b g];cbn; try rewrite IHf;ring. Qed.
Lemma scale_at x c f : val x (scale c f) = c * val x f.
Proof. induction f;cbn [val scale map] in *;try rewrite IHf;ring. Qed.
Lemma mul_at x f g : val x (mul f g) = val x f * val x g.
Proof.
  induction f;cbn [mul val];[ring|].
  rewrite add_at,scale_at. cbn [val]. rewrite IHf;ring.
Qed.
Lemma len_add f g : length (add f g) = Nat.max (length f) (length g).
Proof. revert g;induction f;intros [|b g];cbn;auto. Qed.

Fixpoint fallvec k := match k with O=>[1] | S j=>mul [-Z.of_nat j;1] (fallvec j) end.
Fixpoint rowvec k := match k with O=>[1] | S j=>add (scale (Z.of_nat k) (rowvec j)) (fallvec k) end.
Lemma fall_at x k : val x (fallvec k) = falling k x.
Proof.
  induction k;cbn [fallvec falling val];[ring|].
  rewrite mul_at,IHk;cbn [val];ring.
Qed.
Lemma row_at x k : val x (rowvec k) = poly k x.
Proof.
  induction k;cbn [rowvec poly val];[ring|].
  rewrite add_at,scale_at,fall_at,IHk;ring.
Qed.

Definition drop24 := scale (-1) (firstn 24 (rowvec 24)).
Definition subst24 t := add [t] drop24.
Lemma subst_len t : (length (subst24 t)<=24)%nat.
Proof. reflexivity. Qed.

Lemma drop_at x : val x drop24 = x^Z.of_nat 24 - poly 24 x.
Proof.
  assert (H:add (rowvec 24) drop24 = repeat 0 24 ++ [1]) by (vm_compute;reflexivity).
  apply (f_equal (val x)) in H. rewrite add_at,row_at in H.
  assert (T:forall d,val x (repeat 0 d ++ [1]) = x^Z.of_nat d).
  { induction d;[cbn [repeat app val];rewrite Nat2Z.inj_0,Z.pow_0_r;ring|]. cbn [repeat app val]. rewrite IHd,Nat2Z.inj_succ,Z.pow_succ_r by lia;ring. }
  rewrite T in H;lia.
Qed.

Definition clip (p:Z) (a:list Z) := map (fun z=>z mod p) a.
Lemma clip_at x p a : p<>0 -> (p | val x a-val x (clip p a)).
Proof.
  intro P. induction a as [|z a IH];cbn [clip map val];[apply Z.divide_0_r|].
  fold (clip p a).
  replace (z+x*val x a-(z mod p+x*val x (clip p a))) with
      ((z-z mod p)+x*(val x a-val x (clip p a))) by ring.
  apply Z.divide_add_r;[rewrite Z.mod_eq by exact P; exists (z/p);ring|].
  apply Z.divide_mul_r;assumption.
Qed.
Lemma split_at x n a : (length a <= S n)%nat ->
  val x a = val x (firstn n a)+x^Z.of_nat n*nth n a 0.
Proof.
  revert a. induction n as [|n IH];intros a H.
  - rewrite Nat2Z.inj_0,Z.pow_0_r.
    destruct a as [|z [|y a]];cbn [length] in H;try lia;cbn [firstn nth val];ring.
  - rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia.
    destruct a as [|z a];cbn [firstn nth val];[ring|].
    cbn [length] in H. rewrite (IH a ltac:(lia));ring.
Qed.

(* A root of F_24(X)-t lets us replace the 24th power of X by subst24 t.
   Each pass through the coefficients retains at most 24 slots. *)
Fixpoint fold24 p t f :=
  match f with
  | [] => []
  | c::g =>
    let a:= c :: fold24 p t g in
    clip p (add (firstn 24 a) (scale (nth 24 a 0) (subst24 t)))
  end.
Lemma fold_len p t f : (length (fold24 p t f)<=24)%nat.
Proof.
  destruct f;[simpl;lia|].
  cbn [fold24]. unfold clip at 1; rewrite length_map,len_add.
  apply Nat.max_lub;[apply firstn_le_length|].
  unfold scale at 1;rewrite length_map;apply subst_len.
Qed.
Local Opaque drop24.
Lemma fold_at p t f x : p<>0 -> (p | poly 24 x-t) ->
  (p | val x f-val x (fold24 p t f)).
Proof.
  intros P W. induction f as [|c g I];[apply Z.divide_0_r|].
  cbn [fold24]. set (a:=c::fold24 p t g).
  destruct (clip_at x p (add (firstn 24 a) (scale (nth 24 a 0) (subst24 t))) P) as [k K].
  rewrite add_at,scale_at in K. unfold subst24 at 1 in K. rewrite add_at,drop_at in K.
  assert (F:val x a=val x (firstn 24 a)+x^Z.of_nat 24*nth 24 a 0)
    by (apply split_at;apply le_n_S,fold_len).
  destruct I as [i I]. destruct W as [w W]. exists (k+x*i+nth 24 a 0*w).
  rewrite Z.mul_add_distr_r, Z.mul_add_distr_r, <-K.
  replace (x*i*p) with (x*(i*p)) by ring.
  replace (nth 24 a 0*w*p) with (nth 24 a 0*(w*p)) by ring.
  rewrite <-I,<-W.
  replace (val x (firstn 24 a)) with (val x a-x^Z.of_nat 24*nth 24 a 0) by lia.
  replace (val x (c::g)) with (c+x*val x g) by reflexivity.
  replace (val x a) with (c+x*val x (fold24 p t g)) by reflexivity.
  replace (val x [t]) with t by (cbn [val];ring).
  generalize (val x (clip p (add (firstn 24 a) (scale (nth 24 a 0) (subst24 t))))).
  generalize (nth 24 a 0) (poly 24 x) (x^Z.of_nat 24) (val x (fold24 p t g)) (val x g).
  intros. ring.
Qed.
