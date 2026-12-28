(* Intervals of width 1/16 for the real traces of the desired
   conjugate pairs. All sign checks are on integers. *)
From Stdlib Require Import Reals ZArith List Psatz.
Require Import LocalSamples Denominators IntegerForms Canonical53.
Import ListNotations.
Open Scope R_scope.

Fixpoint read (p:pol) x : R :=
  match p with []=>0 | a::s=>IZR a+x*read s x end.

Lemma plus p q x : read (add p q) x=read p x+read q x.
Proof.
  revert q;induction p as [|a p ih];intros [|b q];cbn [add read];try ring.
  rewrite ih,plus_IZR. ring.
Qed.
Lemma scale a p x : read (times a p) x=IZR a*read p x.
Proof.
  induction p as [|b p ih];[cbn;ring|].
  change (IZR (a*b)+x*read (times a p) x=IZR a*(IZR b+x*read p x)).
  rewrite ih,mult_IZR. ring.
Qed.
Lemma minus_at p q x : read (minus p q) x=read p x-read q x.
Proof. unfold minus. rewrite plus,scale. change (IZR (-1)) with (-1). ring. Qed.
Lemma mul p q x : read (mulp p q) x=read p x*read q x.
Proof.
  induction p as [|a p ih];[cbn;ring|].
  cbn [mulp]. rewrite plus,scale. cbn [read]. rewrite ih;ring.
Qed.
Lemma last p a x : read (p++[a]) x=read p x + x^length p*IZR a.
Proof.
  induction p as [|b p ih];cbn [app length read pow];[ring|].
  rewrite ih;ring.
Qed.
Lemma zeros f x : read (zero f) x=0.
Proof. unfold zero. induction (length f);cbn [repeat read];[reflexivity|rewrite IHn;ring]. Qed.
Lemma reduction f p x (pos:(0<length f)%nat) (r:read (mon f) x=0) :
    read (red f p) x=read p x.
Proof.
  induction p as [|a p ih];[apply zeros|].
  pose proof (f_equal (fun s=>read s x) (flatten f a (red f p) pos (length_red _ _ pos))) as eq.
  cbv beta in eq. rewrite last,plus,scale,r in eq.
  cbn [red read] in *. rewrite ih in eq. lra.
Qed.
Lemma integral p i : read p (IZR i)=IZR (val p i).
Proof.
  induction p;[reflexivity|].
  rewrite ev_cons,plus_IZR,mult_IZR. cbn [read]. now rewrite IHp.
Qed.

Lemma continuous p : continuity (read p).
Proof.
  induction p as [|a p ih].
  - apply continuity_const. intros x y;reflexivity.
  - change (continuity ((fun _=>IZR a)+id*read p)%F).
    apply continuity_plus;[apply continuity_const;intros x y;reflexivity|].
    apply continuity_mult;[apply derivable_continuous,derivable_id|assumption].
Qed.

Definition point i (u:R) := (IZR i+u)/16.
Fixpoint shift (p:pol) (i:Z) : pol :=
  match p with
  | []=>[]
  | a::s=>add [(a*16^Z.of_nat (S (length s)))%Z] (mulp [i;1%Z] (shift s i))
  end.
Lemma power16 n : IZR (16^Z.of_nat n)=16^n.
Proof.
  induction n.
  - reflexivity.
  - rewrite Nat2Z.inj_succ,Z.pow_succ_r,mult_IZR,IHn by lia;reflexivity.
Qed.
Lemma local_value p i u : read (shift p i) u=16^length p*read p (point i u).
Proof.
  induction p as [|a p ih];[cbn;ring|].
  cbn [shift]. rewrite plus,mul,ih. cbn [read length]. rewrite mult_IZR,power16.
  cbn [pow]. unfold point. field.
Qed.

Lemma cap p u (interval:0<=u<=1) : Rabs (read p u)<=IZR (height p).
Proof.
  induction p as [|a p ih].
  - cbn [height read]. rewrite Rabs_R0. lra.
  - cbn [height read]. rewrite plus_IZR,<-Rabs_Zabs.
    eapply Rle_trans;[apply Rabs_triang|].
    rewrite Rabs_mult,(Rabs_pos_eq u) by lra.
    pose proof (Rabs_pos (read p u)). nra.
Qed.

Definition positive p i : bool :=
  match shift p i with
  | []=>false
  | a::s => (height s <? a)%Z
  end.

Lemma sign p i (test:positive p i=true) u (interval:0<=u<=1) :
    0<read p (point i u).
Proof.
  apply (Rmult_lt_reg_l (16^length p));[apply pow_lt;lra|].
  rewrite Rmult_0_r,<-local_value.
  unfold positive in test. destruct (shift p i) as [|a q];[discriminate|].
  apply Z.ltb_lt,IZR_lt in test. cbn [read].
  pose proof (cap q u interval).
  pose proof (Rle_abs (-read q u)) as low. rewrite Rabs_Ropp in low.
  pose proof (IZR_le _ _ (height_nonneg q)). change (0<=IZR (height q)) in H0. nra.
Qed.

Definition cross p i :=
  (val (shift p i) 0 * val (shift p i) 1 <? 0)%Z.

Lemma sign_change (f:R->R) (c:continuity f) (diff:f 0*f 1<0) :
    exists u,0<=u<=1 /\ f u=0.
Proof.
  destruct (Rlt_dec (f 0) 0).
  - destruct (IVT f 0 1 c ltac:(lra) r ltac:(nra)) as [x t]. now exists x.
  - assert (a:0<f 0) by (destruct (Req_dec (f 0) 0) as [e|e];[rewrite e in diff;nra|lra]).
    assert (b:f 1<0) by nra.
    destruct (IVT (fun x=> -f x) 0 1 (continuity_opp _ c) ltac:(lra)
       ltac:(lra) ltac:(lra)) as [x [l e]]. exists x;split;[exact l|lra].
Qed.

Lemma solve p i (t:cross p i=true) :
    exists u,0<=u<=1 /\ read p (point i u)=0.
Proof.
  unfold cross in t. apply Z.ltb_lt,IZR_lt in t.
  rewrite mult_IZR,<-!integral in t.
  destruct (sign_change _ (continuous (shift p i)) t) as [u [l h]].
  rewrite local_value in h. exists u. split;[assumption|].
  pose proof (pow_lt 16 (length p) ltac:(lra));nra.
Qed.
