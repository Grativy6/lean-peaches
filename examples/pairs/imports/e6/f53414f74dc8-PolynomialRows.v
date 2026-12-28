(* Integer divided differences. Keep only the top three coefficients.
   At degrees 0 and 1 unused coefficients impose no side condition. *)
From Stdlib Require Import ZArith Lia List.
Require Import CheckPascal.
Require RowScale ShortPrice OddArithmetic.
Open Scope Z_scope.
Module F := FlatRoster.

Fixpoint grade (d:nat) (a b c:Z) (f:Z->Z) : Prop :=
  match d with
  | O => forall x, f x=a
  | S j =>
     (j=O -> f 0=b) /\ (j=1%nat -> f 0=c) /\
     forall t, exists g:Z->Z, grade j a (b+a*t) (c+(b+a*t)*t) g /\
       forall x, f x-f t=(x-t)*g x
  end.

Lemma pad d a b c f : grade d a b c f -> grade (S d) 0 a b f.
Proof.
  revert a b c f. induction d;intros a b c f G.
  - cbn [grade] in *. repeat split;try discriminate;auto.
    intro t. exists (fun _=>0). split;[easy|]. intro x. rewrite !G. ring.
  - destruct G as [U [V E]]. unfold grade; fold grade.
    split;[discriminate|]. split;[intro;apply U;lia|]. intro t.
    destruct (E t) as [g [D W]]. exists g. split;[|exact W].
    replace (a+0*t) with a by ring. exact (IHd _ _ _ _ D).
Qed.

Lemma plus_scale d a b c f e i j g r :
    grade d a b c f -> grade d e i j g ->
    grade d (a+r*e) (b+r*i) (c+r*j) (fun x=>f x+r*g x).
Proof.
  revert a b c f e i j g. induction d;intros a b c f e i j g H K.
  - intro x. rewrite H,K. reflexivity.
  - destruct H as [B [C D]], K as [I [J L]].
    cbn [grade]. split;[intro T;rewrite (B T),(I T);reflexivity|].
    split;[intro T;rewrite (C T),(J T);reflexivity|].
    intro t. destruct (D t) as [p [P A]], (L t) as [q [Q E]].
    exists (fun x=>p x+r*q x). split.
    + replace (c+r*j+(b+r*i+(a+r*e)*t)*t) with (c+(b+a*t)*t+r*(j+(i+e*t)*t)) by ring.
      replace (b+r*i+(a+r*e)*t) with (b+a*t+r*(i+e*t)) by ring. now apply IHd.
    + intro x. specialize (A x);specialize (E x). replace (f x+r*g x-(f t+r*g t)) with ((f x-f t)+r*(g x-g t)) by ring. rewrite A,E. ring.
Qed.

Lemma grow d a b c f s :
    grade d a b c f -> (d=O -> b=0) -> (d=1%nat -> c=0) ->
    grade (S d) a (b-a*s) (c-b*s) (fun x=>(x-s)*f x).
Proof.
  intros G U V. cbn [grade]. split.
  - intros E. subst d. rewrite U,G by reflexivity. ring.
  - split.
    + intros E. subst d. rewrite V,(proj1 G) by reflexivity. ring.
    + intro t. destruct d.
      * exists (fun _=>a). split;[easy|]. intro x. rewrite !G. ring.
      * destruct (proj2 (proj2 G) t) as [g [H Y]].
        exists (fun x=>f x+(t-s)*g x). split.
        -- replace (c-b*s+(b-a*s+a*t)*t) with (c+(t-s)*(b+a*t)) by ring.
           replace (b-a*s+a*t) with (b+(t-s)*a) by ring.
           replace a with (a+(t-s)*0) at 1 by ring.
           exact (plus_scale _ _ _ _ _ _ _ _ _ _ G (pad _ _ _ _ _ H)).
        -- intro x. replace ((x-s)*f x-(t-s)*f t)
              with ((x-t)*f x+(t-s)*(f x-f t)) by ring.
           rewrite Y. ring.
Qed.

Fixpoint falling (k:nat) (x:Z) : Z :=
  match k with O=>1 | S i=>(x-Z.of_nat i)*falling i x end.
Fixpoint poly (k:nat) (x:Z) : Z :=
  match k with O=>1 | S i=>falling (S i) x+Z.of_nat (S i)*poly i x end.
Fixpoint u (k:nat) := match k with O=>0 | S i=>u i-Z.of_nat i end.
Fixpoint v (k:nat) := match k with O=>0 | S i=>v i-u i*Z.of_nat i end.
Definition leading (k:nat) := u k+Z.of_nat k.
Definition second (k:nat) := match k with O=>0 | S i=>v k+Z.of_nat k*leading i end.
Lemma grade_fall k : grade k 1 (u k) (v k) (falling k).
Proof.
  induction k;[easy|]. cbn [u v].
  replace (u k-Z.of_nat k) with (u k-1*Z.of_nat k) by ring.
  apply (grow k 1 (u k) (v k) (falling k));[exact IHk|intro;subst;easy|intro;subst;easy].
Qed.
Lemma monic k : grade k 1 (leading k) (second k) (poly k).
Proof.
  induction k;[easy|].
  pose proof (plus_scale _ _ _ _ _ _ _ _ _ (Z.of_nat (S k))
    (grade_fall (S k)) (pad _ _ _ _ _ IHk)) as T.
  rewrite Z.mul_0_r,Z.add_0_r,Z.mul_1_r in T. exact T.
Qed.

Lemma quadratic a b c f : grade 2 a b c f ->
  forall x, f x=c+(b+a*x)*x.
Proof.
  intros [_ [C H]] x. destruct (H x) as [g [[D _] E]].
  specialize (E 0). rewrite (C eq_refl), (D eq_refl) in E. nia.
Qed.

Fixpoint fact (k:nat) : Z := match k with O=>1 | S i=>Z.of_nat (S i)*fact i end.
Lemma fall_eq n k : falling k (Z.of_nat n)=fact k * Z.of_nat (F.bin n k).
Proof.
  induction k;[rewrite F.left;reflexivity|].
  pose proof (F.count n k) as C. rewrite F.next in C.
  apply (f_equal Z.of_nat) in C. rewrite !Nat2Z.inj_mul,Nat2Z.inj_add,!Nat2Z.inj_succ in C.
  cbn [falling fact]. rewrite IHk,Nat2Z.inj_succ.
  replace ((Z.of_nat n-Z.of_nat k)*(fact k*Z.of_nat (F.bin n k))) with
      (fact k*((Z.of_nat n-Z.of_nat k)*Z.of_nat (F.bin n k))) by ring.
  replace ((Z.of_nat n-Z.of_nat k)*Z.of_nat (F.bin n k))
      with (Z.succ (Z.of_nat k)*Z.of_nat (F.bin n (S k))) by nia.
  ring.
Qed.
Lemma poly_eq n k : poly k (Z.of_nat n)=fact k * Z.of_nat (RowScale.ways n k).
Proof.
  induction k;[reflexivity|]. cbn [poly fact RowScale.ways].
  rewrite IHk,fall_eq,Nat2Z.inj_add. cbn [fact]. ring.
Qed.

Definition bits (d:nat) := 2^Z.of_nat d.
Lemma positive d : 0<bits d.
Proof. apply Z.pow_pos_nonneg;lia. Qed.
Lemma nonzero d : bits d<>0.
Proof. pose proof (positive d);lia. Qed.
Lemma concat u v : bits (u+v)=bits u*bits v.
Proof. unfold bits. rewrite Nat2Z.inj_add,Z.pow_add_r by lia;reflexivity. Qed.
Lemma erase d x : (bits d | x - Z.land x (Z.ones (Z.of_nat d))).
Proof.
  rewrite Z.land_ones by lia. change (bits d | x-x mod bits d).
  rewrite Z.mod_eq by apply nonzero. exists (x/bits d). ring.
Qed.

Lemma sweep_ok d x k :
  let r := sweep (Z.ones (Z.of_nat d)) x k in
  (bits d | falling k x-fst r) /\ (bits d | poly k x-snd r).
Proof.
  induction k.
  - cbn. split;apply Z.divide_0_r.
  - cbn [sweep]. destruct (sweep (Z.ones (Z.of_nat d)) x k) as [a b].
    cbn [fst snd] in *. destruct IHk as [[s S0] [t T0]].
    remember (Z.land (a*(x-Z.of_nat k)) (Z.ones (Z.of_nat d))) as y.
    assert (Y : (bits d | falling (S k) x-y)).
    { subst y. destruct (erase d (a*(x-Z.of_nat k))) as [m M].
      exists (s*(x-Z.of_nat k)+m). cbn [falling].
      rewrite Z.mul_add_distr_r,<-M. replace (s*(x-Z.of_nat k)*bits d)
        with ((x-Z.of_nat k)*(s*bits d)) by ring. rewrite <-S0. ring. }
    split;[exact Y|]. cbn [poly]. destruct Y as [m M].
    destruct (erase d (b*Z.of_nat (S k)+y)) as [j J].
    exists (m+Z.of_nat (S k)*t+j).
    rewrite !Z.mul_add_distr_r,<-M,<-Z.mul_assoc,<-T0,<-J. ring.
Qed.

Lemma test_ok k w xs : test k w xs=true ->
    forall x, In x xs -> (bits (2*k+w) | poly k x).
Proof.
  unfold test. rewrite forallb_forall. intros T x X.
  specialize (T x X). apply Z.eqb_eq in T.
  pose proof (proj2 (sweep_ok (2*k+w) x k)) as D. now rewrite T,Z.sub_0_r in D.
Qed.
Lemma cast_div a b : Nat.divide a b -> (Z.of_nat a|Z.of_nat b).
Proof. intros [x ->]. rewrite Nat2Z.inj_mul. exists (Z.of_nat x). reflexivity. Qed.
Lemma hit_deep n k w : RowScale.hit n k -> (bits w | fact k) ->
    (bits (2*k+w) | poly k (Z.of_nat n)).
Proof.
  intros H [u U]. rewrite poly_eq,concat.
  pose proof (cast_div _ _ (proj2 (ShortPrice.half_count n k H))) as T.
  unfold OddArithmetic.power in T. rewrite Nat2Z.inj_pow in T.
  change (bits (2*k) | Z.of_nat (RowScale.ways n k)) in T.
  destruct T as [v V]. exists (u*v). rewrite U,V. ring.
Qed.
