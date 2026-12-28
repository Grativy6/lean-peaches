(* Formal coefficient sequences in ascending order of the reversed
   polynomial. Only finite prefixes are ever compared. *)
From Stdlib Require Import ZArith Arith Lia.
Open Scope Z_scope.

Definition seq := nat -> Z.
Definition hd (x:seq) := x O.
Definition tl (x:seq) (i:nat) := x (S i).
Definition one (n:nat) := match n with O=>1 | _=>0 end.
Definition plus (f g:seq) (n:nat) := f n+g n.
Definition scale (a:Z) (f:seq) (n:nat) := a*f n.
Fixpoint mul (f g:seq) (n:nat) : Z :=
  match n with
  | O=>f O*g O
  | S k=>f O*g (S k)+mul (tl f) g k
  end.
Lemma zero f g : mul f g O=f O*g O.
Proof. easy. Qed.
Lemma succ f g n : mul f g (S n)=f O*g (S n)+mul (tl f) g n.
Proof. easy. Qed.
Lemma head_eq f h g u n :
   (forall i,(i<=n)%nat -> f i=h i) -> (forall i,(i<=n)%nat -> g i=u i) ->
   mul f g n=mul h u n.
Proof.
  revert f h. induction n;intros f h A B.
  - rewrite !zero,A,B by lia;easy.
  - rewrite !succ,A,B by lia. f_equal. apply IHn.
    + intros i H. apply A;lia.
    + intros i H. apply B;lia.
Qed.

Lemma end_eq n f g h :
  (forall i,(i<n)%nat -> f i=g i) ->
  mul f h n - mul g h n=(f n-g n)*h O.
Proof.
  revert f g. induction n;intros f g H.
  - rewrite !zero. ring.
  - rewrite !succ,(H O ltac:(lia)). pose proof (IHn (tl f) (tl g) ltac:(intros;apply H;lia)) as T.
    unfold tl in *. nia.
Qed.

Lemma right_split f g n : mul f g (S n)=mul f (tl g) n+f (S n)*g O.
Proof.
  revert f. induction n;intro f.
  - rewrite succ,!zero. easy.
  - rewrite succ,(IHn (tl f)),(succ f (tl g)).
    unfold tl at 1. rewrite Z.add_assoc. reflexivity.
Qed.
Lemma comm f g n : mul f g n=mul g f n.
Proof.
  revert f g. induction n;intros f g.
  - rewrite !zero;ring.
  - rewrite succ,right_split,(IHn (tl f)). ring.
Qed.
Lemma additive f g h n : mul (plus f g) h n=mul f h n+mul g h n.
Proof.
  revert f g. induction n;intros f g.
  - rewrite !zero;unfold plus;ring.
  - rewrite !succ. change (tl (plus f g)) with (plus (tl f) (tl g)).
    rewrite IHn. unfold plus. ring.
Qed.
Lemma scaled a f g n : mul (scale a f) g n=a*mul f g n.
Proof.
  revert f. induction n;intro f.
  - rewrite !zero;unfold scale;ring.
  - rewrite !succ. change (tl (scale a f)) with (scale a (tl f)).
    rewrite IHn;unfold scale;ring.
Qed.
Lemma id1 f n : mul f one n=f n.
Proof.
  induction n;[rewrite zero;change (f O*1=f O);ring|].
  rewrite right_split. assert (Z:forall p i,mul p (tl one) i=0).
  { intros p i. revert p. induction i;intros;[rewrite zero|rewrite succ,IHi];unfold tl;cbn [one];ring. }
  rewrite Z;unfold one;ring.
Qed.

Lemma assoc f g h n : mul (mul f g) h n = mul f (mul g h) n.
Proof.
  revert f. induction n;intro f;[rewrite !zero;ring|].
  rewrite (succ (mul f g)),(succ f),zero,(succ g h).
  change (tl (mul f g)) with (plus (scale (f O) (tl g)) (mul (tl f) g)).
  rewrite additive,scaled,IHn. ring.
Qed.
Lemma left_comm f g h n : mul f (mul g h) n=mul g (mul f h) n.
Proof.
  rewrite <- !assoc. apply head_eq;[intros;apply comm|easy].
Qed.
Lemma bcross f g h n : mul (mul f g) h n=mul (mul f h) g n.
Proof. rewrite (comm (mul f g)),left_comm,assoc;now rewrite comm. Qed.
Lemma square_product f g n :
  mul (mul f g) (mul f g) n=mul (mul f f) (mul g g) n.
Proof.
  rewrite !assoc. apply head_eq;[easy|intros;apply left_comm].
Qed.
Definition prefix (m:nat) (f g:seq) := forall i,(i<=m)%nat->f i=g i.
Lemma cancel f g h m : h O<>0 -> prefix m (mul f h) (mul g h) -> prefix m f g.
Proof.
  intros H E n. induction n using lt_wf_ind. intro L.
  pose proof (end_eq n f g h ltac:(intros;apply H0;lia)) as D.
  rewrite E in D by exact L. apply Z.mul_reg_r with (p:=h O);[exact H|nia].
Qed.
Lemma complete f a m : a O=1 -> exists y:seq, prefix m (mul y a) f.
Proof.
  intro U. induction m.
  - exists f. intros i I. assert (i=O) by lia. subst i. rewrite zero,U. ring.
  - destruct IHm as [g G].
    set (q:=fun i=>if Nat.eq_dec i (S m) then g i+f i-mul g a i else g i).
    assert (B:forall j,(j<S m)%nat -> q j=g j).
    { intros j J;unfold q. destruct (Nat.eq_dec j (S m));[lia|easy]. }
    exists q. intros i I. destruct (Nat.eq_dec i (S m)) as [->|C].
    + pose proof (end_eq (S m) q g a B) as X. rewrite U in X.
      unfold q in *. destruct (Nat.eq_dec (S m) (S m));[lia|easy].
    + rewrite <- G by lia. apply head_eq;[intros;apply B;lia|easy].
Qed.

Definition sq (f:seq) := mul f f.
Definition model (p:seq) (m:nat) (s:Z) (f:seq) :=
  f O=s /\ forall i,(i<=m)%nat -> sq f i=s*s*p i.
Definition accepts (p:seq) m s := exists f,model p m s f.
Definition same4 (p q:seq) := forall i, (4|p i-q i).

Lemma through f g a : same4 f g -> same4 (mul f a) (mul g a).
Proof.
  intro E. intro i. revert f g E. induction i;intros f g E.
  - rewrite !zero,<-(Z.mul_sub_distr_r _ _ _). apply Z.divide_mul_l. apply E.
  - rewrite !succ.
    destruct (IHi (tl f) (tl g) ltac:(intro;apply E)) as [z U].
    destruct (E O) as [y V]. exists (z+y*a (S i)). nia.
Qed.
Lemma square_change f b i :
   sq (plus f (scale 2 b)) i = sq f i+4*(mul f b i+sq b i).
Proof.
  unfold sq. rewrite additive,scaled.
  rewrite (comm f (plus _ _)),(comm b (plus _ _)),!additive,!scaled,(comm b f). ring.
Qed.
Lemma square_step n f g a :
  (forall i,(i<n)%nat -> f i=g i) ->
  mul (sq f) a n-mul (sq g) a n=(f n-g n)*(f O+g O)*a O.
Proof.
  intro P. assert (Q:forall i,(i<n)%nat->sq f i=sq g i).
  { intros i H;unfold sq;apply head_eq;intros;apply P;lia. }
  rewrite (end_eq _ _ _ _ Q). unfold sq.
  pose proof (end_eq n f g f P) as A.
  pose proof (end_eq n f g g P) as B.
  rewrite comm in B. replace (mul f f n-mul g g n) with ((f n-g n)*(f O+g O)) by nia. easy.
Qed.

(* Correct one coefficient at a time, keeping every error divisible by 4. *)
Lemma correct (p a c:seq) m : p O=1 -> a O=1 -> c O=1 ->
  same4 p (mul (sq c) a) ->
  exists v:seq, v O=1 /\ prefix m (mul (sq v) a) p /\ same4 p (mul (sq v) a).
Proof.
  intros P A C E. induction m.
  - exists c. split;[easy|]. split;[|easy].
    intros i I. assert (i=O) by lia. subst. unfold sq. rewrite !zero,P,A,C;ring.
  - destruct IHm as [v [V [H T]]]. destruct (T (S m)) as [z Z].
    set (b:=fun i=>if Nat.eq_dec i (S m) then z else 0).
    set (u:=plus v (scale 2 b)).
    assert (U:forall i,(i<S m)%nat -> u i=v i).
    { intros i I;unfold u,plus,scale,b.
      destruct (Nat.eq_dec i (S m));[lia|ring]. }
    assert (Y:u O=1) by (rewrite U by lia;exact V).
    exists u. split;[exact Y|]. split.
    + intros i I. destruct (Nat.eq_dec i (S m)) as [->|R].
      * pose proof (square_step _ _ _ a U) as F.
        rewrite V,Y,A in F. assert (B:u (S m)=v (S m)+2*z).
        { unfold u,plus,b,scale. destruct (Nat.eq_dec (S m) (S m));easy. }
        lia.
      * rewrite <- H by lia. apply head_eq;[|easy]. intros j J;unfold sq.
        apply head_eq;intros;apply U;lia.
    + assert (D:same4 (sq u) (sq v)).
      { intro i. unfold u. rewrite square_change. exists (mul v b i+sq b i). ring. }
      intro j. destruct (T j) as [l L],(through _ _ a D j) as [q Q].
      exists (l-q). lia.
Qed.

Lemma unit_iff (p a v:seq) m s : v O=1 -> prefix m (mul (sq v) a) p ->
  (accepts p m s <-> accepts a m s).
Proof.
  intros V H.
  assert (K:forall f, prefix m (sq (mul f v)) (scale (s*s) p) <->
                       prefix m (sq f) (scale (s*s) a)).
  { intro f.
    assert (N:sq v O<>0) by (unfold sq;rewrite zero,V;lia).
    assert (T:forall i,(i<=m)%nat ->
      mul (sq f) (sq v) i-mul (scale (s*s) a) (sq v) i =
      sq (mul f v) i-scale (s*s) p i).
    { intros i I. rewrite scaled. unfold scale. rewrite <-H by lia.
      unfold sq. rewrite square_product,(comm a (mul v v)). easy. }
    split.
    - intros F. apply (cancel _ _ (sq v) m N). intros i I. specialize (T i I);rewrite F in T by lia;lia.
    - intros F i I. specialize (T i I).
      rewrite (head_eq (sq f) (scale (s*s) a) _ _ i ltac:(intros;apply F;lia) ltac:(easy)) in T. lia. }
  split.
  - intros [g [G D]]. destruct (complete g v m V) as [f F].
    exists f. split.
    + specialize (F O ltac:(lia));rewrite zero,V,G in F;lia.
    + apply K. intros i I. unfold sq.
      rewrite (head_eq (mul f v) g (mul f v) g i ltac:(intros;apply F;lia) ltac:(intros;apply F;lia)).
      apply D;exact I.
  - intros [f [E D]]. exists (mul f v). split.
    + rewrite zero,E,V;ring.
    + exact (proj2 (K f) D).
Qed.

Theorem lift_iff (p a c:seq) m s : p O=1 -> a O=1 -> c O=1 ->
   same4 p (mul (sq c) a) -> (accepts p m s <-> accepts a m s).
Proof.
  intros P A C E. destruct (correct p a c m P A C E) as [v [V [H _]]].
  exact (unit_iff p a v m s V H).
Qed.

Theorem four_rule (p a:seq) m s : p O=1 -> a O=1 -> same4 p a ->
   (accepts p m s <-> accepts a m s).
Proof.
  intros P A E. apply (lift_iff p a one m s P A eq_refl).
  intro i. rewrite comm.
  assert (T:mul a (sq one) i=a i).
  { rewrite <-(id1 a i). apply head_eq;[easy|].
    intros j J;unfold sq;apply id1. }
  rewrite T;apply E.
Qed.
