From Stdlib Require Import Arith ZArith PeanoNat Lia List Bool.
Require Import ResidueRow AllExponents LabelProgram GateList FourRecords SightLine FarRow.
Require ClaimOnce CountGate BothCaps PrimeLabel.
Import ListNotations.

Local Open Scope nat_scope.
Definition primary n := 16<n /\ exists p, D.prime p /\ R.ways n 16=2^p.
Definition pure n := 16<n /\ exists p e, D.prime p /\ 0<e /\ R.ways n 16=2^(p^e).
Definition tracks n a := 16<n /\ exists p e, D.prime p /\ 0<e /\ R.ways n 16=2^(a*p^e).
Definition mixed n := n<>33 /\ exists a,1<=a<=3 /\ tracks n a.
Definition last n := n<>33 /\ 16<n /\ exists p e,D.prime p /\ 0<e /\ far p /\ R.ways n 16=2^(32*p^e).
Definition candidate n := mixed n \/ last n.
Definition input := BothCaps.local16.
Local Opaque R.ways.

Theorem same x y (h:input) (px:R.hit x 16) (py:R.hit y 16)
    (ox:x<>33) (oy:y<>33) (read:low x=low y) : x=y.
Proof.
  destruct h as [cal box]. apply (ClaimOnce.unique16 cal box).
  - exact (CountGate.strong_paid _ (CountGate.additional x cal px ox)).
  - exact (CountGate.strong_paid _ (CountGate.additional y cal py oy)).
  - apply Nat2Z.inj;rewrite !Nat2Z.inj_mod;exact read.
Qed.

Theorem start : pure 33.
Proof.
  split;[lia|]. exists 2,5;split;[exact D.prime2|split;[lia|exact (half 16)]].
Qed.
Lemma simple n (x:primary n) : pure n /\ n<>33.
Proof.
  destruct x as [lo [p [pr eq]]]. split.
  - split;[exact lo|]. exists p,1;split;[exact pr|split;[lia|now rewrite Nat.pow_1_r]].
  - intro e;subst n. pose proof (half 16) as h. change (R.ways 33 16=2^32) in h.
    rewrite eq in h. apply Nat.pow_inj_r in h;[|lia]. subst p.
    destruct (proj2 pr 2 ltac:(exists 16;reflexivity));lia.
Qed.
Lemma first n (x:pure n) (off:n<>33) : low n=1%Z /\ rem n=1%Z.
Proof.
  destruct x as [lo [p [e [pr [pos eq]]]]].
  pose proof (after n _ lo off eq).
  replace (p^e) with (1*p^e) in eq by lia.
  pose proof (narrow n 1 p e ltac:(lia) pr pos H eq) as a.
  change (((low n =? 1) && (rem n =? 1))%Z=true) in a.
  rewrite Bool.andb_true_iff,!Z.eqb_eq in a. exact a.
Qed.
Lemma paid n (x:pure n) : R.hit n 16.
Proof. destruct x as [a [p [e [_ [_ h]]]]];split;[exact a|now exists (p^e)]. Qed.
Theorem no_second (h:input) x y (a:pure x) (b:x<>33) (c:pure y) (d:y<>33) : x=y.
Proof.
  apply (same _ _ h (paid _ a) (paid _ c) b d). rewrite (proj1 (first _ a b)),(proj1 (first _ c d));reflexivity.
Qed.
Theorem at_most_one (h:input) x y (a:primary x) (b:primary y) : x=y.
Proof.
  destruct (simple _ a) as [i j],(simple _ b) as [k l]. exact (no_second h x y i j k l).
Qed.
Theorem one_bit n (x:pure n) : n mod 3=0 <-> n=33.
Proof.
  split;[|intros ->;reflexivity].
  intro h;destruct (Nat.eq_dec n 33);[assumption|].
  pose proof (proj2 (first _ x n0)) as r;unfold rem in r.
  pose proof (Z.div_mod (Z.of_nat n) 6435 ltac:(lia)).
  pose proof (Nat.div_mod n 3 ltac:(lia));lia.
Qed.

Local Open Scope Z_scope.
Definition endings := [1;2;3;10].
Lemma outcome n (w:candidate n) : R.hit n 16 /\ n<>33%nat /\ In (low n) endings.
Proof.
  destruct w as [[off [a [sz [pos [p [e [pr [hi eq]]]]]]]]|[off [pos [p [e [pr [hi [f eq]]]]]]]].
  - pose proof (after _ _ pos off eq).
    pose proof (narrow n a p e sz pr hi H eq) as result.
    split;[split;[exact pos|now exists (a*p^e)%nat]|split;[exact off|]].
    assert ((a=1 \/ a=2 \/ a=3)%nat) as [-> | [-> | ->]] by lia;
      cbn [goal] in result;rewrite Bool.andb_true_iff in result;
      try rewrite Bool.orb_true_iff in result;rewrite !Z.eqb_eq in result;
      cbn [endings In];intuition congruence.
  - pose proof (after _ _ pos off eq).
    split;[split;[exact pos|now exists (32*p^e)%nat]|split;[exact off|]].
    left;symmetry;exact (proj1 (far_record _ _ _ pr f H eq)).
Qed.
Theorem distinct (h:input) x y (a:candidate x) (b:candidate y) (u:low x=low y) : x=y.
Proof.
  destruct (outcome _ a) as [px [ox _]],(outcome _ b) as [py [oy _]]. exact (same x y h px py ox oy u).
Qed.
Theorem four (h:input) xs (nd:NoDup xs) (in_scope:forall n,In n xs -> candidate n) :
    (length xs<=4)%nat.
Proof.
  assert (inj:forall a b,In a xs -> In b xs -> low a=low b -> a=b).
  { intros a b x y. exact (distinct h a b (in_scope _ x) (in_scope _ y)). }
  assert (d:NoDup (map low xs)).
  { clear in_scope. induction nd as [|x xs fresh nd ih];[constructor|].
    cbn [map];constructor.
    - intro e;apply in_map_iff in e;destruct e as [y [s t]].
      apply fresh;replace x with y;[exact t|apply inj;simpl;auto].
    - apply ih;intros;apply inj;simpl;auto. }
  rewrite <- (length_map low xs).
  change (length (map low xs)<=length endings)%nat.
  apply NoDup_incl_length;[exact d|].
  intros t z;apply in_map_iff in z;destruct z as [n [<- i]].
  exact (proj2 (proj2 (outcome _ (in_scope _ i)))).
Qed.

Definition digit z i := (z/2^Z.of_nat i) mod 2.
Definition rigid z i j := (digit z i,digit z j).
Definition adaptive z := rigid z 0 (if digit z 0 =? 1 then 1%nat else 3%nat).
Definition works i j := forall s r, In s endings -> In r endings ->
   rigid (seed s) i j=rigid (seed r) i j -> s=r.

Lemma copy_digit z n i (lo:(i<37)%nat) (same:(2^37|n-z)) :
   digit n i=digit z i.
Proof.
  assert (dv:(2*2^Z.of_nat i|n-z)).
  { eapply Z.divide_trans;[|exact same].
    exists (2^(36-Z.of_nat i)).
    change (2^37=2^(36-Z.of_nat i)*(2^1*2^Z.of_nat i)).
    rewrite <-!Z.pow_add_r by lia. f_equal;lia. }
  destruct dv as [k e].
  replace n with (z+(k*2)*2^Z.of_nat i) by nia.
  unfold digit;rewrite Z.div_add by (apply Z.pow_nonzero;lia).
  apply Z_mod_plus_full.
Qed.
Lemma projection n (x:candidate n) : (2^37|Z.of_nat n-seed (low n)).
Proof.
  destruct (outcome n x) as [[lo [b eq]] [off _]].
  exact (locate n b (after n b lo off eq) eq).
Qed.

Definition pairEq (v w:Z*Z) := (fst v =? fst w) && (snd v =? snd w).
Lemma pair_ok v w : pairEq v w=true <-> v=w.
Proof. destruct v,w;unfold pairEq;cbn;rewrite Bool.andb_true_iff,!Z.eqb_eq;intuition congruence. Qed.
Definition distinctB (measure:Z->Z*Z) :=
  forallb (fun s=>forallb (fun r=>implb (pairEq (measure (seed s)) (measure (seed r)))
      (s=?r)) endings) endings.
Lemma sound (f:Z->Z*Z) :
   distinctB f=true <-> forall s r, In s endings -> In r endings -> f (seed s)=f (seed r) -> s=r.
Proof.
  unfold distinctB;rewrite forallb_forall. split.
  - intros h s r a b e. specialize (h s a). rewrite forallb_forall in h;specialize (h r b).
    rewrite (proj2 (pair_ok _ _) e) in h;apply Z.eqb_eq;exact h.
  - intros h s a. rewrite forallb_forall. intros r b.
    destruct (pairEq (f (seed s)) (f (seed r))) eqn:e;[|reflexivity].
    apply pair_ok in e;cbn [implb];apply Z.eqb_eq;auto.
Qed.

Theorem no_early i j (up:(i<=j)%nat) (hi:(j<11)%nat) :
    works i j <-> i=0%nat /\ j=10%nat.
Proof.
  assert (tab:forallb (fun a=>forallb (fun b=>
    implb (Nat.leb a b) (Bool.eqb (distinctB (fun z=>rigid z a b))
      (Nat.eqb a 0 && Nat.eqb b 10))) (seq 0 11)) (seq 0 11)=true) by (vm_compute;reflexivity).
  rewrite forallb_forall in tab;specialize (tab i ltac:(apply in_seq;lia)).
  rewrite forallb_forall in tab;specialize (tab j ltac:(apply in_seq;lia)).
  rewrite (proj2 (Nat.leb_le _ _) up) in tab;cbn [implb] in tab.
  rewrite Bool.eqb_true_iff in tab.
  unfold works.
  rewrite <- (sound (fun z=>rigid z i j)),tab,Bool.andb_true_iff,!Nat.eqb_eq;tauto.
Qed.
Theorem two_steps : forall s r, In s endings -> In r endings ->
   adaptive (seed s)=adaptive (seed r) -> s=r.
Proof. apply (proj1 (sound adaptive));vm_compute;reflexivity. Qed.
Theorem earliest (h:input) x y (a:candidate x) (b:candidate y) :
   rigid (Z.of_nat x) 0 10=rigid (Z.of_nat y) 0 10 <-> x=y.
Proof.
  split;[|intros ->;reflexivity].
  unfold rigid. rewrite (copy_digit _ _ 0 ltac:(lia) (projection x a)),
    (copy_digit _ _ 10 ltac:(lia) (projection x a)),
    (copy_digit _ _ 0 ltac:(lia) (projection y b)),(copy_digit _ _ 10 ltac:(lia) (projection y b)).
  intro e;apply (distinct h x y a b).
  exact ((proj2 (no_early 0 10 ltac:(lia) ltac:(lia)) (conj eq_refl eq_refl))
    _ _ (proj2 (proj2 (outcome x a))) (proj2 (proj2 (outcome y b))) e).
Qed.
Lemma read_steps n (x:candidate n) : adaptive (Z.of_nat n)=adaptive (seed (low n)).
Proof.
  unfold adaptive,rigid. rewrite (copy_digit _ _ 0 ltac:(lia) (projection n x)).
  destruct (digit (seed (low n)) 0 =? 1);f_equal;apply copy_digit;try lia;exact (projection n x).
Qed.
Theorem changing (h:input) x y (a:candidate x) (b:candidate y) :
    adaptive (Z.of_nat x)=adaptive (Z.of_nat y) <-> x=y.
Proof.
  split;[|intros ->;reflexivity].
  rewrite (read_steps x a),(read_steps y b). intro e;apply (distinct h x y a b).
  exact (two_steps _ _ (proj2 (proj2 (outcome x a))) (proj2 (proj2 (outcome y b))) e).
Qed.
