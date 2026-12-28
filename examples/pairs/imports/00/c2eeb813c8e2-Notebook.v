From Stdlib Require Import Arith PeanoNat ZArith Bool Lia.
Require Import Tape19 River19.
Require RowScale.
Open Scope nat_scope.

Definition width d := 19^(d+2).
Definition row a d := Z.to_nat (word a d).
Definition west := row 214%Z.
Definition east := row 290%Z.
Definition test d n := agrees (d+2) n.
Definition eqAt d i j := i mod width d=j mod width d.
Definition book (f:nat->nat) :=
  (forall d,f d<width d) /\ (forall d,test d (f d)) /\ (forall d,eqAt d (f (S d)) (f d)).
Definition same (f g:nat->nat) := forall d,f d=g d.
Definition side d i := i mod width d=west d \/ i mod width d=east d.

Lemma top d : 0<width d.
Proof. assert (width d<>0) by (unfold width;apply Nat.pow_nonzero;lia);lia. Qed.
Lemma grow d : width (S d)=19*width d.
Proof. unfold width. rewrite Nat.add_succ_l,Nat.pow_succ_r;lia. Qed.
Lemma bottom d : Nat.divide 361 (width d).
Proof.
  induction d;[exists 1;easy|rewrite grow;apply Nat.divide_mul_r;easy].
Qed.
Lemma power d : Z.of_nat (width d)=size d.
Proof. unfold width,size,unit;rewrite Nat2Z.inj_pow;easy. Qed.
Lemma value a d : base a -> Z.of_nat (row a d)=word a d.
Proof.
  intro B. destruct (ready a d B) as [[L _] _]. unfold row. apply Z2Nat.id;easy.
Qed.
Lemma within a d : base a -> row a d<width d.
Proof.
  intro B. apply Nat2Z.inj_lt. rewrite value,power by easy. apply (ready _ _ B).
Qed.
Lemma row_mod a d x : base a ->
  (size d | Z.of_nat x-word a d)%Z <-> x mod width d=row a d.
Proof.
  intro B. rewrite (congr _ _ _ (pos _)).
  rewrite (Z.mod_small (word a d)) by (apply (ready _ _ B)).
  rewrite <-Nat2Z.inj_iff,Nat2Z.inj_mod,power,value by easy. easy.
Qed.
Theorem next_test d n : test (S d) n <-> side d n.
Proof.
  unfold test,side,west,east. rewrite actual. change (stable d (Z.of_nat n) <-> n mod width d=row 214%Z d \/ n mod width d=row 290%Z d).
  rewrite two,(row_mod _ _ _ (or_introl eq_refl)),(row_mod _ _ _ (or_intror eq_refl));easy.
Qed.
Lemma live a d : base a -> test (S d) (row a d).
Proof.
  intro B. unfold test. rewrite actual, value by easy. exact (proj2 (proj2 (ready _ _ B))).
Qed.
Lemma initial a d : base a -> row a d mod 361=row a 0.
Proof.
  intro B. apply Nat2Z.inj. rewrite Nat2Z.inj_mod,!value by easy.
  destruct (ready a d B) as [_ [I _]]. change (word a d mod 361=a)%Z.
  rewrite (proj1 (congr 361 a (word a d) ltac:(lia)) I),Z.mod_small;unfold base in B;lia.
Qed.
Lemma down a d : base a -> row a (S d) mod width d=row a d.
Proof.
  intro B. apply (row_mod a d _ B). rewrite value by easy. apply projects.
Qed.

Theorem route a : base a -> book (row a).
Proof.
  intro B. split;[intro;apply within;easy|]. split.
  - intro d. unfold test. apply actual. rewrite value by easy.
    exact (lower (d+2) (S d+2) _ ltac:(lia) (proj2 (proj2 (ready a d B)))).
  - intro d. unfold eqAt. rewrite (down _ _ B), Nat.mod_small by (apply within;easy). easy.
Qed.

Lemma lower d e x y : e<=d -> eqAt d x y -> eqAt e x y.
Proof.
  intros L E. unfold eqAt in *. apply Nat2Z.inj. apply (f_equal Z.of_nat) in E.
  rewrite !Nat2Z.inj_mod,!power in E|-*.
  rewrite <-congr by apply pos. rewrite <-congr in E by apply pos.
  apply (Z.divide_trans _ _ _ (Tape19.down 19 (e+2) (d+2) ltac:(lia)) E).
Qed.

Lemma beginning f d : book f -> f d mod 361=f 0.
Proof.
  intros [B [_ E]]. induction d.
  - apply Nat.mod_small,(B 0).
  - exact (eq_trans (lower d 0 _ _ (Nat.le_0_l d) (E d)) IHd).
Qed.
Lemma either f d : book f -> f d=west d \/ f d=east d.
Proof.
  intros [B [A E]]. specialize (A (S d)). apply next_test in A.
  unfold side in A. specialize (E d). unfold eqAt in E.
  rewrite E, Nat.mod_small in A by easy. exact A.
Qed.
Lemma west_low d : west d mod 361=214.
Proof. exact (initial _ d (or_introl eq_refl)). Qed.
Lemma east_low d : east d mod 361=290.
Proof. exact (initial _ d (or_intror eq_refl)). Qed.
Lemma different d : west d<>east d.
Proof.
  intro E. pose proof (west_low d). rewrite E,east_low in H;discriminate.
Qed.
Lemma determined f g : book f -> book g -> f 0=g 0 -> same f g.
Proof.
  intros F G E d. assert (A:f d mod 361=g d mod 361) by (rewrite (beginning _ _ F),(beginning _ _ G);easy).
  destruct (either f d F) as [L|L], (either g d G) as [R|R];rewrite L,R in A|-*;
      try easy;rewrite west_low,east_low in A;discriminate.
Qed.
Lemma inherit f g : same f g -> book g -> book f.
Proof.
  intros E [B [A R]]. split;[intro d;rewrite E;easy|].
  split;intro d;rewrite !E;auto.
Qed.
Theorem exactly_two f : book f <-> same f west \/ same f east.
Proof.
  pose proof (route 214 (or_introl eq_refl)) as W. fold west in W.
  pose proof (route 290 (or_intror eq_refl)) as E. fold east in E.
  split.
  - intro F. destruct (either _ 0 F) as [L|L];[left|right];apply determined;easy.
  - intros [X|X];[exact (inherit _ _ X W)|exact (inherit _ _ X E)].
Qed.
Lemma transfer d n : test d (n mod width d) -> test d n.
Proof.
  unfold test. rewrite !actual. intro E. unfold hits in *. refine (Tape19.same _ _ _ _ E).
  rewrite Nat2Z.inj_mod,power. apply rem,pos.
Qed.
Theorem finite d : exists n, agrees d n.
Proof.
  exists (west d). apply actual.
  apply (Tape19.lower d (S d+2) _ ltac:(lia)). apply actual. apply live;left;easy.
Qed.
