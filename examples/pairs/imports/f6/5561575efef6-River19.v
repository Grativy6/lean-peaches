(* On each of the two classes, every chord gains exactly one place. *)
From Stdlib Require Import Arith Bool ZArith Lia PeanoNat.
Require Import PolynomialRows SlopeAt Tape19.
Open Scope Z_scope.

Definition base a := a=214 \/ a=290.
Definition sign (a:Z) := if a=?214 then 1 else -1.
Lemma sign_sq a : sign a * sign a=1.
Proof. unfold sign. destruct (a=?214);easy. Qed.
Lemma derivative a : base a -> (361|dp a 16-19*sign a).
Proof.
  intros [-> | ->];apply Z.mod_divide;[lia|vm_compute;reflexivity|lia|vm_compute;reflexivity].
Qed.
Lemma chord a x y : base a -> (361|x-a) -> (361|y-a) ->
  exists t,err y-err x=(y-x)*19*(sign a+19*t).
Proof.
  intros B X Y. destruct (local_slope _ _ _ _ X Y) as [u H].
  destruct (derivative _ B) as [v V]. exists (u+v).
  replace (dp a 16) with (19*sign a+v*361) in H by lia. rewrite H;ring.
Qed.
Definition size d := unit 19 (d+2).
Lemma initial : size 0=361.
Proof. easy. Qed.
Lemma next d : size (S d)=19*size d.
Proof. apply succ. Qed.
Lemma pos d : 0<size d.
Proof. apply positive;lia. Qed.
Lemma nested d : (361|size d).
Proof. apply (down 19 2 (d+2));lia. Qed.
Lemma raise x a d r : (361|x-a) -> (361|x+size d*r-a).
Proof.
  intro X. replace (x+size d*r-a) with ((x-a)+size d*r) by ring.
  apply Z.divide_add_r;[easy|apply Z.divide_mul_l,nested].
Qed.

Definition turn a d x := (-sign a * (err x / size (S d))) mod 19.
Definition append a d x := x+size d*turn a d x.
Fixpoint word (a:Z) d :=
  match d with O=>a | S j=>append a j (word a j) end.
Definition stable d x := (size (S d)|err x).
Lemma corrected a r : (19|r+((-sign a*r) mod 19)*sign a).
Proof.
  destruct (rem 19 (-sign a*r) ltac:(lia)) as [w W].
  exists (-w*sign a). replace ((-sign a*r) mod 19) with (-sign a*r-w*19) by lia.
  replace (r+(-sign a*r-w*19)*sign a) with
    (r-r*(sign a*sign a)-w*19*sign a) by ring.
  rewrite sign_sq;ring.
Qed.
Lemma push a d x : base a -> (361|x-a) -> stable d x -> stable (S d) (append a d x).
Proof.
  intros A X H. unfold stable in H|-*. set (r:=err x/size (S d)).
  assert (E : err x=size (S d)*r).
  { unfold r. apply Z.div_exact;[pose proof (pos (S d));lia|].
    apply Z.mod_divide;[pose proof (pos (S d));lia|easy]. }
  destruct (chord _ _ _ A X (raise _ _ d (turn a d x) X)) as [t T].
  fold (append a d x) in T.
  destruct (corrected a r) as [v V].
  change (r+turn a d x*sign a=v*19) in V.
  exists (v+turn a d x*t).
  replace (err (append a d x)) with
     (err x+(append a d x-x)*19*(sign a+19*t)) by lia.
  rewrite E. replace (append a d x-x) with (size d*turn a d x) by (unfold append;ring).
  rewrite !next. replace r with (v*19-turn a d x*sign a) at 1 by lia. ring.
Qed.

Lemma ready a d : base a ->
  0<=word a d<size d /\ (361|word a d-a) /\ stable d (word a d).
Proof.
  intro A. induction d as [|d [W [X H]]].
  - cbn [word]. rewrite initial,Z.sub_diag. split.
    + unfold base in A;lia.
    + split;[apply Z.divide_0_r|].
      change (hits 3 a). apply second. destruct A as [-> | ->];[left|right];easy.
  - cbn [word]. split.
    + rewrite next. pose proof (Z.mod_pos_bound (-sign a * (err (word a d)/size (S d))) 19 ltac:(lia)) as D.
      fold (turn a d (word a d)) in D. unfold append. nia.
    + split;[apply raise;easy|apply push;easy].
Qed.

Lemma projects a d : (size d | word a (S d)-word a d).
Proof. exists (turn a d (word a d)). cbn [word]. unfold append;ring. Qed.

Lemma coin a d y : base a -> (361|y-a) ->
    (stable d y <-> (size d|y-word a d)).
Proof.
  intros A Y. destruct (ready a d A) as [_ [X H]].
  destruct (chord _ _ _ A X Y) as [t T].
  unfold stable in H|-*. rewrite next in H|-*.
  split.
  - intro E. pose proof (Z.divide_sub_r _ _ _ E H) as D.
    rewrite T in D. destruct D as [z Z].
    apply (cancel 19 (d+2) (sign a+19*t)).
    + lia.
    + replace (sign a+19*t) with (sign a+t*19) by ring.
      rewrite Z.gcd_add_mult_diag_r. unfold sign. destruct (a=?214);easy.
    + exists z. apply (proj1 (Z.mul_cancel_r _ _ 19 ltac:(lia))). unfold size in Z;nia.
  - intros [v V]. destruct H as [w W]. exists (w+v*(sign a+19*t)).
    rewrite V,W in T. replace (err y) with
      (w*(19*size d)+v*size d*19*(sign a+19*t)) by lia;ring.
Qed.

Theorem two d x : stable d x <->
  (size d|x-word 214 d) \/ (size d|x-word 290 d).
Proof.
  split.
  - intro H. assert (P : hits 3 x) by (apply (lower 3 (S d+2) x ltac:(lia));exact H).
    apply second in P. destruct P as [A|A].
    + left. refine (proj1 (coin 214 d x (or_introl eq_refl) _) H).
      rewrite <-A;apply rem;lia.
    + right. refine (proj1 (coin 290 d x (or_intror eq_refl) _) H).
      rewrite <-A;apply rem;lia.
  - intros [[v V]|[v V]].
    + apply (coin 214 d x (or_introl eq_refl));[|exists v;easy].
      destruct (ready 214 d (or_introl eq_refl)) as [_ [A _]].
      replace (x-214) with (word 214 d-214+size d*v) by nia.
      apply Z.divide_add_r;[easy|apply Z.divide_mul_l,nested].
    + apply (coin 290 d x (or_intror eq_refl));[|exists v;easy].
      destruct (ready 290 d (or_intror eq_refl)) as [_ [A _]].
      replace (x-290) with (word 290 d-290+size d*v) by nia.
      apply Z.divide_add_r;[easy|apply Z.divide_mul_l,nested].
Qed.
