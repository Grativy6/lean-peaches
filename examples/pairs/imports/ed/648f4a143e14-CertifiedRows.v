(* Certify every row in one allowance. The integers l are claimed common
   multiples. They need not be least. A fuel limit must prove it reached 2l. *)
From Stdlib Require Import List ZArith Arith Lia.
Require Import CheckPascal PolynomialRows SplitRows.
Require RivalBound ShortPrice RowScale.
Import ListNotations.
Open Scope Z_scope.

Lemma uncast a b : (Z.of_nat a|Z.of_nat b) -> Nat.divide a b.
Proof.
  intros [u E]. destruct (Nat.eq_dec a 0) as [->|X].
  - exists O;lia.
  - assert (U:0<=u) by nia.
    apply (f_equal Z.to_nat) in E. rewrite Z2Nat.inj_mul,!Nat2Z.id in E by lia.
    exists (Z.to_nat u). exact E.
Qed.

Fixpoint multiple (k:nat) (l:Z) :=
  match k with
  | O=>0<?l
  | S i=>((l mod Z.of_nat (S i) =? 0) && multiple i l)%bool
  end.
Lemma multiple_ok k l : multiple k l=true -> 0<l /\
    (forall i,(0<i<=k)%nat -> (Z.of_nat i|l)).
Proof.
  induction k;cbn [multiple].
  - rewrite Z.ltb_lt. intros T. split;[easy|intros;lia].
  - rewrite Bool.andb_true_iff,Z.eqb_eq,Z.mod_divide by lia.
    intros [V P]. destruct (IHk P) as [L Y]. split;[easy|].
    intros i T. destruct (Nat.eq_dec i (S k));[now subst|apply Y;lia].
Qed.
Lemma budget k n l : multiple k l=true ->
   (5<=k)%nat -> (exists j,k=(2*j+1)%nat) -> RowScale.hit n k ->
   n<>(2*k+1)%nat -> (Z.of_nat n+1 | l*2) /\ Z.of_nat n<l*2.
Proof.
  intros P lo odd H A. destruct (multiple_ok _ _ P) as [L T].
  assert (Q:Nat.divide (RowScale.common k) (Z.to_nat l)).
  { apply RowScale.least. intros i E. apply uncast. rewrite Z2Nat.id by lia. now apply T. }
  pose proof (cast_div _ _ (RivalBound.later k n lo odd H A)) as R.
  apply cast_div in Q. rewrite Z2Nat.id in Q by lia.
  rewrite Nat2Z.inj_succ,Nat2Z.inj_mul in R. change (Z.of_nat n+1|Z.of_nat (RowScale.common k)*2) in R.
  assert (J:(Z.of_nat n+1|l*2)).
  { eapply Z.divide_trans;[exact R|]. destruct Q as [m ->]. exists m;ring. }
  split;[exact J|assert (V:0<l*2) by lia;pose proof (Z.divide_pos_le _ _ V J);lia].
Qed.

Fixpoint scan (fuel:nat) (half m b z:Z) : bool :=
  match fuel with
  | O => b<=?z
  | S i => if b<=?z then true else
      (((z<=?half) || negb (b mod (z+1)=?0)) && scan i half m b (z+m))%bool
  end.

Lemma scan_ok fuel half m b z n :
  0<m -> 0<=n -> half<n -> n<b -> (n+1|b) -> scan fuel half m b z=true ->
  forall j, 0<=j -> n=z+j*m -> False.
Proof.
  intros P N R U T. revert z. induction fuel;intros z H j J E;cbn [scan] in H.
  - apply Z.leb_le in H. nia.
  - destruct (b<=?z) eqn:L;[apply Z.leb_le in L;nia|].
    rewrite Bool.andb_true_iff,Bool.orb_true_iff,Z.leb_le,Bool.negb_true_iff,Z.eqb_neq in H.
    destruct H as [A B]. destruct (Z.eq_dec j 0) as [K|K].
    + assert (n=z) by nia. subst z. destruct A;[lia|].
      apply H. now apply Z.mod_divide;[lia|].
    + apply (IHfuel _ B (j-1));[lia|nia].
Qed.

Lemma residue q x n : 0<=n -> (bits q|x-n) ->
   exists j, 0<=j /\ n=x mod bits q+j*bits q.
Proof.
  intros D [y Y]. pose proof (positive q) as P.
  pose proof (Z.mod_pos_bound x _ P) as E.
  set (j:=x/bits q-y).
  assert (J:n=x mod bits q+j*bits q) by (unfold j;rewrite Z.mod_eq by lia;nia).
  exists j. split;[nia|exact J].
Qed.

Fixpoint distinct (xs:list Z) :=
  match xs with
  | []=>true
  | x::ys=>((forallb (fun y=>negb (x=?y)) ys) && distinct ys)%bool
  end.
Lemma distinct_ok xs : distinct xs=true -> NoDup xs.
Proof.
  induction xs as [|x ys I];cbn [distinct];[constructor|].
  rewrite Bool.andb_true_iff,forallb_forall.
  intros [A B]. constructor;[intro X;specialize (A x X);rewrite Z.eqb_refl in A;easy|auto].
Qed.

Definition shape (k w h q r:nat) (xs:list Z) :=
  let two:=negb (Nat.eqb k (length xs)) in
  (negb (Nat.eqb (length xs) 0) && distinct xs &&
   Nat.eqb k (length xs+remnant two) &&
   obstruct two r h (leading k) (second k) xs &&
   (fact k mod bits w =? 0) &&
   forallb (fun x=>Nat.leb (h+cost x xs+q) (S (2*k+w))) xs)%bool.

Theorem deep_near k w h q r xs :
  test k w xs=true -> shape k w h q r xs=true ->
  forall n, (bits (2*k+w) | poly k n) ->
  (forall x,In x xs -> ~(bits q|x-n)) -> False.
Proof.
  intros T H n D J. unfold shape in H.
  set (two:=negb (Nat.eqb k (length xs))) in *.
  rewrite !Bool.andb_true_iff,Bool.negb_true_iff,Nat.eqb_neq,Nat.eqb_eq,forallb_forall in H.
  destruct H as [[[[[P U] V] X] _] Z].
  eapply split_rows;[|apply distinct_ok;exact U|exact V|exact X|exact (test_ok _ _ _ T)| |exact J|exact D].
  - intro F. subst xs. contradiction.
  - intros x Y. apply Nat.leb_le. exact (Z x Y).
Qed.

Definition accepted (k w h q r fuel:nat) (l:Z) (xs:list Z) :=
  (shape k w h q r xs && multiple k l &&
   forallb (fun x=>scan fuel (Z.of_nat (2*k+1)) (bits q) (l*2) (x mod bits q)) xs)%bool.

Definition unique k := forall n, RowScale.hit n k <-> n=(2*k+1)%nat.

Theorem certify k w h q r fuel l xs :
  (5<=k)%nat -> (exists j,k=(2*j+1)%nat) ->
  test k w xs=true -> accepted k w h q r fuel l xs=true ->
  unique k.
Proof.
  intros lo odd T H n. split;[|intros ->;apply RowScale.halfway].
  intro A. destruct (Nat.eq_dec n (2*k+1)) as [Y|Y];[easy|exfalso].
  unfold accepted in H. rewrite !Bool.andb_true_iff,forallb_forall in H.
  destruct H as [[X M] Q].
  destruct (budget _ _ _ M lo odd A Y) as [D E].
  apply (deep_near _ _ _ _ _ _ T X (Z.of_nat n)).
  - apply hit_deep;[exact A|].
    unfold shape in X. rewrite !Bool.andb_true_iff in X.
    destruct X as [[_ X] _]. apply Z.mod_divide;[apply nonzero|now apply Z.eqb_eq].
  - intros x I K. destruct (residue q x (Z.of_nat n) (Nat2Z.is_nonneg n) K) as [j [J G]].
    pose proof (proj1 (ShortPrice.half_count n k A)) as Z.
    assert (B: Z.of_nat (2*k+1)<Z.of_nat n) by lia.
    exact (scan_ok _ _ _ _ _ _ (positive q) (Nat2Z.is_nonneg n) B E D (Q x I) j J G).
Qed.
