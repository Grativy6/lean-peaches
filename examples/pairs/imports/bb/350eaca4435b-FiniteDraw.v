(* Finite pigeonhole principle for fixed-length lists of coefficients.
   Inputs are distinct. Duplicate outputs are allowed. *)
From Stdlib Require Import Arith Lia ZArith List.
Require Import PolynomialRows SplitRows TapeShift SlotHeight.
Import ListNotations.
Open Scope nat_scope.

Lemma distinct_products {A B:Type} (xs:list A) (ys:list B) :
    NoDup xs -> NoDup ys -> NoDup (list_prod xs ys).
Proof.
  intros H N. induction H as [|a xs U V I];[constructor|].
  cbn [list_prod]. apply NoDup_app;auto.
  - apply NoDup_map_NoDup_ForallPairs;[intros x y X Y J;now inversion J|assumption].
  - intros x E L. rewrite in_map_iff in E. destruct E as [z [<- Z0]].
    apply in_prod_iff in L;tauto.
Qed.

Fixpoint words {A:Type} (abc:list A) n : list (list A) :=
  match n with
  | O=>[[]]
  | S j=>map (fun p=>fst p::snd p) (list_prod abc (words abc j))
  end.
Lemma length_words {A:Type} (abc:list A) n :
    length (words abc n)=length abc ^ n.
Proof.
  induction n;[reflexivity|].
  cbn [words]. rewrite length_map,length_prod,IHn. reflexivity.
Qed.
Lemma distinct_words {A:Type} (abc:list A) n :
    NoDup abc -> NoDup (words abc n).
Proof.
  intro H. induction n;[constructor;[easy|constructor]|].
  cbn [words]. apply NoDup_map_NoDup_ForallPairs.
  - intros [x xs] [y ys] X Y J. cbn in J. now inversion J.
  - now apply distinct_products.
Qed.
Lemma in_words {A:Type} (abc:list A) n w :
    In w (words abc n) <-> length w=n /\ incl w abc.
Proof.
  revert w. induction n as [|n I];intros [|a w];cbn [words length].
  - split;[intros;split;[reflexivity|intros i J;contradiction]|intros;now left].
  - split;[intros [E|F];[discriminate|contradiction]|intros [E _];discriminate].
  - rewrite in_map_iff. split.
    + intros [[x xs] [E _]];discriminate.
    + intros [E _];discriminate.
  - rewrite in_map_iff. split.
    + intros [[x xs] [J M]]. cbn in J;inversion J;subst.
      apply in_prod_iff in M. destruct M as [X N]. apply I in N.
      destruct N as [L U]. split;[lia|]. intros y [<-|Y];auto.
    + intros [E H]. exists (a,w). split;[reflexivity|].
      apply in_prod;[apply H;now left|apply I]. split;[lia|].
      intros y Y;apply H;now right.
Qed.

Lemma clash {A B:Type} (eqB:forall a b:B,{a=b}+{a<>b}) (f:A->B) xs :
  NoDup xs ->
  NoDup (map f xs) \/ exists x y,In x xs /\ In y xs /\ x<>y /\ f x=f y.
Proof.
  intro H. induction H as [|a xs U N I];[left;constructor|].
  destruct I as [D|[x [y [X [Y J]]]]].
  - destruct (in_dec eqB (f a) (map f xs)) as [T|T].
    + apply in_map_iff in T. destruct T as [z [Z0 H]]. right. exists a,z.
      split;[now left|]. split;[now right|]. split;[intro;subst;contradiction|auto].
    + left;constructor;auto.
  - right;exists x,y;split;[now right|]. split;[now right|exact J].
Qed.
Lemma collide {A B:Type} (eqB:forall a b:B,{a=b}+{a<>b}) (f:A->B) xs ys :
    NoDup xs -> (forall a,In a xs -> In (f a) ys) -> length ys<length xs ->
    exists x y,In x xs /\ In y xs /\ x<>y /\ f x=f y.
Proof.
  intros N H L. destruct (clash eqB f xs N) as [D|T];[|exact T].
  assert (I:incl (map f xs) ys).
  { intros b E;apply in_map_iff in E;destruct E as [x [<- X]];auto. }
  pose proof (NoDup_incl_length D I);rewrite length_map in H0;lia.
Qed.

Definition alphabet L := map Z.of_nat (seq 0 (2^L)).
Definition signed s := map (fun z=> (z-bits s)%Z) (alphabet (s+2)).
Lemma alphabet_size L : length (alphabet L) = 2^L.
Proof. unfold alphabet;now rewrite length_map,length_seq. Qed.
Lemma signed_size s : length (signed s)=2^(s+2).
Proof. unfold signed;now rewrite length_map,alphabet_size. Qed.
Lemma digits_unique L : NoDup (alphabet L).
Proof.
  apply NoDup_map_NoDup_ForallPairs;[intros x y X Y;lia|apply seq_NoDup].
Qed.
Lemma letters L x : In x (alphabet L) <-> (0<=x<bits L)%Z.
Proof.
  unfold alphabet;rewrite in_map_iff.
  assert (P:Z.of_nat (2^L)=bits L) by (rewrite Nat2Z.inj_pow;reflexivity).
  split.
  - intros [u [<- E]]. rewrite in_seq in E;lia.
  - intro H. exists (Z.to_nat x);rewrite in_seq;lia.
Qed.
Lemma signed_cover s x : (Z.abs x<=bits s)%Z -> In x (signed s).
Proof.
  intro P. unfold signed. apply in_map_iff. exists (x+bits s)%Z;split;[ring|].
  apply letters. rewrite concat. change (bits 2) with 4%Z. pose proof (positive s);lia.
Qed.

Lemma twin_capacity d L k m s (f:tape*tape -> list tape) :
    (forall p q,In p (words (alphabet L) (S d)) ->
          In q (words (alphabet L) (S d)) ->
          In (f (p,q)) (words (words (signed s) k) m)) ->
    (s+2)*k*m < 2*(L*S d) ->
    exists p q a b,
       In p (words (alphabet L) (S d)) /\ In q (words (alphabet L) (S d)) /\
       In a (words (alphabet L) (S d)) /\ In b (words (alphabet L) (S d)) /\
       (p,q)<>(a,b) /\ f (p,q)=f (a,b).
Proof.
  intros H K.
  set (input:=words (alphabet L) (S d)).
  set (outputs:=words (words (signed s) k) m).
  assert (N:NoDup input) by (apply distinct_words,digits_unique).
  assert (L0:length outputs<length (list_prod input input)).
  { unfold input,outputs. rewrite length_prod,!length_words,alphabet_size,signed_size.
    rewrite <- !Nat.pow_mul_r,<-Nat.pow_add_r. apply Nat.pow_lt_mono_r;lia. }
  assert (T:forall w,In w (list_prod input input) -> In (f w) outputs).
  { intros [p q] M. apply in_prod_iff in M;apply H;tauto. }
  destruct (collide (list_eq_dec (list_eq_dec Z.eq_dec)) _ _ _
    (distinct_products _ _ N N) T L0) as [[p q] [[a b] [U [V R]]]].
  apply in_prod_iff in U,V. exists p,q,a,b;tauto.
Qed.
