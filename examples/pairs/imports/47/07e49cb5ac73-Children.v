(* A test of the next output place can depend only on earlier input
   digits. The possible next input digits are then either all or none. *)
From Stdlib Require Import Arith PeanoNat ZArith Bool Lia.
Require Import Tape19 River19 Notebook.
Local Open Scope nat_scope.
Definition valid d x := x<width d /\ test d x.
Definition extends d x := exists y,valid (S d) y /\ y mod width d=x.
Definition several d x := x=west d \/ x=east d.
Definition child d x i := x+i*width d.
Definition newest d x := x/width d.
Definition badge x := x mod 361 / 19.

Lemma west_book : book west.
Proof. apply route;left;easy. Qed.
Lemma east_book : book east.
Proof. apply route;right;easy. Qed.
Lemma inside d x : several d x -> valid d x.
Proof.
  intros [-> | ->];split.
  - apply west_book.
  - apply west_book.
  - apply east_book.
  - apply east_book.
Qed.
Lemma base_case x : valid 0 x <-> x<361 /\ x mod 19=5.
Proof.
  unfold valid,test. rewrite actual,small.
  rewrite <- (Nat2Z.inj_iff (x mod 19) 5),Nat2Z.inj_mod. easy.
Qed.
Lemma belongs a d : base a -> several d (row a d).
Proof. intros [-> | ->];[left|right];easy. Qed.
Lemma initial d a : base a -> row a (S d) mod width d=row a d.
Proof. intro X;apply down;easy. Qed.
Lemma continue d x : extends d x <-> several d x.
Proof.
  split.
  - intros [y [[_ A] E]]. apply next_test in A. unfold side in A. rewrite E in A. exact A.
  - intro S. destruct (inside _ _ S) as [L _].
    exists x. rewrite Nat.mod_small by easy. split;[|easy].
    split;[rewrite grow;lia|]. apply next_test. unfold side. rewrite Nat.mod_small by easy;exact S.
Qed.

Lemma join d x i : x<width d -> i<19 ->
  child d x i<width (S d) /\ child d x i mod width d=x /\ newest d (child d x i)=i.
Proof.
  intros L I. unfold newest,child. rewrite grow. pose proof (top d).
  rewrite Nat.Div0.mod_add,Nat.div_add,Nat.mod_small,Nat.div_small by lia;nia.
Qed.
Theorem all_children d x i : x<width d -> i<19 ->
  (valid (S d) (child d x i) <-> extends d x).
Proof.
  intros X J. destruct (join _ _ _ X J) as [T [U _]].
  unfold valid. rewrite next_test,continue. unfold side,several. now rewrite U.
Qed.
Theorem choices d y : valid (S d) y <->
  exists x i,several d x /\ i<19 /\ child d x i=y.
Proof.
  split.
  - intros [Y H]. apply next_test in H. exists (y mod width d),(newest d y).
    split;[exact H|]. unfold newest,child. rewrite grow in Y.
    split;[apply Nat.Div0.div_lt_upper_bound;nia|].
    rewrite Nat.add_comm,Nat.mul_comm. symmetry;apply Nat.div_mod. pose proof (top d);lia.
  - intros [x [i [H [I <-]]]]. apply (all_children _ _ _ (proj1 (inside _ _ H)) I),continue;easy.
Qed.
Lemma naming d x i y j : several d x -> several d y -> i<19 -> j<19 ->
 (child d x i=child d y j <-> x=y /\ i=j).
Proof.
  intros X Y I J. split;[|intros [-> ->];easy].
  destruct (join _ _ _ (proj1 (inside _ _ X)) I) as [_ [U V]].
  destruct (join _ _ _ (proj1 (inside _ _ Y)) J) as [_ [W Q]].
  intro E;rewrite E in U,V;split;congruence.
Qed.

Lemma key d x i : badge (child d x i)=badge x.
Proof.
  unfold badge,child. destruct (bottom d) as [a A]. rewrite A,Nat.mul_assoc,Nat.Div0.mod_add;easy.
Qed.
Lemma aside d : badge (west d)=11 /\ badge (east d)=15.
Proof. unfold badge. rewrite west_low,east_low;easy. Qed.
Lemma chosen a d : base a ->
   newest d (row a (S d))<19 /\
   child d (row a d) (newest d (row a (S d)))=row a (S d).
Proof.
  intro A. pose proof (within _ (S d) A) as V. rewrite grow in V.
  split;[apply Nat.Div0.div_lt_upper_bound;nia|]. unfold child,newest.
  pose proof (Nat.div_mod (row a (S d)) (width d) ltac:(pose proof (top d);lia)) as E.
  rewrite (initial _ _ A) in E;nia.
Qed.
Lemma correct d x y i :
  several (S d) y -> y mod width d=x -> i<19 ->
  (extends (S d) (child d x i) <-> i=newest d y).
Proof.
  intros Y E I. rewrite continue.
  assert (K:several d x) by (subst x;destruct Y as [-> | ->];
    [left|right];apply down;[left|right];easy).
  pose proof (join _ _ _ (proj1 (inside _ _ K)) I) as [_ [L R]].
  split.
  - intro H. assert (X : child d x i=y).
    { destruct H as [H|H],Y as [Y|Y];rewrite H in L;rewrite Y in E;try congruence.
      - unfold west in L. unfold east in E.
        rewrite (down _ _ (or_introl eq_refl)) in L. rewrite (down _ _ (or_intror eq_refl)) in E.
        exfalso;apply (different d);unfold west,east;congruence.
      - unfold east in L. unfold west in E.
        rewrite (down _ _ (or_intror eq_refl)) in L. rewrite (down _ _ (or_introl eq_refl)) in E.
        exfalso;apply (different d);unfold west,east;congruence. }
    rewrite X in R;easy.
  - intros ->. rewrite <-E. unfold child,newest. rewrite Nat.add_comm,Nat.mul_comm,<-Nat.div_mod
      by (pose proof (top d);lia). easy.
Qed.
Lemma west_correct d i : i<19 ->
 (extends (S d) (child d (west d) i) <-> i=newest d (west (S d))).
Proof.
  intro I. apply correct;[left;easy|apply down;left;easy|easy].
Qed.
Lemma east_correct d i : i<19 ->
 (extends (S d) (child d (east d) i) <-> i=newest d (east (S d))).
Proof.
  intro I. apply correct;[right;easy|apply down;right;easy|easy].
Qed.

Definition time d :=
  exists g:nat->bool,forall y,valid (S d) y -> (g (newest d y)=true <-> extends (S d) y).
Definition two_tests d :=
  exists g:nat->nat->bool, forall y,valid (S d) y ->
   (g (badge y) (newest d y)=true <-> extends (S d) y).
Theorem two_always d : two_tests d.
Proof.
  exists (fun b i=> i=?newest d (if b=?11 then west (S d) else east (S d))).
  intros y Y. apply choices in Y as [x [i [H [I <-]]]].
  destruct (join _ _ _ (proj1 (inside _ _ H)) I) as [_ [_ R]].
  cbn beta. rewrite key,R,Nat.eqb_eq. destruct H as [-> | ->].
  - rewrite (proj1 (aside d)),west_correct by easy. easy.
  - rewrite (proj2 (aside d)),east_correct by easy. easy.
Qed.
Theorem one_iff d : time d <-> newest d (west (S d))=newest d (east (S d)).
Proof.
  split.
  - intros [g G]. pose proof (G _ (inside (S d) _ (or_introl eq_refl))) as A.
    specialize (G (child d (east d) (newest d (west (S d))))).
    pose proof (proj1 (chosen 214 d (or_introl eq_refl))) as I. fold west in I.
    specialize (G (proj2 (choices d _) (ex_intro _ (east d) (ex_intro _ _ (conj (or_intror eq_refl) (conj I eq_refl)))))).
    destruct (join d _ _ (proj1 (inside d _ (or_intror eq_refl))) I) as [_ [_ V]].
    rewrite V,east_correct in G by easy. apply G,A,continue;left;easy.
  - intro E. exists (fun j=>j=?newest d (west (S d))).
    intros y Y. apply choices in Y as [x [i [H [I <-]]]].
    destruct (join _ _ _ (proj1 (inside _ _ H)) I) as [_ [_ R]].
    cbn beta. rewrite R,Nat.eqb_eq. destruct H as [-> | ->].
    + rewrite west_correct by easy. easy.
    + rewrite east_correct by easy. now rewrite E.
Qed.

Definition older d :=
 exists g:nat->bool,forall y,valid (S d) y ->
   (g (y mod width d)=true <-> extends (S d) y).
Lemma below f d i : book f -> i<=d -> f d mod width i=f i.
Proof.
  intros [B [T K]] L. induction L.
  - apply Nat.mod_small,B.
  - exact (eq_trans (lower _ _ _ _ L (K m)) IHL).
Qed.
Definition false_end f d x := valid (S d) x /\ ~extends (S d) x /\
   forall i,i<=d -> x mod width i=f i.
Theorem late f d : book f -> exists x,false_end f d x.
Proof.
  intro F. pose proof (either f d F) as A. pose proof (either f (S d) F) as B.
  set (i:=if Nat.eqb (newest d (f (S d))) 0 then 1 else 0).
  assert (I : i<19 /\ i<>newest d (f (S d))) by
     (unfold i;destruct (Nat.eqb_spec (newest d (f (S d))) 0);lia).
  exists (child d (f d) i). unfold false_end. split.
  - apply all_children;[apply F|lia|apply continue;easy].
  - pose proof (below f (S d) d F ltac:(lia)) as N. rewrite (correct _ _ _ _ B N (proj1 I)).
    split;[easy|]. intros j J.
    destruct (join d (f d) i (proj1 F d) (proj1 I)) as [_ [P _]].
    assert (M : eqAt d (child d (f d) i) (f d)).
    { unfold eqAt. rewrite P, (Nat.mod_small (f d)) by (apply F). easy. }
    exact (eq_trans (lower d j _ _ J M) (below f d j F J)).
Qed.
Lemma must_see d : ~older d.
Proof.
  intros [g G]. destruct (late west d west_book) as [x [V [N E]]].
  apply N. apply (G x V). rewrite (E d (Nat.le_refl d)).
  pose proof (G _ (inside (S d) _ (or_introl eq_refl))) as P.
  rewrite (below west (S d) d west_book ltac:(lia)) in P.
  apply P,continue;left;easy.
Qed.

Lemma read_high a d : base a -> Z.of_nat (newest d (row a (S d))) =
   (word a (S d)/size d)%Z.
Proof.
  intro A. unfold newest. rewrite Nat2Z.inj_div,power,value by easy;easy.
Qed.
Theorem digits :
 newest 0 (west 1)=14 /\ newest 0 (east 1)=2 /\
 newest 9 (west 10)=16 /\ newest 9 (east 10)=16.
Proof.
  unfold west,east. refine (conj _ (conj _ (conj _ _)));apply Nat2Z.inj;
    rewrite read_high by (unfold base;auto);
    vm_compute;reflexivity.
Qed.
