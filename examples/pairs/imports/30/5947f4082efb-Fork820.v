From Stdlib Require Import List Arith PeanoNat Bool Lia.
Require Import FirstCatch PrimeWalk.
Import ListNotations.
Require Import PrimeClasses.
Require Import ColumnCover PanelMenus.
Require Import GrowingLists Panels820.

Definition price k := match k with
  | 0=>1 | 1=>2 | 2=>4 | 3=>6 | 4=>9 | 5=>11 | _=>12 end.
Definition choice k := match k with
  | 0=>[2] | 1=>[2;41] | 2=>[2;41;5;7]
  | 3=>[2;41;5;7;43;271]
  | 4=>[2;41;5;7;43;3;13;163;409]
  | 5=>[2;41;5;7;43;271;3;13;163;409;19]
  | _=>pool end.
Definition early := [2;41;5;7;43;163;409].
Definition late := 271::choice 4.
Definition recipe k := match k with
  | 0=>tests0 | 1=>tests1 | 2=>tests2 | 3=>tests3 | 4=>tests4
  | 5=>tests5 | _=>tests6 end.

Lemma reduced : exists f, reduction 820 pool f.
Proof. apply pool_ok;[easy|vm_compute;reflexivity]. Qed.

Definition usable C k L := unique L && forallb (fun i=>occurs i pool) L &&
  protects k pool C L.
Definition check C k := usable C k (choice k) &&
  (length (choice k)=?price k) && witness 820 k pool (price k) (recipe k).
Lemma verified :
  let C:=classes 820 pool in
    forallb (check C) (seq 0 7) && usable C 3 early && usable C 4 late=true.
Proof. vm_compute;reflexivity. Qed.
Lemma arise k L (ok:usable (classes 820 pool) k L=true) :
    NoDup L /\ B.serves 820 k L.
Proof.
  unfold usable in ok;rewrite !andb_true_iff,forallb_forall in ok.
  destruct ok as [[a m] h]. destruct reduced as [f r].
  split;[apply unique_list;easy|].
  refine (protects_ok _ _ _ _ _ r (Nat.le_refl 820) _ h).
  intros i u;apply membership;auto.
Qed.
Lemma options820 : forall k,k<=6 ->
    NoDup (choice k) /\ B.serves 820 k (choice k) /\
    length (choice k)=price k /\ witness 820 k pool (price k) (recipe k)=true.
Proof.
  intros k h. pose proof verified as T;cbv zeta in T.
  destruct (proj1 (andb_true_iff _ _) T) as [L _].
  destruct (proj1 (andb_true_iff _ _) L) as [V _].
  clear T L. pose proof (proj1 (forallb_forall _ _) V) as T.
  specialize (T k ltac:(apply in_seq;lia)). unfold check in T.
  destruct (proj1 (andb_true_iff _ _) T) as [x c].
  destruct (proj1 (andb_true_iff _ _) x) as [a b]. apply Nat.eqb_eq in b.
  destruct (arise _ _ a). repeat split;assumption.
Qed.
Theorem exact_at k :
    optimum 820 k (choice k) /\ length (choice k)=price k.
Proof.
  destruct reduced as [f red]. set (j:=Nat.min k 6).
  destruct (options820 j ltac:(unfold j;lia)) as [a [b [e t]]].
  assert (P:choice k=choice j /\ price k=price j).
  { destruct (le_dec k 6) as [l|l].
    - unfold j;rewrite Nat.min_l by lia;easy.
    - unfold j;rewrite Nat.min_r by lia.
      clear -l. destruct k as [|[|[|[|[|[|k]]]]]];[lia|lia|lia|lia|lia|lia|easy]. }
  rewrite (proj1 P),(proj2 P). split;[split;[easy|split]|easy].
  - destruct (le_dec k 6);[unfold j in b;rewrite Nat.min_l in b by easy;rewrite (proj1 P) in b;exact b|].
    unfold j;rewrite Nat.min_r by (clear -n;lia). apply (full _ _ _ red).
  - intros L _ s. rewrite e. apply (minimum 820 j pool f _ _ _ (Nat.le_refl 820) red t).
    intros I [cap valid] bad. apply s;[split;[exact (Nat.le_trans _ _ _ cap (Nat.le_min_l k 6))|easy]|easy].
Qed.
Lemma samples3 : forallb (acceptable 820 3 pool) tests3=true.
Proof.
  pose proof (proj2 (proj2 (proj2 (options820 3 ltac:(lia))))) as h.
  exact (proj1 (proj1 (andb_true_iff _ _) h)).
Qed.
Lemma samples4 : forallb (acceptable 820 4 pool) tests4=true.
Proof.
  pose proof (proj2 (proj2 (proj2 (options820 4 ltac:(lia))))) as h.
  exact (proj1 (proj1 (andb_true_iff _ _) h)).
Qed.
Lemma obstruct : bothPossible 6 9 (menus 820 pool tests3) (menus 820 pool tests4)=false.
Proof. vm_compute;reflexivity. Qed.
Theorem incompatible X Y (a:B.serves 820 3 X) (b:B.serves 820 4 Y)
    (h:incl X Y) : 7<=length X \/ 10<=length Y.
Proof.
  destruct (le_dec 7 (length X));[auto|]. destruct (le_dec 10 (length Y));[auto|].
  destruct reduced as [f red].
  pose proof (required _ _ _ _ _ _ (Nat.le_refl 820) red samples3 a) as U.
  pose proof (required _ _ _ _ _ _ (Nat.le_refl 820) red samples4 b) as V.
  assert (m:incl (map f X) (map f Y)).
  { intros t H. apply in_map_iff in H. destruct H as [i [<- I]]. apply in_map;auto. }
  assert (cx:length (map f X)<=6) by (rewrite length_map;clear -n;lia).
  assert (cy:length (map f Y)<=9) by (rewrite length_map;clear -n0;lia).
  pose proof (joint 6 9 _ _ _ _ U V cx
      cy m) as bad.
  rewrite obstruct in bad;discriminate.
Qed.

Theorem lost : ~chain 820.
Proof.
  intros [F [grow best]].
  assert (hi:forall k,length (F k)<=price k).
  { intro k;destruct (exact_at k) as [[nd [s _]] e];rewrite <-e.
    exact (proj2 (proj2 (best k)) _ nd s). }
  pose proof (incompatible _ _ (proj1 (proj2 (best 3))) (proj1 (proj2 (best 4)))
    (grow 3 4 ltac:(lia))).
  pose proof (hi 3);pose proof (hi 4);cbn [price] in *;lia.
Qed.
