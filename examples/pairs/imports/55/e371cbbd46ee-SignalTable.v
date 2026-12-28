(* Room A. The extra branch plan comes from Room B's trees.py, make(11).
   Recheck all its leaves against the actual binomial polynomial. *)
From Stdlib Require Import List Arith ZArith Lia Bool PeanoNat.
Require Import PolynomialRows AffineRows OrbitCounts SixTables.
Import ListNotations.
Open Scope Z_scope.
Definition plan11 := (fork (fork (fork (live 0)
  (live 0))
  (fork (fork (flat 2)
  (fork (fork (fork (live 9)
  (live 9))
  (flat 6))
  (flat 4)))
  (live 1)))
  (fork (fork (live 1)
  (live 1))
  (fork (live 3)
  (fork (fork (flat 7)
  (fork (fork (fork (fork (live 16)
  (live 16))
  (flat 13))
  (flat 11))
  (flat 9)))
  (live 6))))).
Lemma checked11 : verify 11 8 3 plan11=true.
Proof. vm_compute;reflexivity. Qed.
Definition line11 : list Z := [8;14;20;28;40;56;96;128;144;240;240;368;368;624;624;1136;2160].
Lemma all11 : model 11 16 line11.
Proof.
  apply (certify 11 8 3 _ _ _ checked11).
  - vm_compute;reflexivity.
  - exists ((fact 11/bits 8)/2). vm_compute;reflexivity.
  - vm_compute;reflexivity.
Qed.
Open Scope nat_scope.

Definition keys := [11;14;27;29;46;91;123].
Definition seven k := In k keys.
Definition cut k :=
  match k with | 11 => 16 | 14 => 12 | 27 => 17 | 29 => 20 | 46 => 12 | 91 => 17 | 123 => 17 | _=>0 end.
Definition line k :=
  match k with | 11 => line11 | 14 => line14 | 27 => line27 | 29 => line29 | 46 => line46 | 91 => line91 | 123 => line123 | _=>[] end.
Definition point := (nat*nat)%type.
Definition stop (x:point) : point := (fst x,Nat.min (snd x) (cut (fst x))).
Definition level (x:point) := nth (snd x) (line (fst x)) 0%Z.
Definition after (x:point) j := level (stop (fst x,snd x+j)).
Definition valid (x:point) := seven (fst x) /\ snd x<=cut (fst x).
Definition early x := snd x<cut (fst x).
Definition records := flat_map (fun k=>map (fun i=>(k,i)) (seq 0 (S (cut k)))) keys.
Definition wires : list (point*point) := [
    ((11,0),(14,0));
    ((11,1),(14,1));
    ((11,5),(29,2));
    ((11,6),(29,3));
    ((11,9),(11,10));
    ((11,11),(11,12));
    ((11,13),(11,14));
    ((14,3),(46,0));
    ((14,5),(27,2));
    ((14,6),(14,7));
    ((14,8),(14,9));
    ((14,10),(14,11));
    ((14,10),(91,1));
    ((14,11),(91,1));
    ((27,0),(29,0));
    ((27,1),(29,1));
    ((27,6),(29,7));
    ((27,12),(27,13));
    ((27,14),(27,15));
    ((29,6),(91,2));
    ((29,8),(29,9));
    ((29,10),(29,11));
    ((29,12),(29,13));
    ((29,14),(29,15));
    ((29,16),(29,17));
    ((29,18),(29,19));
    ((46,9),(46,11));
    ((91,0),(123,0));
    ((91,14),(91,15))].
Definition same x y := (Nat.eqb (fst x) (fst y) && Nat.eqb (snd x) (snd y))%bool.
Definition link x y := existsb (fun e=>same x (fst e) && same y (snd e)) wires.
Definition boundary x y := (same x (14,12) && same y (46,1))%bool.
Definition touch x y :=
   (same x y || link x y || link y x || boundary x y || boundary y x)%bool.
Definition actual x := (existsb (Nat.eqb (fst x)) keys && Nat.ltb (snd x) (cut (fst x)))%bool.
Definition test x y :=
  (actual x && actual y && Z.eqb (level x) (level y) &&
   negb (Z.eqb (after x 1) (after y 1) && Z.eqb (after x 2) (after y 2)))%bool.

Lemma at_depth k : seven k -> model k (cut k) (line k).
Proof.
  unfold seven,keys. cbn [In].
  intros [<-|[<-|[<-|[<-|[<-|[<-|[<-|F]]]]]]].
  - exact all11.
  - exact all14.
  - exact all27.
  - exact all29.
  - exact all46.
  - exact all91.
  - exact all123.
  - contradiction.
Qed.

Lemma examples : forallb (fun e=>test (fst e) (snd e)) wires=true.
Proof. vm_compute;reflexivity. Qed.
Lemma covered : forallb (fun x=>forallb (fun y=>
    negb (Z.eqb (level x) (level y)) || touch x y) records) records=true.
Proof. vm_compute;reflexivity. Qed.

Lemma member x : In x records <-> valid x.
Proof.
  destruct x as [k i];unfold valid,seven,records;cbn [fst snd]. rewrite in_flat_map. split.
  - intros [a [K I]]. apply in_map_iff in I as [j [E L]].
    inversion E;subst. apply in_seq in L. split;[easy|lia].
  - intros [K I]. exists k. split;[easy|]. apply in_map,in_seq;lia.
Qed.
Lemma knows k b : seven k -> Z.of_nat (seen k b)=level (stop (k,b)).
Proof. intro H;exact (at_depth k H b). Qed.
Lemma future x j : seven (fst x) ->
    Z.of_nat (seen (fst x) (snd x+j))=after x j.
Proof. intro H. apply knows;easy. Qed.
Lemma live x : actual x=true -> seven (fst x) /\ early x.
Proof.
  unfold actual,early,seven. rewrite Bool.andb_true_iff,existsb_exists,Nat.ltb_lt.
  intros [[k [K E]] I]. apply Nat.eqb_eq in E. subst k;easy.
Qed.
Lemma edge x y : In (x,y) wires ->
    seven (fst x) /\ early x /\ seven (fst y) /\ early y /\
    seen (fst x) (snd x)=seen (fst y) (snd y) /\
    exists j,seen (fst x) (snd x+j)<>seen (fst y) (snd y+j).
Proof.
  intro H. pose proof examples as E. rewrite forallb_forall in E.
  specialize (E (x,y) H). cbn [fst snd] in E. unfold test in E.
  rewrite !Bool.andb_true_iff,Z.eqb_eq in E. destruct E as [[[P Q] Z] A].
  destruct (live _ P) as [K L],(live _ Q) as [T U].
  refine (conj K (conj L (conj T (conj U (conj _ _))))).
  - apply Nat2Z.inj. rewrite (at_depth _ K),(at_depth _ T).
    unfold early in *. rewrite !Nat.min_l by lia. exact Z.
  - rewrite Bool.negb_true_iff,Bool.andb_false_iff,!Z.eqb_neq in A.
    destruct A as [B|B];[exists 1|exists 2];intro bad;apply B;
      rewrite <- !future by easy;now rewrite bad.
Qed.
Lemma identical x y : same x y=true <-> x=y.
Proof.
  destruct x,y;unfold same. rewrite Bool.andb_true_iff,!Nat.eqb_eq;cbn;intuition congruence.
Qed.
Lemma linked x y : link x y=true -> In (x,y) wires.
Proof.
  unfold link. rewrite existsb_exists. intros [[a b] [L F]].
  rewrite Bool.andb_true_iff,!identical in F. cbn in F;destruct F as [-> ->];easy.
Qed.
Lemma alternatives x y : valid x -> valid y -> level x=level y ->
  x=y \/ In (x,y) wires \/ In (y,x) wires \/
  (x=(14,12) /\ y=(46,1)) \/ (y=(14,12) /\ x=(46,1)).
Proof.
  intros X Y E. pose proof covered as P.
  rewrite forallb_forall in P. specialize (P x (proj2 (member _) X)).
  rewrite forallb_forall in P. specialize (P y (proj2 (member _) Y)).
  rewrite E,Z.eqb_refl in P. cbn [negb orb] in P.
  unfold touch,boundary in P.
  rewrite !Bool.orb_true_iff,!Bool.andb_true_iff,!identical in P.
  pose proof (linked x y);pose proof (linked y x);tauto.
Qed.
Lemma tail b : 12<=b ->
 seen 14 b=seen 46 1 /\ seen 14 (b+1)<>seen 46 (1+1).
Proof.
  intro L. split.
  - apply Nat2Z.inj. rewrite all14,all46,Nat.min_r by lia. vm_compute;reflexivity.
  - intro E. apply (f_equal Z.of_nat) in E. rewrite all14,all46,Nat.min_r in E by lia.
    vm_compute in E;discriminate.
Qed.
