From Stdlib Require Import List Arith PeanoNat Bool Lia.
Import ListNotations.

Definition leN (a b : nat) := a <= b.
Definition iffP (a b : Prop) := a <-> b.
Definition both (a b : Prop) := a /\ b.
Definition negP (a : Prop) := ~a.
Definition allN (f : nat -> Prop) := forall i, f i.
(* A full row is tabulated on 0,...,p-1. Both integer arguments
   are periodic modulo p. 77 is one joint period of the two inputs. *)
Definition rootCount p d x :=
 let z:=((x*x mod p)*x + (p-((d*d mod p)*x) mod p)) mod p in
 length (filter (fun y=>(y*y mod p)=?z) (seq 0 p)).
Definition row p d := map (rootCount p (d mod p)) (seq 0 p).
Definition aligned p d :=
 map (fun i=>rootCount p (d mod p) (((d mod p)*i) mod p)) (seq 0 p).
Definition tables := (list nat * list nat)%type.
Definition raw d := (row 7 (d mod 77),row 11 (d mod 77)).
Definition goal d := (aligned 7 (d mod 77),aligned 11 (d mod 77)).
Definition ok d := negb ((d mod 7 =? 0) || (d mod 11 =? 0)).
Definition source D d := 0<d /\ d<=D /\ ok d=true.
Definition fitsNow D k := exists (code:nat->nat) (read:tables->nat->tables),
 forall d, source D d -> code d<2^k /\ read (raw d) (code d)=goal d.
Definition ask d b := if d<?9 then 0 else if d<?b then 1 else 2.

Definition FeeLaw : Prop :=
allN (fun d => allN (fun k => iffP (fitsNow d k) (leN (ask d 39) k)))
.

Definition FirstLaw : Prop :=
both (fitsNow 8 0) (negP (fitsNow 9 0))
.

Definition NextLaw : Prop :=
both (fitsNow 38 1) (negP (fitsNow 39 1))
.

Definition eql (a b:tables) :=
 if list_eq_dec Nat.eq_dec (fst a) (fst b)
 then if list_eq_dec Nat.eq_dec (snd a) (snd b) then true else false
 else false.
Lemma tab_eq a b : eql a b=true <-> a=b.
Proof. destruct a,b. unfold eql; cbn [fst snd].
  repeat destruct list_eq_dec; intuition congruence.
Qed.
Definition mark p i := existsb (fun x=> x*x mod p =? i mod p) (seq 0 p).
Definition send b i :=
 let a:=mark 7 i in let c:=mark 11 i in
 match b with 0=>0 | 1=> if Bool.eqb a c then 0 else 1
 | _=> (if a then 2 else 0)+(if c then 1 else 0) end.
Definition message b d := send b (d mod 77).
Definition entry b i := (raw i,message b i,goal i).
Definition compare (a b:tables*nat*tables) :=
 if eql (fst (fst a)) (fst (fst b)) && (snd (fst a) =? snd (fst b))
 then eql (snd a) (snd b) else true.
Definition panel n b := map (entry b) (filter ok (seq 0 (S n))).
Definition safe n b :=
 let outcomes:=panel n b in forallb (fun a=>forallb (compare a) outcomes) outcomes.
Lemma controls : safe 8 0=true /\ safe 38 1=true /\ safe 76 2=true.
Proof. vm_compute;auto. Qed.

Lemma separates n b a c : safe n b=true ->
 a<=n -> c<=n -> ok a=true -> ok c=true ->
 raw a=raw c -> message b a=message b c -> goal a=goal c.
Proof.
  intros all le ge va vc same label.
  assert (member:forall d,d<=n -> ok d=true -> In (entry b d) (panel n b)).
  { intros d l h. apply in_map. apply filter_In. split;[apply in_seq;lia|assumption]. }
  unfold safe in all. cbv zeta in all. apply forallb_forall with (x:=entry b a) in all; [|now apply member].
  apply forallb_forall with (x:=entry b c) in all; [|now apply member].
  unfold entry,compare in all. cbn [fst snd] in all.
  rewrite (proj2 (tab_eq _ _) same),label,Nat.eqb_refl in all.
  apply tab_eq. exact all.
Qed.

Lemma legal_mod d : ok (d mod 77)=ok d.
Proof.
  assert (eq:forall p k,77=k*p -> (d mod 77) mod p=d mod p).
  { intros p k same. pose proof (Nat.div_mod d 77 ltac:(lia)).
    replace d with (d mod 77 + (d/77*k)*p) at 2 by (rewrite <-Nat.mul_assoc,<-same;nia).
    now rewrite Nat.Div0.mod_add. }
  unfold ok. rewrite (eq 7 11), (eq 11 7); reflexivity.
Qed.

Lemma adequate D a c : source D a -> source D c -> raw a=raw c ->
 message (ask D 39) a=message (ask D 39) c -> goal a=goal c.
Proof.
  intros [_ [la oa]] [_ [lc oc]] eq m.
  destruct controls as [p [q t]]. unfold ask in m.
  destruct (Nat.ltb_spec0 D 9); [apply (separates _ _ _ _ p);auto;lia|].
  destruct (Nat.ltb_spec0 D 39); [apply (separates _ _ _ _ q);auto;lia|].
  pose proof (Nat.mod_upper_bound a 77 ltac:(lia)).
  pose proof (Nat.mod_upper_bound c 77 ltac:(lia)).
  assert (test:raw (a mod 77)=raw (c mod 77)) by
    (unfold raw;rewrite !Nat.Div0.mod_mod;exact eq).
  assert (same:message 2 (a mod 77)=message 2 (c mod 77)) by
    (unfold message;rewrite !Nat.Div0.mod_mod;exact m).
  pose proof (separates 76 2 (a mod 77) (c mod 77) t ltac:(lia) ltac:(lia)
     ltac:(now rewrite legal_mod) ltac:(now rewrite legal_mod) test same) as g.
  unfold goal in g. rewrite !Nat.Div0.mod_mod in g. exact g.
Qed.

Definition test D b (data:tables) t i :=
 ok i && ((0<?i) && ((i<=?D) && (eql data (raw i) && (t=?message b i)))).
Definition undo D b (data:tables) t :=
 match find (test D b data t) (seq 1 D) with
 | Some i=>goal i
 | None=>([],[])
 end.

Lemma send_fits b i : message b i < 2^b.
Proof.
  unfold message,send. destruct b as [|[|n]];
    destruct (mark 7 (i mod 77)),(mark 11 (i mod 77));cbn [Bool.eqb].
  all:try (cbn;lia).
  all:apply Nat.lt_le_trans with (2^2); [cbn;lia|apply Nat.pow_le_mono_r;lia].
Qed.

Lemma upper D k : ask D 39<=k -> fitsNow D k.
Proof.
  intro size. set (b:=ask D 39).
  exists (message b),(undo D b). intros d live.
  split.
  - apply Nat.lt_le_trans with (2^b); [apply send_fits|apply Nat.pow_le_mono_r;auto;lia].
  - unfold undo. destruct (find _ _) eqn:found.
    + apply find_some in found as [inside yes].
      unfold test in yes. repeat rewrite Bool.andb_true_iff in yes.
      destruct yes as [okn [pos [le [same eq]]]].
      apply Nat.ltb_lt in pos. apply Nat.leb_le in le. apply Nat.eqb_eq in eq. apply tab_eq in same.
      symmetry. apply (adequate D d n);auto. split;auto.
    + exfalso. destruct live as [pos [le okd]].
      pose proof (find_none _ _ found d ltac:(apply in_seq;lia)) as bad.
      unfold test in bad. rewrite okd, (proj2 (Nat.ltb_lt _ _) pos), (proj2 (Nat.leb_le _ _) le),
      (proj2 (tab_eq _ _) eq_refl), Nat.eqb_refl in bad. discriminate.
Qed.

Lemma witnesses :
  (raw 2=raw 9 /\ goal 2<>goal 9) /\
  (raw 17=raw 38 /\ raw 38=raw 39 /\
   goal 17<>goal 38 /\ goal 17<>goal 39 /\ goal 38<>goal 39).
Proof. repeat split; vm_compute; first [reflexivity|discriminate]. Qed.

Lemma lower D k : fitsNow D k -> ask D 39<=k.
Proof.
  intros [code [read works]].
  assert (sep:forall a c, source D a -> source D c ->
          raw a=raw c -> goal a<>goal c -> code a<>code c).
  { intros a c la lc eq diff e. apply diff.
    now rewrite <-(proj2 (works _ la)),<-(proj2 (works _ lc)),eq,e. }
  destruct witnesses as [[x y] [p [q [u [v w]]]]].
  unfold ask. destruct (Nat.ltb_spec0 D 9); [lia|].
  destruct (Nat.ltb_spec0 D 39).
  - assert (a:source D 2) by (split;[lia|split;[lia|reflexivity]]).
    assert (b:source D 9) by (split;[lia|split;[lia|reflexivity]]).
    pose proof (sep _ _ a b x y).
    pose proof (proj1 (works _ a)). pose proof (proj1 (works _ b)).
    destruct k;[cbn [Nat.pow] in *; lia|lia].
  - assert (a:source D 17) by (split;[lia|split;[lia|reflexivity]]).
    assert (b:source D 38) by (split;[lia|split;[lia|reflexivity]]).
    assert (c:source D 39) by (split;[lia|split;[lia|reflexivity]]).
    pose proof (sep _ _ a b p u). pose proof (sep _ _ b c q w).
    pose proof (sep _ _ a c (eq_trans p q) v).
    pose proof (proj1 (works _ a)). pose proof (proj1 (works _ b)). pose proof (proj1 (works _ c)).
    destruct k as [|[|k]];cbn [Nat.pow] in *;lia.
Qed.

Theorem fee_law : FeeLaw.
Proof. intros d k. split; [apply lower|apply upper]. Qed.
Theorem first_law : FirstLaw.
Proof.
  split; [apply upper;cbv;lia|intro can;apply lower in can;cbv in can;lia].
Qed.
Theorem next_law : NextLaw.
Proof.
  split; [apply upper;cbv;lia|intro can;apply lower in can;cbv in can;lia].
Qed.
