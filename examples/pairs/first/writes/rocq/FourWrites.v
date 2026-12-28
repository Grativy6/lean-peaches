From Stdlib Require Import List Bool NArith Lia.
Import ListNotations.
Open Scope N_scope.

Definition iffP (p q : Prop) := p <-> q.
Definition both (p q : Prop) := p /\ q.
Definition either (p q : Prop) := p \/ q.
Definition deny (p : Prop) := ~p.
Definition allB (p : bool -> Prop) := forall x, p x.
Definition allWord (p : N -> Prop) := forall w, p w.
Definition first := 76657.
Definition second := 76766.
Definition third := 79105.
Definition fourth := 79324.
Definition named w := w=first \/ w=second \/ w=third \/ w=fourth.

(* Read both sources from the old state. Every digit has one destination
   and an unordered pair of sources. *)
Inductive Cell := A | B | C.
Inductive Time := T1 | T2 | T3 | T4.
Record State := state { ra : bool; rb : bool; rc : bool }.
Definition cell (s : State) r :=
  match r with A=>ra s | B=>rb s | C=>rc s end.
Definition nand a b := negb (andb a b).
Definition write (i : N) (s : State) :=
  let a:=ra s in let b:=rb s in let c:=rc s in
  match i with
  | 0 => state (nand a a) b c | 1 => state (nand a b) b c
  | 2 => state (nand a c) b c | 3 => state (nand b b) b c
  | 4 => state (nand b c) b c | 5 => state (nand c c) b c
  | 6 => state a (nand a a) c | 7 => state a (nand a b) c
  | 8 => state a (nand a c) c | 9 => state a (nand b b) c
  | 10 => state a (nand b c) c | 11 => state a (nand c c) c
  | 12 => state a b (nand a a) | 13 => state a b (nand a b)
  | 14 => state a b (nand a c) | 15 => state a b (nand b b)
  | 16 => state a b (nand b c) | _ => state a b (nand c c)
  end.

Definition rank i j k l := ((i * 18 + j) * 18 + k) * 18 + l.
Definition trace i j k l x y t :=
  let s1:=write i (state x y false) in
  let s2:=write j s1 in let s3:=write k s2 in
  match t with T1=>s1 | T2=>s2 | T3=>s3 | T4=>write l s3 end.
Definition inspect w x y t :=
  trace (w/18/18/18) (w/18/18 mod 18) (w/18 mod 18) (w mod 18) x y t.
Definition execute w x y :=
  if w <? 104976 then Some (rc (inspect w x y T4)) else None.
Definition computes w := forall x y, execute w x y = Some (xorb x y).

Definition sorted a b := if a <=? b then (a,b) else (b,a).
Definition intact a b c d :=
  if (a <? c) || ((a =? c) && (b <=? d)) then ((a,b),(c,d)) else ((c,d),(a,b)).
Definition restore a b c d (cross : bool) :=
  let '(i,j) := sorted a c in let '(p,q) := sorted b d in
  if cross then ((i,q),(j,p)) else ((i,p),(j,q)).
Definition readRows w a b c d :=
  if (a =? c) || (b =? d) then Some (restore a b c d false)
  else option_map (restore a b c d) (execute w (c <? a) (d <? b)).
Definition solves w := forall a b c d, readRows w a b c d = Some (intact a b c d).

Inductive Index := I | II | III | IV.
Definition pick i := match i with I=>first | II=>second | III=>third | IV=>fourth end.
Definition bijection :=
  (forall i j, pick i = pick j -> i=j) /\
  (forall w, solves w <-> exists i, pick i=w).
Definition agree w v x y t := inspect w x y t = inspect v x y t.
Definition sameFinish x y := agree first third x y T4.
Definition middle :=
  inspect first false true T2 = state true true true /\
  inspect third false true T2 = state false false true.
Definition uninformative x y t :=
  exists i j, i<>j /\ agree (pick i) (pick j) x y t.

Record Probe := probe { left : bool; right : bool; time : Time; which : Cell }.
Definition allTap (p : Probe -> Prop) := forall t, p t.
Definition allTime (p : Time -> Prop) := forall t, p t.
Definition read (p : Probe) i :=
  cell (inspect (pick i) (left p) (right p) (time p)) (which p).
Definition early p := match time p, which p with
  | T2,A | T2,B => negb (andb (left p) (right p))=true | _,_ => False end.
Definition late p := match time p,which p with
  | T3,C => andb (left p) (right p)=true | _,_ => False end.
Definition separates (f g : Index -> bool) :=
  forall i j, f i=f j -> g i=g j -> i=j.
Definition pair p q := separates (read p) (read q).
Definition sameInput (p q : Probe) := left p=left q /\ right p=right q.
Definition startRead := read (probe false true T2 A).
Definition follow i := if startRead i then read (probe false true T3 B) i
                       else read (probe false true T3 A) i.
Definition adaptive := separates startRead follow.
Definition raw w a b c d := option_map (restore a b c d) (execute w (c <? a) (d <? b)).
Definition tie := forall w, ~
  (raw w 1 3 2 1 = Some (intact 1 3 2 1) /\
   raw w 1 3 1 1 = Some (intact 1 3 1 1)).

Definition RowsLaw : Prop :=
allWord (fun w => iffP (solves w) (computes w))
.

Definition WinnersLaw : Prop :=
allWord (fun w => iffP (solves w) (named w))
.

Definition FourLaw : Prop :=
bijection
.

Definition FinishLaw : Prop :=
allB (fun x => allB (fun y => sameFinish x y))
.

Definition MiddleLaw : Prop :=
middle
.

Definition SingleLaw : Prop :=
allB (fun x => allB (fun y => allTime (fun t => uninformative x y t)))
.

Definition PairLaw : Prop :=
allTap (fun p => allTap (fun q =>
  iffP (pair p q) (either (both (early p) (late q)) (both (late p) (early q)))))
.

Definition FixedLaw : Prop :=
allTap (fun p => allTap (fun q => deny (both (sameInput p q) (pair p q))))
.

Definition AdaptiveLaw : Prop :=
adaptive
.

Definition TieLaw : Prop :=
tie
.

Definition digits := [0;1;2;3;4;5;6;7;8;9;10;11;12;13;14;15;16;17].
Definition hit i j k l :=
  let f:=fun a b => rc (trace i j k l a b T4) in
  negb (f false false) && f false true && f true false && negb (f true true).
Definition sweep :=
  flat_map (fun i => flat_map (fun j => flat_map (fun k =>
    map (fun l => rank i j k l) (filter (hit i j k) digits)) digits) digits) digits.
Lemma result : sweep = [first;second;third;fourth].
Proof. vm_compute. reflexivity. Qed.

Lemma receipt_matches a b c d : a<>c -> b<>d ->
  restore a b c d (xorb (c <? a) (d <? b)) = intact a b c d.
Proof.
  intros ac bd. unfold restore, sorted, intact.
  destruct (N.ltb_spec0 c a), (N.ltb_spec0 d b), (N.ltb_spec0 a c),
           (N.eqb_spec a c), (N.leb_spec0 b d), (N.leb_spec0 a c);
    try lia; cbn; try reflexivity; repeat f_equal; lia.
Qed.

Lemma tied a b c d : a=c \/ b=d ->
  restore a b c d false = intact a b c d.
Proof.
  intros [->| ->]; unfold restore, sorted, intact.
  - rewrite N.ltb_irrefl,N.eqb_refl,N.leb_refl. destruct (b <=? d); reflexivity.
  - rewrite N.leb_refl.
    destruct (N.ltb_spec0 a c),(N.eqb_spec a c),(N.leb_spec0 a c); try lia; reflexivity.
Qed.

Theorem rows_law : RowsLaw.
Proof.
  intro w. split.
  - intros ok x y.
    destruct x,y.
    + specialize (ok 2 3 1 1).
      change (option_map (restore 2 3 1 1) (execute w true true) = Some ((1,1),(2,3))) in ok.
      destruct (execute w true true) as [[|]|]; [discriminate|reflexivity|discriminate].
    + specialize (ok 2 1 1 3).
      change (option_map (restore 2 1 1 3) (execute w true false) = Some ((1,3),(2,1))) in ok.
      destruct (execute w true false) as [[|]|]; [reflexivity|discriminate|discriminate].
    + specialize (ok 1 3 2 1).
      change (option_map (restore 1 3 2 1) (execute w false true) = Some ((1,3),(2,1))) in ok.
      destruct (execute w false true) as [[|]|]; [reflexivity|discriminate|discriminate].
    + specialize (ok 1 1 2 3).
      change (option_map (restore 1 1 2 3) (execute w false false) = Some ((1,1),(2,3))) in ok.
      destruct (execute w false false) as [[|]|]; [discriminate|reflexivity|discriminate].
  - intros ok a b c d. unfold readRows.
    destruct ((a =? c) || (b =? d)) eqn:tie.
    + apply orb_true_iff in tie. rewrite !N.eqb_eq in tie. now rewrite tied.
    + apply orb_false_iff in tie. rewrite !N.eqb_neq in tie. destruct tie as [ac bd].
      rewrite ok. exact (f_equal Some (receipt_matches a b c d ac bd)).
Qed.

Lemma digit i : i<18 -> In i digits.
Proof.
  intro hi.
  assert (small : i=0 \/ i=1 \/ i=2 \/ i=3 \/ i=4 \/ i=5 \/ i=6 \/ i=7 \/ i=8 \/ i=9 \/
    i=10 \/ i=11 \/ i=12 \/ i=13 \/ i=14 \/ i=15 \/ i=16 \/ i=17) by lia.
  cbn. intuition congruence.
Qed.

Lemma find_word w : computes w -> In w sweep.
Proof.
  intros win.
  assert (limit : w < 104976).
  { specialize (win false false). unfold execute in win.
    destruct (N.ltb_spec0 w 104976); [assumption | discriminate]. }
  assert (ok : forall x y, rc (inspect w x y T4) = xorb x y).
  { intros x y. specialize (win x y). unfold execute in win.
    rewrite (proj2 (N.ltb_lt _ _) limit) in win. now injection win. }
  assert (base : 18<>0) by discriminate.
  pose proof (N.div_mod w 18 base) as t0.
  pose proof (N.div_mod (w/18) 18 base) as t1.
  pose proof (N.div_mod (w/18/18) 18 base) as t2.
  unfold sweep.
  apply in_flat_map. exists (w/18/18/18). split.
  - apply digit. apply N.Div0.div_lt_upper_bound, N.Div0.div_lt_upper_bound,
      N.Div0.div_lt_upper_bound. exact limit.
  - apply in_flat_map. exists (w/18/18 mod 18). split; [apply digit, N.mod_lt;assumption|].
    apply in_flat_map. exists (w/18 mod 18). split; [apply digit, N.mod_lt;assumption|].
    apply in_map_iff. exists (w mod 18). split.
    + unfold rank. rewrite (N.mul_comm 18 _) in t0.
      rewrite (N.mul_comm 18 _) in t1. rewrite (N.mul_comm 18 _) in t2.
      now rewrite <-t2,<-t1,<-t0.
    + apply filter_In. split; [apply digit, N.mod_lt;assumption|].
      change (negb (rc (inspect w false false T4)) && rc (inspect w false true T4) &&
              rc (inspect w true false T4) && negb (rc (inspect w true true T4)) = true).
      now rewrite !ok.
Qed.

Theorem winners_law : WinnersLaw.
Proof.
  intro w. split.
  - intro h. apply (proj1 (rows_law w)), find_word in h.
    rewrite result in h. unfold named. cbn in h. intuition congruence.
  - intro h. apply (proj2 (rows_law w)).
    destruct h as [-> | [-> | [-> | ->]]]; intros [|] [|]; reflexivity.
Qed.

Theorem four_law : FourLaw.
Proof.
  split.
  - intros [| | |] [| | |] same; vm_compute in same; congruence.
  - intro w. split.
    + intro h. apply (proj1 (winners_law w)) in h.
      destruct h as [-> | [-> | [-> | ->]]];
        [exists I|exists II|exists III|exists IV]; reflexivity.
    + intros [i <-]. apply (proj2 (winners_law _)).
      destruct i; unfold named; cbn; intuition.
Qed.

Theorem finish_law : FinishLaw.
Proof. intros [|] [|]; reflexivity. Qed.

Theorem middle_law : MiddleLaw.
Proof. split; reflexivity. Qed.

Theorem single_law : SingleLaw.
Proof.
  intros x y t. destruct t.
  - exists I,II. split; [discriminate|]. destruct x,y; reflexivity.
  - exists I,II. split; [discriminate|]. destruct x,y; reflexivity.
  - exists I,III. split; [discriminate|]. destruct x,y; reflexivity.
  - exists I,III. split; [discriminate|]. destruct x,y; reflexivity.
Qed.

Theorem tie_law : TieLaw.
Proof.
  intros w [a b].
  change (option_map (restore 1 3 2 1) (execute w false true) = Some ((1,3),(2,1))) in a.
  change (option_map (restore 1 3 1 1) (execute w false true) = Some ((1,1),(1,3))) in b.
  destruct (execute w false true) as [[|]|]; discriminate.
Qed.

Definition indices := [I;II;III;IV].
Definition allProbes :=
  flat_map (fun x => flat_map (fun y => flat_map (fun t =>
    map (probe x y t) [A;B;C]) [T1;T2;T3;T4]) [true;false]) [true;false].
Definition sameIndex i j :=
  match i,j with I,I | II,II | III,III | IV,IV => true | _,_ => false end.
Definition checkPair (f g : Index -> bool) :=
  forallb (fun i => forallb (fun j =>
    implb (Bool.eqb (f i) (f j) && Bool.eqb (g i) (g j)) (sameIndex i j)) indices) indices.
Definition earlyB p := match time p, which p with
  | T2,A | T2,B => negb (andb (left p) (right p)) | _,_ => false end.
Definition lateB p := match time p,which p with
  | T3,C => andb (left p) (right p) | _,_ => false end.
Definition answer p q :=
  (earlyB p && lateB q) || (lateB p && earlyB q).

Lemma all_indices i : In i indices.
Proof. destruct i; cbn; tauto. Qed.
Lemma all_probes p : In p allProbes.
Proof.
  destruct p as [x y t r]. apply in_flat_map. exists x. split; [destruct x; cbn; tauto|].
  apply in_flat_map. exists y. split; [destruct y; cbn; tauto|].
  apply in_flat_map. exists t. split; [destruct t; cbn; tauto|].
  apply in_map. destruct r; cbn; tauto.
Qed.
Lemma test_spec f g : checkPair f g = true <-> separates f g.
Proof.
  unfold checkPair. rewrite forallb_forall. split.
  - intros ok i j a b.
    specialize (ok i (all_indices i)).
    rewrite forallb_forall in ok. specialize (ok j (all_indices j)).
    rewrite a,b,!Bool.eqb_reflx in ok.
    change (sameIndex i j = true) in ok.
    destruct i,j; first [reflexivity | discriminate].
  - intros ok i _. apply forallb_forall. intros j _.
    destruct (Bool.eqb (f i) (f j) && Bool.eqb (g i) (g j)) eqn:e; [|reflexivity].
    apply andb_true_iff in e as [a b]. rewrite Bool.eqb_true_iff in a,b.
    rewrite (ok i j a b). destruct j; reflexivity.
Qed.

Lemma earlier p : earlyB p = true <-> early p.
Proof. destruct p as [x y t c]. destruct t,c; cbn [early earlyB time which]; intuition discriminate. Qed.
Lemma later p : lateB p = true <-> late p.
Proof. destruct p as [x y t c]. destruct t,c; cbn [late lateB time which]; intuition discriminate. Qed.

(* Cache the response of each tap on the four winners. *)
Definition answers p :=
  let a:=read p I in let b:=read p II in let c:=read p III in let d:=read p IV in
  fun i => match i with I=>a | II=>b | III=>c | IV=>d end.
Lemma response p i : answers p i = read p i.
Proof. destruct i; reflexivity. Qed.
Lemma table :
  forallb (fun p => forallb (fun q =>
    Bool.eqb (checkPair (answers p) (answers q)) (answer p q)) allProbes) allProbes = true.
Proof. vm_compute. reflexivity. Qed.

Theorem pair_law : PairLaw.
Proof.
  intros p q.
  pose proof table as ok. rewrite forallb_forall in ok. specialize (ok p (all_probes p)).
  rewrite forallb_forall in ok. specialize (ok q (all_probes q)).
  rewrite Bool.eqb_true_iff in ok.
  assert (sep : separates (answers p) (answers q) <-> pair p q).
  { unfold pair, separates. split; intros h i j; specialize (h i j);
      rewrite !response in *; assumption. }
  unfold iffP, either, both. rewrite <-sep, <-test_spec,ok.
  unfold answer. rewrite orb_true_iff, !andb_true_iff, !earlier, !later. reflexivity.
Qed.

Lemma opposite p q : early p -> late q -> ~sameInput p q.
Proof.
  intros a b [x y]. apply earlier in a. apply later in b.
  unfold earlyB in a. unfold lateB in b.
  rewrite x,y in a.
  destruct (time p),(which p),(time q),(which q);
    try discriminate; rewrite b in a; discriminate.
Qed.

Theorem fixed_law : FixedLaw.
Proof.
  intros p q [same ok]. destruct (proj1 (pair_law p q) ok) as [[a b]|[a b]].
  - exact (opposite _ _ a b same).
  - apply (opposite _ _ b a). destruct same as [u v]. split; symmetry; assumption.
Qed.

Theorem adaptive_law : AdaptiveLaw.
Proof. apply (proj1 (test_spec _ _)). vm_compute. reflexivity. Qed.
