(* One bit for every query time.  Equal records must give equal schedules. *)
From Stdlib Require Import PeanoNat Arith Lia List Bool.
Require Import LiveStart.
Import ListNotations.
Open Scope nat_scope.
Local Opaque warning.

Definition live i := i<15.
Definition group := seq 0 15.
Definition flag i := i <? 15.
Definition private := nat -> bool.
Definition reads {X:Type} (obs:nat->X) (note:private) :=
  exists read:bool->X->nat->Prop, forall i t,read (note i) (obs i) t <-> bell i t.
Lemma decides {X} (obs:nat->X) (note:private) :
    reads obs note <-> forall i j,note i=note j -> obs i=obs j -> copy i j.
Proof.
  split.
  - intros [read ok] i j a b t;now rewrite <-!ok,a,b.
  - intros ok. exists (fun c v t=>exists i,note i=c /\ obs i=v /\ bell i t).
    intros i t;split;[intros [j [a [b h]]];exact (proj1 (ok j i a b t) h)|].
    intro h;exists i;exact (conj eq_refl (conj eq_refl h)).
Qed.

Lemma quiet (only:single) i j (far:15<=i) (past:15<=j) : copy i j.
Proof. intro t;unfold bell;unfold single in only;rewrite !only;lia. Qed.
Lemma separate i j (a:live i) (b:live j) (h:copy i j) : i=j.
Proof.
  unfold live in *. destruct (Nat.lt_trichotomy i j) as [lt|[e|lt]];[|assumption|];exfalso.
  - exact (leave i j 29 lt ltac:(lia) middle h).
  - apply (leave j i 29 lt ltac:(lia) middle). intro t;symmetry;apply h.
Qed.
Definition clean (xs:list nat) := NoDup xs /\ incl xs group.
Definition splits {X} (f:nat->X) (xs:list nat) :=
  forall i j,In i xs -> In j xs -> f i=f j -> i=j.
Lemma member i : In i group <-> live i.
Proof. unfold group,live. rewrite in_seq;lia. Qed.
Lemma whole : clean group.
Proof. split;[apply seq_NoDup|apply incl_refl]. Qed.

Definition last {X} (obs:nat->X) := exists note, reads obs note.
Lemma test {X} (obs:nat->X) (period:forall i j,phase i=phase j -> obs i=obs j) :
   last obs <-> single /\ splits obs group.
Proof.
  split.
  - intros [note h]. pose proof (proj1 (decides obs note) h) as ok. split.
    + apply (unique note). intros i j a e. apply ok;auto.
    + intros i j a b same. apply member in a,b.
      assert (e:obs j=obs (j+16)) by (apply period;unfold phase;now rewrite period16).
      destruct (two_bits (note i) (note j) (note (j+16))) as [u|[u|u]].
      * exact (separate i j a b (ok i j u same)).
      * exfalso. unfold live in a,b. exact (leave i (j+16) 29 ltac:(lia) ltac:(lia)
          middle (ok i (j+16) u (eq_trans same e))).
      * exfalso. unfold live in b. exact (leave j (j+16) 29 ltac:(lia) ltac:(lia)
          middle (ok j (j+16) u e)).
  - intros [only good]. exists flag. apply (proj2 (decides obs flag)). intros i j same e.
    unfold flag in same. destruct (Nat.ltb_spec i 15),(Nat.ltb_spec j 15);try discriminate.
    + assert (i=j) by (apply good;[apply member|apply member|];assumption).
      subst;intro t;reflexivity.
    + now apply quiet.
Qed.

(* An exact-depth tree allows arbitrary repeats and wasted queries. *)
Inductive plan : nat -> Type :=
| stop : plan 0
| ask : forall {d},nat->plan d->plan d->plan (S d).
Fixpoint walk {d} (p:plan d) i : list bool :=
  match p with
  | stop => []
  | ask t l r => if pulse i t then true :: walk l i else false :: walk r i
  end.
Lemma echo {d} (p:plan d) i j (same:phase i=phase j) : walk p i=walk p j.
Proof.
  induction p;[reflexivity|]. cbn [walk];rewrite (line _ _ same),IHp1,IHp2;reflexivity.
Qed.
Definition adaptive d := exists p:plan d,last (walk p).
Definition keeps (note:private) d :=
  exists p:bool -> plan d, reads (fun i=>walk (p (note i)) i) note.
Definition early d := exists note,keeps note d.
Definition clear d := keeps flag d.
Definition route k i := phase i <? k.
Definition ticket k i := if flag i then route k i else negb (route k i).
Definition cut k d := keeps (ticket k) d.

Lemma sizes {A} (p:A->bool) xs :
  length (filter p xs)+length (filter (fun i=> negb (p i)) xs)=length xs.
Proof. induction xs;[reflexivity|];cbn [filter];destruct (p a);cbn;lia. Qed.
Lemma sub p xs : clean xs -> clean (filter p xs).
Proof.
  intros [nd incl];split;[now apply NoDup_filter|].
  intros i h;apply filter_In in h;exact (incl i (proj1 h)).
Qed.
Definition bright t i := pulse i t.
Lemma low t xs (valid:clean xs) : length (filter (bright t) xs)<=2.
Proof.
  assert (tab:forall t,t<16 -> (length (filter (bright t) group)<=?2)=true)
    by (apply (check16 (fun t=>length (filter (bright t) group)<=?2));vm_compute;reflexivity).
  apply Nat.le_trans with (length (filter (bright (phase t)) group)).
  - apply NoDup_incl_length;[exact (proj1 (sub _ _ valid))|].
    intros i h;apply filter_In in h;apply filter_In;split;[now apply (proj2 valid)|].
    unfold bright;rewrite <-shift. exact (proj2 h).
  - apply Nat.leb_le,tab. unfold phase;apply Nat.mod_upper_bound;lia.
Qed.

Lemma at_most_one {X} (f:nat->X) xs (d:NoDup xs) (inj:splits f xs)
    (constant:forall i j,f i=f j) : length xs<=1.
Proof.
  destruct xs as [|i [|j xs]];try (simpl;lia). exfalso.
  pose proof (inj i j ltac:(simpl;auto) ltac:(simpl;auto) (constant i j)).
  subst;inversion d;subst;auto with datatypes.
Qed.

Theorem capacity d (p:plan d) xs (v:clean xs) (inj:splits (walk p) xs) :
   length xs<=Nat.max 1 (2*d).
Proof.
  revert xs v inj. induction p as [|d t y hy n hn];intros xs v inj.
  - exact (at_most_one _ _ (proj1 v) inj (fun _ _ => eq_refl)).
  - set (P:=bright t). specialize (hy _ (sub P _ v)).
    specialize (hn _ (sub (fun i=>negb (P i)) _ v)).
    assert (a:splits (walk y) (filter P xs)).
    { intros i j x z e;apply filter_In in x,z. apply inj;try tauto.
      cbn [walk]. unfold P,bright in x,z;now rewrite (proj2 x),(proj2 z),e. }
    assert (b:splits (walk n) (filter (fun i=>negb (P i)) xs)).
    { intros i j x z e;apply filter_In in x,z. apply inj;try tauto.
      destruct x as [_ x],z as [_ z];apply Bool.negb_true_iff in x,z.
      cbn [walk];unfold P,bright in x,z;now rewrite x,z,e. }
    specialize (hy a);specialize (hn b). pose proof (sizes P xs).
    pose proof (low t xs v) as small. fold P in small. lia.
Qed.

Lemma correct note d (p:bool->plan d)
    (ok:reads (fun i=>walk (p (note i)) i) note) c i j
    (a:note i=c) (b:note j=c) (e:walk (p c) i=walk (p c) j) : copy i j.
Proof.
  apply (proj1 (decides _ _) ok);now rewrite a,b.
Qed.
Theorem requires note d (good:keeps note d) : single.
Proof.
  destruct good as [p ok]. apply (unique note);intros i j a e.
  exact (correct _ _ _ ok (note j) i j a eq_refl (echo _ i j e)).
Qed.

Lemma guarded note d (p:bool->plan d)
    (ok:reads (fun i=>walk (p (note i)) i) note) c i j (a:live i) (b:live j)
    (mark:note i=c) (e:walk (p c) i=walk (p c) j) : i=j.
Proof.
  assert (diff:note j<>note (j+16)).
  { intro h;unfold live in b.
    refine (leave j (j+16) 29 ltac:(lia) ltac:(lia) middle
      (correct _ _ _ ok _ j (j+16) h eq_refl _)).
    apply echo. unfold phase;now rewrite period16. }
  destruct (Bool.bool_dec (note j) c) as [h|m].
  - exact (separate _ _ a b (correct _ _ _ ok c i j mark h e)).
  - exfalso. unfold live in a,b.
    assert (h:note (j+16)=c) by (destruct (two_bits (note j) (note (j+16)) c);tauto).
    refine (leave i (j+16) 29 ltac:(lia) ltac:(lia) middle
      (correct _ _ _ ok c i (j+16) mark h _)).
    rewrite e;apply echo;unfold phase;now rewrite period16.
Qed.

Lemma one_more xs (valid:clean xs) (short:length xs<15) :
    exists j,In j group /\ ~ In j xs.
Proof.
  assert (find:forall ys,incl ys xs \/ exists j, In j ys /\ ~ In j xs).
  { induction ys as [|j ys ih].
    - left;intros i g;inversion g.
    - destruct ih as [all|[i [a b]]].
      + destruct (in_dec Nat.eq_dec j xs) as [here|absent].
        * left;intros i [<-|e];auto.
        * right;exists j;simpl;tauto.
      + right;exists i;simpl;tauto. }
  destruct (find group) as [all|miss];[|exact miss].
  pose proof (NoDup_incl_length (proj1 whole) all). change (15<=length xs) in H;lia.
Qed.

(* Every phase has a representative at each tree. When there is a
   missing live phase, at least one more record must fit. *)
Theorem budget note d (good:keeps note d) c xs (valid:clean xs)
   (picked:forall i,In i xs -> note i=c) : length xs < Nat.max 1 (2*d).
Proof.
  destruct good as [p ok].
  assert (g:forall i j,In i xs -> In j group -> walk (p c) i=walk (p c) j -> i=j).
  { intros i j x y. apply (guarded _ _ p ok);[apply member;exact (proj2 valid _ x)|
      now apply member|now apply picked]. }
  assert (inj:splits (walk (p c)) xs) by
    (intros i j x y;exact (g _ _ x (proj2 valid _ y))).
  pose proof (capacity _ _ _ valid inj).
  pose proof (NoDup_incl_length (proj1 valid) (proj2 valid)) as size.
  change (length xs<=15) in size.
  destruct (Nat.lt_ge_cases (length xs) 15) as [small|full];[|lia].
  destruct (one_more xs valid small) as [j [hit miss]].
  assert (more:clean (j::xs)).
  { split;[constructor;[exact miss|exact (proj1 valid)]|].
    intros i [<-|x];[assumption|exact (proj2 valid _ x)]. }
  assert (extended:splits (walk (p c)) (j::xs)).
  { intros a b [<-|x] [<-|y] e;[reflexivity|symmetry;apply g;auto|apply g;auto|apply inj;auto]. }
  pose proof (capacity _ _ _ more extended). cbn [length] in *;lia.
Qed.

Theorem early_min d (good:early d) : 5<=d.
Proof.
  destruct good as [f h].
  pose proof (budget f d h true _ (sub f _ whole)
    (fun i x=>proj2 (proj1 (filter_In f i group) x))).
  pose proof (budget f d h false _ (sub (fun i=>negb (f i)) _ whole)
    (fun i x=>proj1 (Bool.negb_true_iff _) (proj2 (proj1 (filter_In _ _ _) x)))).
  pose proof (sizes f group). change (length group) with 15 in *;lia.
Qed.
Lemma live_note k i (a:live i) : ticket k i=(i <? k).
Proof.
  assert (x:flag i=true) by (apply Nat.ltb_lt;assumption).
  unfold ticket,route,phase. rewrite x,(Nat.mod_small i 16) by (unfold live in *;lia);reflexivity.
Qed.
Theorem cut_min k d (valid:k<=15) (good:cut k d) : k<2*d /\ 15-k<2*d.
Proof.
  pose proof (early_min d (ex_intro _ (ticket k) good)).
  assert (block:forall x y,x+y<=15 -> clean (seq x y)).
  { intros x y a. split;[apply seq_NoDup|]. intros i h;apply member.
    unfold live;apply in_seq in h;lia. }
  pose proof (budget _ d good true _ (block 0 k ltac:(lia))) as l.
  pose proof (budget _ d good false _ (block k (15-k) ltac:(lia))) as r.
  rewrite length_seq in l,r. apply and_ind with (A:=k<Nat.max 1 (2*d))
    (B:=15-k<Nat.max 1 (2*d));[lia|].
  split;[apply l|apply r];intros i h;apply in_seq in h;
    rewrite live_note by (unfold live;lia);[apply Nat.ltb_lt|apply Nat.ltb_ge];lia.
Qed.
