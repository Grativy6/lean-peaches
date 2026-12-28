From Stdlib Require Import Arith Bool List PeanoNat Lia Permutation.
Import ListNotations.

Definition eqN (a b : nat) := a = b.
Definition ltN (a b : nat) := a < b.
Definition leN (a b : nat) := a <= b.
Definition iffP (a b : Prop) := a <-> b.
Definition implies (a b : Prop) := a -> b.
Definition both (a b : Prop) := a /\ b.
Definition either (a b : Prop) := a \/ b.
Definition negP (a : Prop) := ~a.
Definition allN (f : nat -> Prop) := forall i, f i.
Definition timesN (a b : nat) := a*b.
Definition nextN (a : nat) := S a.
Inductive Row := A | B | C.
Definition lo m i := match i with A=>1 | B=>m | C=>2*m end.
Definition hi m i := match i with A=>4*m | B=>3*m+1 | C=>2*m+1 end.
Definition indexOf m i x :=
 if x <? lo m i then x else if x <? hi m i then x-1 else x-2.
Definition out b d j := j<b \/ b+d<=j.
Definition sees m d i b x :=
 x<=4*m+1 /\ x<>lo m i /\ x<>hi m i /\ out b d (indexOf m i x).
Definition reads m d x := forall i j b c,b+d<=4*m -> c+d<=4*m ->
 (sees m d i b 1 <-> sees m d j c 1) ->
 (sees m d i b m <-> sees m d j c m) ->
 (sees m d i b (3*m+1) <-> sees m d j c (3*m+1)) ->
 (sees m d i b x <-> sees m d j c x) -> i=j.
Definition twelve := [1;16;49;64;1;64;16;16;49;49;32;2].
Definition ask i b x := (x<=?65) && negb (x=?lo 16 i) && negb (x=?hi 16 i) &&
 ((indexOf 16 i x <? b) || (b+17<=?indexOf 16 i x)).
Fixpoint errors (x y:list bool) :=
 match x,y with
 | a::u,b::v => (if Bool.eqb a b then 0 else 1) + errors u v
 | _,_=>0 end.
Definition corrects (qs:list nat) := exists decode:list bool->Row,
 forall i b v,b+17<=64 -> length v=length qs ->
 errors (map (ask i b) qs) v<=1 -> decode v=i.
Definition repeatMenu n (xs:list nat) := concat (repeat xs n).
Definition grouped qs := exists i j k,
 Permutation qs (repeatMenu i [1;16;49;64] ++ repeatMenu j [1;16;49;33] ++
                 repeatMenu k [64;49;16;32]).

Definition OptionsLaw : Prop :=
allN (fun m => allN (fun d => allN (fun x =>
  implies (leN 2 m) (implies (leN 1 d) (implies (leN d (timesN 4 m))
   (iffP (reads m d x) (both (ltN d (timesN 2 m))
    (either (eqN x (timesN 4 m))
     (both (eqN d (nextN m)) (eqN x (nextN (timesN 2 m))))))))))))
.

Definition ChangeLaw : Prop :=
allN (fun d => implies (leN 1 d) (implies (leN d 64)
 (iffP (reads 16 d 33) (eqN d 17))))
.

Definition CorrectLaw : Prop :=
corrects twelve
.

Definition GroupLaw : Prop :=
negP (grouped twelve)
.

Lemma second m d i b : 2<=m -> d<2*m ->
 (i=B <-> (~sees m d i b m /\ ~sees m d i b (3*m+1))).
Proof.
  intros l h. destruct i; unfold sees,indexOf,lo,hi,out;
    repeat match goal with |- context[Nat.ltb ?a ?b] => destruct (Nat.ltb_spec0 a b); try lia end;
    split;intro;first [reflexivity|discriminate|lia|exfalso;lia].
Qed.

Definition tie m d s t :=
 ~out t d 1 /\
 (out s d (m-1) <-> out t d m) /\
 (out s d (3*m) <-> out t d (3*m-1)).
Ltac step_view :=
 unfold sees,indexOf,lo,hi,out;
 repeat match goal with |- context[Nat.ltb ?a ?b] => destruct (Nat.ltb_spec0 a b); try lia end;
 lia.

Lemma sameThree m d s t : 2<=m ->
 ((sees m d A s 1 <-> sees m d C t 1) /\
  (sees m d A s m <-> sees m d C t m) /\
  (sees m d A s (3*m+1) <-> sees m d C t (3*m+1))
   <-> tie m d s t).
Proof.
  intro bound.
  assert (u0:sees m d A s 1<->False) by step_view.
  assert (u1:sees m d C t 1<->out t d 1) by step_view.
  assert (u2:sees m d A s m<->out s d (m-1)) by step_view.
  assert (u3:sees m d C t m<->out t d m) by step_view.
  assert (u4:sees m d A s (3*m+1)<->out s d (3*m)) by step_view.
  assert (u5:sees m d C t (3*m+1)<->out t d (3*m-1)) by step_view.
  rewrite u0,u1,u2,u3,u4,u5. unfold tie; tauto.
Qed.

Lemma distinguish m d x : 2<=m -> d<2*m ->
 reads m d x <-> (forall s t,s+d<=4*m -> t+d<=4*m -> tie m d s t ->
    ~(sees m d A s x <-> sees m d C t x)).
Proof.
  intros l h. split.
  - intros read s t ls lt p last. destruct (proj2 (sameThree m d s t l) p) as [a [b c]].
    pose proof (read _ _ _ _ ls lt a b c last);discriminate.
  - intros diff i j s t ls lt q v w last.
    assert (test:i=B<->j=B) by (rewrite (second m d i s l h), (second m d j t l h),v,w; reflexivity).
    destruct i,j; try reflexivity.
    all: try (assert (bad:=proj1 test eq_refl);discriminate).
    all: try (assert (bad:=proj2 test eq_refl);discriminate).
    + exfalso. apply (diff s t ls lt); [apply sameThree;auto|exact last].
    + exfalso. apply (diff t s lt ls);[apply sameThree;auto;tauto|tauto].
Qed.

Lemma small_cut m d x : 2<=m -> d<=4*m -> reads m d x -> d<2*m.
Proof.
  intros l cap job. destruct (Nat.lt_ge_cases d (2*m)) as [done|big];[assumption|].
  set (s:=Nat.min m (4*m-d)).
  assert (bounds:s<=m /\ 3*m<=s+d<=4*m) by (unfold s;lia).
  assert (agree:forall y,sees m d B s y <-> sees m d C s y).
  { intro y. unfold sees,indexOf,lo,hi,out.
    repeat match goal with |- context[Nat.ltb ?a ?b] => destruct (Nat.ltb_spec0 a b); try lia end.
    all:lia. }
  pose proof (job B C s s ltac:(lia) ltac:(lia) (agree _) (agree _) (agree _) (agree _)).
  discriminate.
Qed.

Ltac separateAt m d x :=
    unfold sees,indexOf,lo,hi,out in *;
    destruct (Nat.ltb_spec0 x 1), (Nat.ltb_spec0 x (4*m)),
             (Nat.ltb_spec0 x (2*m)), (Nat.ltb_spec0 x (2*m+1));lia.

Lemma chooseFourth m d x : 2<=m -> 1<=d -> d<2*m ->
  (forall s t,s+d<=4*m -> t+d<=4*m -> tie m d s t ->
    ~(sees m d A s x <-> sees m d C t x)) ->
  x=4*m \/ d=m+1 /\ x=2*m+1.
Proof.
  intros size pos small go.
  destruct (Nat.lt_trichotomy d m) as [early|[atM|late]].
  - left. destruct (Nat.eq_dec d 1) as [unit|two].
    + subst d.
      pose proof (go (2*m) 1 ltac:(lia) ltac:(lia) ltac:(unfold tie,out;lia)).
      pose proof (go (2*m-1) 1 ltac:(lia) ltac:(lia) ltac:(unfold tie,out;lia)).
      clear go. separateAt m 1 x.
    + pose proof (go 0 0 ltac:(lia) ltac:(lia) ltac:(unfold tie,out;lia)).
      pose proof (go (2*m+1-d) 0 ltac:(lia) ltac:(lia) ltac:(unfold tie,out;lia)).
      pose proof (go (2*m-d) 0 ltac:(lia) ltac:(lia) ltac:(unfold tie,out;lia)).
      clear go. separateAt m d x.
  - subst d. left.
    pose proof (go 0 1 ltac:(lia) ltac:(lia) ltac:(unfold tie,out;lia)).
    pose proof (go (m+1) 0 ltac:(lia) ltac:(lia) ltac:(unfold tie,out;lia)).
    pose proof (go 1 1 ltac:(lia) ltac:(lia) ltac:(unfold tie,out;lia)).
    clear go. separateAt m m x.
  - pose proof (go 0 1 ltac:(lia) ltac:(lia) ltac:(unfold tie,out;lia)).
    pose proof (go (m-1) 1 ltac:(lia) ltac:(lia) ltac:(unfold tie,out;lia)).
    clear go. separateAt m d x.
Qed.

Theorem options_law : OptionsLaw.
Proof.
  intros m d x l p u. unfold leN in *. unfold iffP,both,ltN,timesN,either,eqN,nextN.
  replace (S m) with (m+1) by lia. replace (S (2*m)) with (2*m+1) by lia.
  split.
  - intro success. pose proof (small_cut m d x l u success) as small.
    split;[exact small|]. apply chooseFourth;[assumption|assumption|assumption|].
    now apply (proj1 (distinguish m d x l small)).
  - intros [small choices]. apply (proj2 (distinguish m d x l small)).
    intros s t a b same.
    destruct choices as [->|[-> ->]]; unfold tie,out in same;step_view.
Qed.

Theorem change_law : ChangeLaw.
Proof.
  intros d pos hi. unfold iffP,eqN.
  rewrite (options_law 16 d 33 ltac:(unfold leN;lia) pos hi).
  unfold both,either,ltN,eqN,timesN,nextN. lia.
Qed.

Lemma triangle x y v : length x=length v -> length y=length v ->
 errors x y <= errors x v + errors y v.
Proof.
  revert y v. induction x as [|a x ih]; intros [|b y] [|c v] l h;
    cbn [length] in *; try discriminate; try (cbn;lia).
  specialize (ih y v ltac:(lia) ltac:(lia)). destruct a,b,c;cbn;lia.
Qed.

Definition cuts := seq 0 48.
Definition packets i := map (fun b=>map (ask i b) twelve) cuts.
Definition apart i j :=
 forallb (fun x=>forallb (fun y=>3<=?errors x y) (packets j)) (packets i).

Lemma distance i j : i<>j -> apart i j=true.
Proof.
  destruct i,j;intro diff;try contradiction;vm_compute;reflexivity.
Qed.

Definition can i v := existsb (fun x=>errors x v<=?1) (packets i).
Lemma tested i b v : b+17<=64 -> errors (map (ask i b) twelve) v<=1 -> can i v=true.
Proof.
  intros l h. apply existsb_exists. exists (map (ask i b) twelve). split.
  - apply in_map_iff. exists b. split; [reflexivity|apply in_seq;lia].
  - apply Nat.leb_le. assumption.
Qed.

Lemma unique v i j : length v=length twelve -> can i v=true -> can j v=true -> i=j.
Proof.
  intros len_ u w. unfold can in *.
  apply existsb_exists in u as [x [xi xu]].
  apply existsb_exists in w as [y [yj yw]].
  apply Nat.leb_le in xu,yw.
  assert (same: forall a q, In a (packets q) -> length a=length v).
  { intros a q member. apply in_map_iff in member as [b [<- _]]. now rewrite length_map. }
  pose proof (triangle x y v (same _ _ xi) (same _ _ yj)) as t.
  assert (deq:{i=j}+{i<>j}) by decide equality.
  destruct deq as [eq|bad]; [exact eq|].
  pose proof (distance _ _ bad) as d. unfold apart in d.
  rewrite forallb_forall in d. specialize (d _ xi). rewrite forallb_forall in d.
  specialize (d _ yj). apply Nat.leb_le in d. lia.
Qed.

Theorem correct_law : CorrectLaw.
Proof.
  exists (fun v=>if can A v then A else if can B v then B else C).
  intros i b v len_ lv near. pose proof (tested i b v len_ near) as h.
  destruct (can A v) eqn:pa; [exact (unique v A i lv pa h)|].
  destruct (can B v) eqn:pb; [exact (unique v B i lv pb h)|].
  destruct i; congruence.
Qed.

Lemma absent xs n : ~In 2 xs -> ~In 2 (repeatMenu n xs).
Proof.
  intro ok. induction n; [easy|].
  unfold repeatMenu in *. cbn [repeat concat]. rewrite in_app_iff. tauto.
Qed.

Theorem group_law : GroupLaw.
Proof.
  intros [i [j [k eq]]]. assert (mem:In 2 twelve) by (cbn;tauto).
  apply (Permutation_in _ eq) in mem. rewrite !in_app_iff in mem.
  destruct mem as [a|[b|c]]; eapply absent; [|exact a| |exact b| |exact c]; cbn;intuition congruence.
Qed.
