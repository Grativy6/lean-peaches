From Stdlib Require Import Arith PeanoNat Bool Lia List ZArith.
Import ListNotations.

Definition leN (a b : nat) := a <= b.
Definition implies (a b : Prop) := a -> b.
Definition both (a b : Prop) := a /\ b.
Definition negP (a : Prop) := ~a.
Definition allN (f : nat -> Prop) := forall i, f i.
(* Minimum population in units. The 2^20 histories ending in a change
   each have the same original weight. The quiet history stays fixed. *)
Record Model := counts {quiet:Z;perLast:Z;others:Z}.
Definition offered w := (1<=quiet w /\ 1<=perLast w /\ 0<=others w /\
  quiet w + 2^20 * perLast w + others w = 2^20+1)%Z.
Definition normalized w := (quiet w=1 /\ perLast w=1 /\ others w=0)%Z.
Definition anyModel (p:Model->Prop) := forall w,offered w -> p w.
Definition nonempty := exists w,offered w.
(* Word order is newest first. The change at gap 21 is implicit. *)
Definition Word:=list bool.
Definition Event:=(bool * Word)%type.
Definition legal (x:Event) := length (snd x)=19.
Definition prev (x:Event) := fst x :: snd x.
Definition ring21 (x:Event) := true :: prev x.
Definition mixed (x:Event) := In false (prev x).
Fixpoint words k : list Word :=
 match k with O=>[[]] | S t=>map (cons false) (words t) ++ map (cons true) (words t) end.
Definition tiled n (w:Word) := concat (repeat w n).
Definition event (w:Word) := (hd false (tl w),tl (tl w)).
Definition forbid period copies :=
 map (fun tail=>event (tiled copies (true::tail)))
   (filter (existsb negb) (words (period-1))).
Definition bad := forbid 3 7 ++ forbid 7 3.
Fixpoint dates (w:Word) : list nat :=
 match w with []=>[] | a::s=>if a then S (length s)::dates s else dates s end.
Definition view m w := (length (dates w),firstn m (dates w)).
Definition clock j (x:Event) :=
 if j<=?19 then view 1 (skipn (19-j) (snd x))
 else if j=?20 then view 1 (prev x) else view 1 (ring21 x).
Definition recorder k m (x:Event) :=
 if k=?20 then view m (prev x) else view m (ring21 x).
(* Equal multisets of observations are exhibited by a bijection on units. *)
Definition preserves (u:Event->Event) (read:Event->nat*list nat) :=
 exists f g:Event->Event,
  (forall x,legal x->legal (f x) /\ g (f x)=x /\ read (u x)=read (f x)) /\
  (forall x,legal x->legal (g x) /\ f (g x)=x).
Definition possibleAt w k m :=
 normalized w /\ exists u:Event->Event,
  (forall x,legal x->legal (u x) /\ ~In (u x) bad) /\
  (forall p:Word,length p=19 -> exists x,legal x /\ snd (u x)=p /\ mixed (u x)) /\
  (forall j,preserves u (clock j)) /\ preserves u (recorder k m).

Definition BaseLaw : Prop :=
both nonempty (anyModel normalized)
.

Definition EarlyLaw : Prop :=
anyModel (fun w => negP (possibleAt w 20 2))
.

Definition LateLaw : Prop :=
anyModel (fun w => allN (fun j => implies (leN 21 j)
  (both (possibleAt w j 2) (negP (possibleAt w j 3)))))
.

Theorem base_law : BaseLaw.
Proof.
  split.
  - exists (counts 1 1 0). unfold offered. cbn [quiet perLast others]. lia.
  - intros w h. unfold offered in h. unfold normalized. lia.
Qed.

(* For each repeating ending, rotate its oldest seven bits. Change
   the penultimate bit of that partner, too. *)
Definition shift (xs:Word) :=
 firstn 12 xs ++ skipn 13 xs ++ firstn 1 (skipn 12 xs).
Definition flip (x:Event) : Event := (negb (fst x),snd x).
Definition mate (x:Event) := (negb (fst x), shift (snd x)).
Definition pairs :=
 map (fun x=>(x,mate x)) bad ++ map (fun x=>(mate x,x)) bad.
Definition eqEvent (x y:Event) : {x=y}+{x<>y}.
Proof. decide equality; [apply list_eq_dec|];apply Bool.bool_dec. Defined.
Definition locate (x:Event) :=
 find (fun pair => if eqEvent x (fst pair) then true else false) pairs.
Definition other (x:Event) := match locate x with Some a=>snd a | None=>x end.
Definition issue (x:Event) := match locate x with Some _=>flip x | None=>x end.

Definition eqView (x y:nat * list nat) :=
 (fst x=?fst y) && (if list_eq_dec Nat.eq_dec (snd x) (snd y) then true else false).
Lemma same x y : eqView x y=true -> x=y.
Proof.
  unfold eqView. destruct x as [a b],y as [c d]. cbn [fst snd].
  rewrite andb_true_iff. intros [e h]. apply Nat.eqb_eq in e.
  destruct (list_eq_dec Nat.eq_dec b d); congruence.
Qed.

Definition check (x:Event) :=
 let y:=issue x in let z:=other x in
 (length (snd z)=?19) && (if eqEvent (other z) x then true else false) &&
 existsb negb (prev y) &&
 (if in_dec eqEvent y bad then false else true) &&
 eqView (view 1 (prev y)) (view 1 (prev z)) &&
 eqView (view 2 (ring21 y)) (view 2 (ring21 z)).

Lemma finite : length bad=66 /\ length pairs=132 /\
 forallb (fun p=>check (fst p)) pairs=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma inspect x : legal x ->
 legal (other x) /\ other (other x)=x /\
 (mixed x -> mixed (issue x)) /\ ~In (issue x) bad /\
 view 1 (prev (issue x))=view 1 (prev (other x)) /\
 view 2 (ring21 (issue x))=view 2 (ring21 (other x)).
Proof.
  intro v. destruct (locate x) as [pair|] eqn:e.
  - unfold locate in e. apply find_some in e as [mem h].
    destruct (eqEvent x (fst pair)) as [->|ne]; [|discriminate].
    pose proof (proj2 (proj2 finite)) as all.
    apply forallb_forall with (x:=pair) in all; [|assumption].
    set (z:=fst pair) in *. change (check z=true) in all.
    unfold check in all. cbv zeta in all. repeat rewrite andb_true_iff in all.
    destruct all as [[[[[le twice] m] ok] a] b].
    apply Nat.eqb_eq in le. apply same in a,b.
    split; [exact le|]. split; [destruct eqEvent; congruence|]. split.
    + intros _. apply existsb_exists in m as [[|] [inside eq]]; [discriminate|exact inside].
    + split;[destruct in_dec; congruence|now split].
  - assert (no: ~In x bad).
    { intro hit. unfold locate in e.
      pose proof (find_none _ _ e (x,mate x)
        ltac:(unfold pairs;apply in_or_app;left;apply in_map_iff;now exists x)) as no.
      cbn [fst] in no. destruct eqEvent;congruence. }
    unfold issue,other. rewrite e. rewrite e. repeat split; auto.
Qed.

Lemma fixed_past x : snd (issue x)=snd x.
Proof. unfold issue. destruct (locate x);reflexivity. Qed.

Lemma reorder read :
 (forall x,legal x -> read (issue x)=read (other x)) -> preserves issue read.
Proof.
  intro equal. exists other,other. split;intros x h;
    destruct (inspect _ h) as [live [inv rest]]; auto.
Qed.

Lemma smaller u v : view 2 u=view 2 v -> view 1 u=view 1 v.
Proof.
  intro eq. pose proof (f_equal (@fst nat (list nat)) eq) as e.
  pose proof (f_equal (fun p:nat*list nat=>firstn 1 (snd p)) eq) as h.
  unfold view in *. cbv beta iota in h. cbn [fst snd] in e,h. rewrite !firstn_firstn in h.
  cbn [Nat.min] in h. congruence.
Qed.

Lemma public j : preserves issue (clock j).
Proof.
  unfold clock. destruct (Nat.leb_spec0 j 19).
  - exists (fun x=>x),(fun x=>x). split; intros x h; repeat split; auto; now rewrite fixed_past.
  - apply reorder. intros x ok. destruct (inspect _ ok) as [_ [_ [_ [_ [before last]]]]].
    destruct (j=?20);[exact before|now apply smaller].
Qed.

Lemma late w j : normalized w -> 21<=j -> possibleAt w j 2.
Proof.
  intros n later. split; [assumption|]. exists issue. split.
  - intros x legal_. split; [unfold legal;rewrite fixed_past;assumption|].
    exact (proj1 (proj2 (proj2 (proj2 (inspect x legal_))))).
  - split.
    + intros p l. exists (false,p). split;[exact l|]. split; [apply fixed_past|].
      apply (proj1 (proj2 (proj2 (inspect (false,p) l)))). now left.
    + split;[apply public|]. apply reorder. intros x v. unfold recorder.
      destruct (Nat.eqb_spec j 20);[lia|].
      exact (proj2 (proj2 (proj2 (proj2 (proj2 (inspect x v)))))).
Qed.

Lemma below w : forall i, In i (dates w) -> i<=length w.
Proof.
  induction w as [|b xs ih];[easy|].
  destruct b;cbn [dates length];intros i e; [destruct e as [->|e]|];
   try specialize (ih _ e);lia.
Qed.

Lemma all_dates u v : length u=length v -> dates u=dates v -> u=v.
Proof.
  revert v. induction u as [|a u ih]; intros [|b v] l e;try discriminate;[reflexivity|].
  cbn [length] in l. destruct a,b; cbn [dates] in e.
  - injection e as _ h. f_equal. apply ih;[lia|assumption].
  - assert (In (S (length u)) (dates v)) by (rewrite <-e;now left).
    pose proof (below _ _ H). lia.
  - assert (In (S (length v)) (dates u)) by (rewrite e;now left).
    pose proof (below _ _ H). lia.
  - f_equal;apply ih;[lia|assumption].
Qed.

Lemma disclose m u v : length u=length v -> length (dates v)<=m ->
 view m u=view m v -> u=v.
Proof.
  intros l few same_. apply all_dates;[assumption|].
  pose proof (f_equal (@fst nat (list nat)) same_) as e.
  pose proof (f_equal (@snd nat (list nat)) same_) as h. unfold view in *. cbn [fst snd] in e,h.
  now rewrite !firstn_all2 in h by lia.
Qed.

Definition sparse := event (tiled 3 [true;false;false;false;false;false;false]).
Lemma sparse_case :
  legal sparse /\ In sparse bad /\ length (dates (prev sparse))=2 /\
  length (dates (ring21 sparse))=3.
Proof.
  split; [reflexivity|]. split; [|now split].
  apply in_or_app;right. apply in_map_iff. exists (repeat false 6).
  split; [reflexivity|]. apply filter_In. split; [|reflexivity].
  assert (zero:forall n, In (repeat false n) (words n)).
  { induction n;[now left|]. cbn [repeat words]. apply in_or_app;left. now apply in_map. }
  apply zero.
Qed.

Lemma rules_out w j m :
 (forall y,legal y -> recorder j m y=recorder j m sparse -> y=sparse) ->
 ~possibleAt w j m.
Proof.
  intros exposed [_ [u [ok [_ [_ [f [g [forward reverse]]]]]]]].
  destruct (reverse sparse (proj1 sparse_case)) as [valid_ eq].
  destruct (forward _ valid_) as [_ [_ rec]].
  destruct (ok _ valid_) as [legal_ free].
  rewrite eq in rec. rewrite (exposed _ legal_ rec) in free. exact (free (proj1 (proj2 sparse_case))).
Qed.

Lemma prev_inj x y : prev x = prev y -> x=y.
Proof. destruct x,y;unfold prev;cbn;congruence. Qed.

Theorem early_law : EarlyLaw.
Proof.
  intros w p. apply rules_out. intros y ly rec.
  apply prev_inj. apply (disclose 2); [|rewrite (proj1 (proj2 (proj2 sparse_case)));lia|exact rec].
  pose proof (proj1 sparse_case) as ls. unfold prev;cbn [length]. now rewrite ly,ls.
Qed.

Theorem late_law : LateLaw.
Proof.
  intros w p j l. unfold leN in l. split.
  - apply late;[exact (proj2 base_law w p)|assumption].
  - apply rules_out. intros y ly rec.
    unfold recorder in rec. destruct (Nat.eqb_spec j 20);[lia|].
    assert (e:ring21 y=ring21 sparse).
    { apply (disclose 3); [|rewrite (proj2 (proj2 (proj2 sparse_case)));lia|exact rec].
      pose proof (proj1 sparse_case) as ls. unfold ring21, prev;cbn [length]. now rewrite ly,ls. }
    apply prev_inj. exact (f_equal (@tl bool) e).
Qed.
