From Stdlib Require Import List Bool Arith Lia.
Import ListNotations.

Definition leN (a b : nat) := a <= b.
Definition implies (a b : Prop) := a -> b.
Definition both (a b : Prop) := a /\ b.
Definition negP (a : Prop) := ~a.
Definition allN (f : nat -> Prop) := forall i, f i.
Definition track := list bool.
Definition tracks (p:track->Prop) := forall l,p l.
Definition len (l:track) := length l.
Definition move (l:track) i a j := i<=j /\ j<=i+6 /\ nth_error l j=Some a.
Fixpoint feasible (l:track) i (xs:track) : Prop :=
 match xs with []=>True | a::ys=> exists j, move l i a j /\ feasible l j ys end.
Definition rule := track -> nat -> bool -> nat.
Fixpoint follows (l:track) (r:rule) (prior:track) i (xs:track) : Prop :=
 match xs with
 | []=>True
 | a::ys=>move l i a (r prior i a) /\ follows l r (prior++[a]) (r prior i a) ys
 end.
Definition assisted (l:track) (A:Type) := exists plan:A->rule,
 forall xs, feasible l 0 xs -> exists u,follows l (plan u) [] 0 xs.
Definition guided (l:track) := assisted l bool.
Definition unaided (l:track) := assisted l unit.
Definition foresight (l:track) (d:nat) :=
 exists pick:bool->track->nat->nat, forall a xs, feasible l 0 (a::xs) ->
 let j:=pick a (firstn d xs) (length xs) in move l 0 a j /\ feasible l j xs.
Definition rail := [false;true;false;false;false;false;false;false;false;
                    false;false;false;false;false;true;false;true].

Definition HelpLaw : Prop :=
tracks (fun l => implies (leN (len l) 17) (guided l))
.

Definition NoLaw : Prop :=
negP (unaided rail)
.

Definition FarLaw : Prop :=
allN (fun d => negP (foresight rail d))
.

Definition ContrastLaw : Prop :=
both (guided rail) (allN (fun d => negP (foresight rail d)))
.

Lemma valid l j a : nth_error l j=Some a -> j<length (l:track).
Proof. intros e. apply nth_error_Some. congruence. Qed.

Lemma stay l i a : nth_error l i=Some a -> move l i a i.
Proof. unfold move; intros; repeat split; auto; lia. Qed.

Lemma final l i j a : length l<=j+1 -> nth_error l i=Some a -> nth_error l j=Some a ->
 forall xs, feasible l j xs -> feasible l i xs.
Proof.
  intros len_ here there xs. induction xs as [|c xs ih]; [easy|].
  intros [k [[kj [_ read]] ok]]. pose proof (valid _ _ _ read).
  replace k with j in * by lia. replace c with a in * by congruence.
  exists i. split; [apply stay;assumption|auto].
Qed.

Lemma lastTwo l i j t a : length l<=j+2 ->
 nth_error l i=Some a -> nth_error l j=Some a -> move l i (negb a) t ->
 forall xs, feasible l j xs -> feasible l i xs.
Proof.
  intros len_ here there change xs. revert j len_ there.
  induction xs as [|b xs ih]; intros j len_ there; [easy|].
  intros [k [step ok]]. destruct step as [kj [_ read]].
  destruct (Bool.bool_dec b a) as [->|diff].
  - exists i. split; [now apply stay|]. exact (ih k ltac:(lia) read ok).
  - assert (j<>k) by congruence.
    replace b with (negb a) in * by (destruct a,b; easy).
    exists t. split; [exact change|].
    exact (final l t k _ ltac:(lia) (proj2 (proj2 change)) read xs ok).
Qed.

Lemma relay l t u k a : move l t a u -> u<=k -> nth_error l k=Some (negb a) ->
 k<=t+12 -> exists v w, move l t a v /\ move l v (negb a) w /\ w<=k.
Proof.
  intros first le hit close. pose proof (valid _ _ _ hit).
  destruct first as [lo [hi seen]].
  set (m:=Nat.min (t+6) k).
  assert (bounds : u<=m /\ m<=k /\ m<=t+6 /\ k<=m+6) by (unfold m; lia).
  destruct (nth_error l m) as [b|] eqn:eq.
  - destruct (Bool.bool_dec b a) as [->|ne].
    + exists m,k. unfold move. repeat split;auto;lia.
    + replace b with (negb a) in eq by (destruct a,b;easy).
      exists u,m. unfold move. repeat split;auto;lia.
  - apply nth_error_None in eq. lia.
Qed.

(* If an earlier copy can switch away and back before a later copy, it
   covers that copy on tracks with at most 16 remaining levels. *)
Lemma twoChanges l i j t u a : length l<=i+16 -> nth_error l i=Some a ->
 move l i (negb a) t -> move l t a u -> u<=j -> nth_error l j=Some a ->
 forall xs, feasible l j xs -> feasible l i xs.
Proof.
  intros size here first second le there xs. revert i j t u a size here first second le there.
  induction xs as [|b xs ih]; intros i j t u a size here first second le there; [easy|].
  intros [k [[jk [bound read]] ok]].
  destruct (Bool.bool_dec b a) as [->|ne].
  - exists i. split; [now apply stay|].
    exact (ih _ k t u a size here first second ltac:(lia) read ok).
  - replace b with (negb a) in * by (destruct a,b;easy).
    exists t. split; [exact first|].
    pose proof (proj2 (proj2 first)) as seen.
    assert (it:i<t).
    { destruct first as [it _]. assert (i<>t) by (destruct a;cbn in *;congruence). lia. }
    destruct (Nat.le_gt_cases k (t+12)) as [close|far].
    + destruct (relay l t u k _ second ltac:(lia) read close) as [v [w [tv [vw wk]]]].
      apply (ih t k v w (negb a) ltac:(lia) seen); try assumption.
      now rewrite negb_involutive.
    + apply (lastTwo l t k u (negb a) ltac:(lia) seen read); [now rewrite negb_involutive|exact ok].
Qed.

Lemma block l j i a : j<=i ->
 (forall k, j<=k -> k<=i -> nth_error l k=Some a) ->
 forall xs, feasible l j xs -> feasible l i xs.
Proof.
  intros lo same xs. revert j lo same.
  induction xs as [|b xs ih]; intros j lo same; [easy|].
  intros [k [[jk [hi eq]] ok]].
  destruct (Nat.le_gt_cases k i) as [ki|ki].
  - pose proof (same k jk ki). replace b with a in * by congruence.
    exists i. split; [apply stay;apply same;lia|].
    apply (ih k ki); [intros;apply same;lia|assumption].
  - exists k. unfold move. repeat split;auto;lia.
Qed.

Definition matches (l:track) a i :=
 match nth_error l i with Some b=> Bool.eqb a b | None=>false end.
Lemma yes l a i : matches l a i=true <-> nth_error l i=Some a.
Proof. unfold matches. destruct (nth_error l i) as [[]|]; destruct a; cbn; intuition congruence. Qed.

Fixpoint firstHit (l:track) a lo fuel :=
 match fuel with
 | 0 => lo
 | S d => if matches l a lo then lo else firstHit l a (S lo) d
 end.
Fixpoint slide (l:track) a i fuel :=
 match fuel with
 | 0 => i
 | S d => if matches l a (S i) then slide l a (S i) d else i
 end.
Definition select l a b h :=
 let q:=firstHit l a b (h-b) in slide l a q (h-q).
Lemma first l a i n j : i<=j<=i+n -> nth_error l j=Some a ->
 i<=firstHit l a i n<=j /\ nth_error l (firstHit l a i n)=Some a.
Proof.
  revert i. induction n; intros i box read; cbn [firstHit].
  - replace i with j by lia. auto.
  - destruct (matches l a i) eqn:m.
    + apply yes in m. split; [lia|assumption].
    + assert (i<>j) by (intro e;subst i; apply yes in read; congruence).
      specialize (IHn (S i) ltac:(lia) read). split; [lia|tauto].
Qed.
Lemma stretch l a i n : nth_error l i=Some a ->
 let p:=slide l a i n in
 i<=p<=i+n /\ (forall j, i<=j<=p -> nth_error l j=Some a) /\
 (p=i+n \/ nth_error l (S p)<>Some a).
Proof.
  revert i. induction n; intros i hit; cbn [slide].
  - split; [lia|]. split; [intros;replace j with i by lia;assumption|left;lia].
  - destruct (matches l a (S i)) eqn:m.
    + apply yes in m. specialize (IHn (S i) m). cbv zeta in IHn.
      destruct IHn as [range [run stop]].
      split; [lia|]. split.
      * intros j inside. destruct (Nat.eq_dec j i); [subst;assumption|apply run;lia].
      * destruct stop; [left;lia|right;assumption].
    + split; [lia|]. split.
      * intros j h. replace j with i by lia. assumption.
      * right. intro e. apply yes in e. congruence.
Qed.

Lemma pick l i j b a : length l<=17 -> 1<=b -> i<=b -> b<=j -> move l i a j ->
 let p:=select l a b (i+6) in
 1<=p /\ move l i a p /\ forall xs, feasible l j xs -> feasible l p xs.
Proof.
  intros lim pos low bound [valid_ [hi hit]].
  pose proof (first l a b (i+6-b) j ltac:(lia) hit) as [[bq qj] qhit].
  set (q:=firstHit l a b (i+6-b)) in *.
  pose proof (stretch l a q (i+6-q) qhit) as h.
  unfold select. cbv zeta in *. fold q. set (p:=slide l a q (i+6-q)) in *.
  destruct h as [r [run stop]]. pose proof (run p ltac:(lia)) as phit.
  split; [lia|]. split; [unfold move; repeat split;auto;lia|].
  destruct (Nat.le_gt_cases j p) as [le|gt].
  - apply (block l j p a le). intros;apply run;lia.
  - assert (ne:nth_error l (S p) <> Some a) by (destruct stop; [lia|assumption]).
    assert (other:nth_error l (S p)=Some (negb a)).
    { pose proof (valid _ _ _ hit).
      destruct (nth_error l (S p)) as [[]|] eqn:e.
      - destruct a;cbn;congruence.
      - destruct a;cbn;congruence.
      - apply nth_error_None in e. lia. }
    apply (twoChanges l p j (S p) j a ltac:(lia) phit);unfold move;repeat split;auto;lia.
Qed.

(* The sender names the writer once. Both writers use the same rule away
   from zero and observe no future letters. *)
Definition pen (l:track) (go:bool) : rule := fun _ i a =>
 match i with
 | 0 => if (negb go) && (matches l a 0) then 0 else select l a 1 6
 | S k => select l a (S k) (S k+6)
 end.
Lemma after l : length l<=17 -> forall xs go i prior,
  1<=i -> feasible l i xs -> follows l (pen l go) prior i xs.
Proof.
  intros size xs. induction xs as [|a xs ih]; intros go i prior pos can; [easy|].
  destruct can as [j [m rest]]. pose proof (proj1 m) as ij.
  destruct (pick l i j i a size pos (Nat.le_refl i) ij m) as [p [step cover]].
  destruct i; [lia|]. cbn [follows pen]. split; [exact step|].
  apply ih; [exact p|now apply cover].
Qed.

Definition early l (xs:track) :=
 match xs with
 | [] => False
 | a::ys => nth_error l 0=Some a /\ exists j, 1<=j /\ move l 0 a j /\ feasible l j ys
 end.

Lemma beginAway l a xs : length l<=17 -> forall go prior,
 (negb go && matches l a 0)=false -> forall j, 1<=j -> move l 0 a j ->
 feasible l j xs -> follows l (pen l go) prior 0 (a::xs).
Proof.
  intros size go prior flag j pos m tail.
  destruct (pick l 0 j 1 a size ltac:(lia) ltac:(lia) pos m) as [p [step cover]].
  cbn [follows pen]. rewrite flag. split; [exact step|].
  apply after; [assumption|exact p|now apply cover].
Qed.

Lemma waitOrGo l : length l<=17 -> forall xs prior, feasible l 0 xs ->
  follows l (pen l false) prior 0 xs \/ early l xs.
Proof.
  intros size xs. induction xs as [|a xs ih]; intros prior live; [left;exact I|].
  destruct live as [[|j] [m tail]].
  - pose proof (proj2 (proj2 m)) as eq.
    destruct (ih (prior++[a]) tail) as [slow|jump].
    + left. cbn [follows pen]. apply yes in eq. rewrite eq. now split.
    + destruct xs as [|b rest]; [contradiction|].
      destruct jump as [eq' [k [pos [step ok]]]].
      replace b with a in * by congruence.
      right. split; [assumption|]. exists k. repeat split; try apply step; auto.
      exists k. split; [apply stay;exact (proj2 (proj2 step))|assumption].
  - destruct (matches l a 0) eqn:eq.
    + right. split; [now apply yes|]. exists (S j). auto with arith.
    + left. exact (beginAway l a xs size false prior eq (S j) ltac:(lia) m tail).
Qed.

Theorem help_law : HelpLaw.
Proof.
  intros l size. exists (pen l). intros xs live.
  destruct (waitOrGo l size xs [] live) as [ok|jump].
  - exists false. exact ok.
  - exists true. destruct xs as [|a xs]; [contradiction|].
    destruct jump as [_ [j [pos [m tail]]]].
    exact (beginAway l a xs size true [] eq_refl j pos m tail).
Qed.

Definition quick := [false;true;true;true;true].
Definition slow := [false;false;true;false;true].
Definition tail d rest := false::true::(repeat true d ++ rest).

Lemma wait d i xs : nth_error rail i=Some true -> feasible rail i xs ->
 feasible rail i (repeat true d ++ xs).
Proof.
  intros e f. induction d; [assumption|].
  exists i. split; [apply stay;assumption|assumption].
Qed.

Lemma closePath d : feasible rail 0 (false::tail d slow).
Proof.
  exists 0. split; [apply stay;reflexivity|]. exists 0. split; [apply stay;reflexivity|].
  exists 1. split; [unfold move;repeat split;try lia;reflexivity|]. apply wait; [reflexivity|].
  exists 7. split; [unfold move;repeat split;try lia;reflexivity|].
  exists 13. split; [unfold move;repeat split;try lia;reflexivity|].
  exists 14. split; [unfold move;repeat split;try lia;reflexivity|].
  exists 15. split; [unfold move;repeat split;try lia;reflexivity|].
  exists 16. split; [unfold move;repeat split;try lia;reflexivity|exact I].
Qed.

Lemma farPath d : feasible rail 0 (false::tail d quick).
Proof.
  exists 6. split; [unfold move;repeat split;try lia;reflexivity|].
  exists 12. split; [unfold move;repeat split;try lia;reflexivity|].
  exists 14. split; [unfold move;repeat split;try lia;reflexivity|]. apply wait; [reflexivity|].
  exists 15. split; [unfold move;repeat split;try lia;reflexivity|].
  exists 16. split; [unfold move;repeat split;try lia;reflexivity|].
  do 3 (exists 16;split;[apply stay;reflexivity|]). exact I.
Qed.

Lemma ones j : nth_error rail j=Some true -> j=1 \/ j=14 \/ j=16.
Proof.
  intro e. do 17 (destruct j as [|j]; [first [discriminate|left;reflexivity|right;left;reflexivity|right;right;reflexivity]|]).
  destruct j; discriminate.
Qed.
Lemma zeros j : nth_error rail j=Some false -> j<16 /\ j<>1 /\ j<>14.
Proof.
  intro e. pose proof (valid _ _ _ e) as bound. change (j<17) in bound.
  assert (j<>16) by (intros ->;discriminate).
  assert (j<>14) by (intros ->;discriminate).
  assert (j<>1) by (intros ->;discriminate). lia.
Qed.

Lemma quickBound d j : feasible rail j (tail d quick) -> 2<=j.
Proof.
  intros [i [[a [b c]] [k [[e [f g]] u]]]].
  destruct (Nat.le_gt_cases 2 j); [assumption|].
  assert (k=1) by (pose proof (ones _ g);lia). subst k. exfalso.
  clear a b c e f g i j H. induction d.
  - destruct u as [i [[a [b c]] [j [[e [f g]] rest]]]].
    pose proof (zeros _ c). pose proof (ones _ g). lia.
  - destruct u as [i [[a [b c]] r]]. assert (i=1) by (pose proof (ones _ c);lia).
    subst. auto.
Qed.

Lemma slowBound d j : feasible rail j (tail d slow) -> j<2.
Proof.
  intros [i [[a [b c]] [k [[e [f g]] u]]]].
  destruct (Nat.lt_ge_cases j 2); [assumption|].
  assert (lo:14<=k) by (pose proof (ones _ g);lia). exfalso.
  clear a b c e f g i j H. revert k lo u. induction d; intros k lo u.
  - destruct u as [a [[l [_ h]] [b [[l' [_ _]] [c [[p [_ q]] [e [[r [_ s]] rest]]]]]]]].
    pose proof (zeros _ h). pose proof (zeros _ s). pose proof (ones _ q). destruct rest as [x [[y [_ z]] _]]. pose proof (ones _ z). lia.
  - destruct u as [i [[a _] r]]. apply (IHd i); auto; lia.
Qed.

Lemma view d : firstn d (tail d slow) = firstn d (tail d quick) /\
 length (tail d slow)=length (tail d quick).
Proof.
  split.
  - unfold tail. destruct d as [|[|d]]; [reflexivity|reflexivity|].
    cbn [firstn]. rewrite !firstn_app,!repeat_length.
    replace (d-S (S d)) with 0 by lia. reflexivity.
  - unfold tail. cbn [length]. rewrite !length_app. reflexivity.
Qed.

Theorem far_law : FarLaw.
Proof.
  intros d [r ok].
  pose proof (ok false _ (closePath d)) as x.
  pose proof (ok false _ (farPath d)) as y.
  cbv zeta in x,y. rewrite (proj1 (view d)),(proj2 (view d)) in x.
  pose proof (slowBound d _ (proj2 x)). pose proof (quickBound d _ (proj2 y)). lia.
Qed.

Lemma sound l r prior i xs : follows l r prior i xs -> feasible l i xs.
Proof.
  revert prior i. induction xs as [|a xs ih]; intros prior i h; [exact I|].
  exists (r prior i a). split; [exact (proj1 h)|]. exact (ih _ _ (proj2 h)).
Qed.

Theorem no_law : NoLaw.
Proof.
  intros [r plan]. apply (far_law 0).
  exists (fun a _ _=> r tt [] 0 a).
  intros a xs h. destruct (plan _ h) as [[] [m rest]].
  split; [exact m|exact (sound _ _ _ _ _ rest)].
Qed.

Theorem contrast_law : ContrastLaw.
Proof. split; [apply help_law;unfold rail,len,leN;cbn;lia|exact far_law]. Qed.
