From Stdlib Require Import Arith Bool List Lia.
Require Import RunNames Retired CompleteTable Keep Roof Window Faces Radius Count Seven Courier Divider Seal.
Require Import LineItems Shortest Interval Position Quotes Routing Panel Grants Calibration.
Import ListNotations.
Require Import Columns Omissions Edges Bill Frontier Direct.
Require Import Fingerprint Partner Dispatch Calendar Switch TwoStates ThirtyOne Sight Mirror.
Definition thirtySix := 36.
Definition fromCut k := if k<?21 then k else k+7.
Definition toCut k := if (15<=?k)&&(k<?21) then 41-k else 27.
Definition bridgeX (x:Label) i := if i<?6 then 15+i else x (i-6).
Definition bridgeY (y:Label) i := if i<?6 then 27 else y (i-6).

Definition Agreed : nat -> Label -> Label -> Seen -> Seen -> Prop :=
fun n x y v w => allN (fun k => implies (ltN k n)
  (eqB (agreesBit (v (x k)) (v (y k))) (agreesBit (w (x k)) (w (y k)))))
.

Definition Decisive : nat -> Label -> Label -> Prop :=
fun n x y => allSeen (fun v => allSeen (fun w =>
  implies (Agreed n x y v w)
    (iffP (aware reserve reserve fortyTwo (Spin v))
          (aware reserve reserve fortyTwo (Spin w)))))
.

Definition Settles : nat -> Label -> Label -> Prop :=
fun n x y => allSeen (fun v => implies (Quiet n x y v) (Aligned v))
.

Definition Spares : nat -> Prop :=
fun limit => anyPos (fun n => someMap (fun x => someMap (fun y =>
  both (leN n limit) (both (FitsDates high n x y) (Decisive n x y)))))
.

Definition SameLaw : Prop :=
allN (fun n => allMap (fun x => allMap (fun y =>
  iffP (Decisive n x y) (Settles n x y))))
.

Definition LinksLaw : Prop :=
both (FitsDates high thirtySix fromCut toCut)
  (allSeen (fun v => iffP (Quiet thirtySix fromCut toCut v)
                          (aware reserve reserve fortyTwo (Spin v))))
.

Definition ShortLaw : Prop :=
allN (fun n => allMap (fun x => allMap (fun y =>
  implies (ltN n thirtySix) (implies (FitsDates high n x y)
    (someSeen (fun v => both (Agreed n x y empty v)
      (deny (aware reserve reserve fortyTwo (Spin v)))))))))
.

Definition ThirtySixLaw : Prop :=
allN (fun limit => iffP (Spares limit) (leN thirtySix limit))
.

Lemma all_yes n x y v (h:Quiet n x y v) : Agreed n x y empty v.
Proof.
  intros i l. unfold eqB,agreesBit,empty.
  assert (e:v(x i)=v(y i))by exact(h i l).
  rewrite e. destruct (v (y i));reflexivity.
Qed.
Lemma square a b c d : agreesBit a b=agreesBit c d <-> agreesBit a c=agreesBit b d.
Proof. destruct a,b,c,d;vm_compute;intuition congruence. Qed.
Theorem same_law : SameLaw.
Proof.
  intros n x y. split.
  - intros cert v h.
    exact (proj1 (orientation_law v) (proj1 (cert empty v (all_yes _ _ _ _ h)) (proj1 wrong_law))).
  - intros sufficient v w agree.
    pose (difference:=(fun i=>agreesBit (v i)(w i)):Seen).
    assert (good:Quiet n x y difference).
    { intros i l. exact (proj1 (square _ _ _ _) (agree i l)). }
    assert (answers:forall i j,i<43->j<43->classes i+classes j=13 -> (v i=v j <-> w i=w j)).
    { intros i j l r sum.
      pose proof (proj2 (square (v i)(v j)(w i)(w j)) (sufficient difference good i j l r sum))as e.
      unfold agreesBit in e.
      apply (iff_trans (iff_sym (Bool.eqb_true_iff _ _))).
      rewrite e. apply Bool.eqb_true_iff. }
    apply (iff_trans (orientation_law v)).
    refine (iff_trans _ (iff_sym (orientation_law w))).
    split;intros h i j l r e.
    + exact (proj1 (answers i j l r e) (h i j l r e)).
    + exact (proj2 (answers i j l r e) (h i j l r e)).
Qed.

Ltac cuts :=
  repeat match goal with
    | |- context [if ?x then _ else _] => destruct x eqn:?
    | H:context [if ?x then _ else _] |- _ => destruct x eqn:?
  end;
  rewrite ?andb_true_iff,?andb_false_iff,?Nat.leb_le,?Nat.leb_gt,?Nat.ltb_lt,?Nat.ltb_ge in *;lia.
Lemma endpoints k (h:k<36): fromCut k<43 /\ toCut k<43 /\ classes (fromCut k)+classes (toCut k)=13.
Proof. rewrite !in_range. unfold fromCut,toCut. cuts. Qed.

Lemma listed i j (l:i<43)(r:j<43)(sum:classes i+classes j=13) :
    exists k,k<36 /\ ((fromCut k=i /\ toCut k=j) \/ (fromCut k=j /\ toCut k=i)).
Proof.
  rewrite !in_range in sum.
  destruct (lt_dec i 21).
  - exists i. split. lia. left. unfold fromCut,toCut. cuts.
  - destruct (lt_dec j 21).
    + exists j. split. lia. right. unfold fromCut,toCut. cuts.
    + destruct (Nat.eq_dec i 27).
      * exists (j-7). split. lia. right. unfold fromCut,toCut. cuts.
      * exists (i-7). split. lia. left. unfold fromCut,toCut. cuts.
Qed.

Theorem links_law : LinksLaw.
Proof.
  split.
  - intros k l. exact (conj (proj1 (endpoints k l)) (proj1 (proj2 (endpoints k l)))).
  - intro v. refine (iff_trans _ (iff_sym (orientation_law v))). split.
    + intros h i j l r sum. destruct (listed i j l r sum)as [k [hk e]].
      assert (good:v (fromCut k)=v(toCut k))by exact(h k hk).
      unfold eqB. destruct e as [[a b]|[a b]];rewrite a,b in good;congruence.
    + intros h k l. destruct (endpoints k l)as [a [b c]]. exact(h _ _ a b c).
Qed.

Lemma joined (v:Seen)(yes:Aligned v)(more:forall i,15<=i->i<=20->v i=v 27)
    i (l:i<43):v i=v 27.
Proof.
  destruct (le_dec 15 i), (le_dec i 27).
  - destruct (le_dec i 20). apply more;lia.
    destruct (Nat.eq_dec i 27). now subst i.
    assert (e:classes i+classes(41-i)=13).
    { rewrite !in_range. cuts. }
    exact (eq_trans (yes i (41-i) l ltac:(change(41-i<43);lia) e) (more (41-i) ltac:(lia) ltac:(lia))).
  - apply (yes i 27 l ltac:(change(27<43);lia)). change(classes i+13=13). rewrite in_range. cuts.
  - apply (yes i 27 l ltac:(change(27<43);lia)). change(classes i+13=13). rewrite in_range. cuts.
  - lia.
Qed.
Theorem short_law : ShortLaw.
Proof.
  intros n x y small fit. change(n<36)in small.
  assert(permitted:FitsDates 43 (6+n)(bridgeX x)(bridgeY y)).
  { intros i l. change(i<6+n)in l. unfold bridgeX,bridgeY,both,ltN.
    destruct (i<?6)eqn:h. apply Nat.ltb_lt in h. lia. apply Nat.ltb_ge in h. exact (fit (i-6) ltac:(change(i-6<n);lia)). }
  destruct (Calendar.short_law 43 (6+n) _ _ ltac:(change(S(6+n)<43);lia) permitted)
    as [v [h [first [second [l [r diff]]]]]].
  assert (prior:Quiet n x y v).
  { intros k lim. change (k<n)in lim.
    pose proof (h (6+k) ltac:(change(6+k<6+n);lia))as e. unfold bridgeX,bridgeY in e.
    assert (z:(6+k<?6)=false)by(apply Nat.ltb_ge;lia).
    rewrite z in e. replace (6+k-6)with k in e by lia. exact e. }
  exists v. split. exact(all_yes _ _ _ _ prior). intro good.
  assert (more:forall i,15<=i->i<=20->v i=v 27).
  { intros i lo up.
    pose proof (h (i-15) ltac:(change(i-15<6+n);lia))as e.
    unfold bridgeX,bridgeY in e.
    assert (z:(i-15<?6)=true)by(apply Nat.ltb_lt;lia).
    rewrite z in e. replace (15+(i-15))with i in e by lia. exact e. }
  pose proof (joined v (proj1 (orientation_law v) good) more)as level.
  exact (diff (eq_trans (level first l) (eq_sym (level second r)))).
Qed.

Theorem thirty_six_law : ThirtySixLaw.
Proof.
  intro limit. split.
  - intros [n [x [y [budget [fit works]]]]]. change(n<=limit)in budget. change(36<=limit).
    destruct (lt_dec n 36)as [e|e]. 2:lia.
    destruct (short_law n x y e fit) as [v [h bad]]. exfalso.
    exact (bad (proj1 (works empty v h) (proj1 wrong_law))).
  - intro h. exists 36,fromCut,toCut. split. exact h. split. exact(proj1 links_law).
    apply (proj2 (same_law _ _ _)). intros v yes.
    exact (proj1 (orientation_law v) (proj1 (proj2 links_law v) yes)).
Qed.
