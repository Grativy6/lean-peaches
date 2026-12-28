From Stdlib Require Import Arith Bool List Lia.
Require Import RunNames Retired CompleteTable Keep Roof Window Faces Radius Count Seven Courier Divider Seal.
Require Import LineItems Shortest Interval Position Quotes Routing Panel Grants Calibration.
Import ListNotations.
Require Import Switch TwoStates.
Definition high:=43.
Definition thirteen:=13.
Definition thirty:=30.
Definition thirtyOne:=31.
Definition twentyEight:=28.
Definition classes:=Cell 42 15 15.
Definition spread (e:nat) : Seen := fun i => (i<?15)||(27<?i)||(i<?15+e).

Definition Changed : Seen -> Seen :=
fun w => Split high classes w
.

Definition Live : Seen -> Seen :=
fun w i => w (plusC fifteen i)
.

Definition Fee : Seen -> nat :=
fun w => choose (Changed w zero) one zero
.

Definition Need : Seen -> nat :=
fun w => plusC fourteen (plusC (count thirteen (Live w)) (Fee w))
.

Definition Possible : nat -> nat -> Prop :=
fun slots wanted => someSeen (fun w => both (supply reserve reserve fortyTwo w slots)
   (leN wanted (count high w)))
.

Definition PatternLaw : Prop :=
allSeen (fun w => allN (fun slots => iffP (supply reserve reserve fortyTwo w slots)
    (leN (Need w) slots)))
.

Definition InitialLaw : Prop :=
allN (fun slots => allN (fun wanted => implies (leN slots fourteen)
   (iffP (Possible slots wanted) (both (eqN slots fourteen) (eqN wanted zero)))))
.

Definition EnvelopeLaw : Prop :=
allN (fun extra => allN (fun wanted => iffP (Possible (plusC fifteen extra) wanted)
   (both (leN wanted high) (leN wanted (plusC thirty extra)))))
.

Definition CeilingLaw : Prop :=
allN (fun wanted => iffP (Possible (power four) wanted) (leN wanted thirtyOne))
.

Definition EveryLaw : Prop :=
allN (fun slots => iffP (Possible slots high) (leN twentyEight slots))
.

Lemma convert_class i : classes i=if (15<=?i)&&(i+15<=?42) then 1+(i-15) else 0.
Proof. reflexivity. Qed.

Lemma live_class (w:Seen) k (l:k<13) : Changed w (S k) = Live w k.
Proof.
  assert (member:classes (15+k)=S k).
  { rewrite convert_class.
    assert (h:(15<=?15+k)&&(15+k+15<=?42)=true)by(apply andb_true_iff;split;apply Nat.leb_le;lia).
    rewrite h. lia. }
  assert (same:Changed w (S k)=true <-> w (15+k)=true).
  { split.
    - intro h. destruct (proj1 (split_law 43 classes w (S k)) h)as [i [_ [a t]]].
      change (classes i=S k) in a. rewrite convert_class in a.
      destruct ((15<=?i)&&(i+15<=?42))eqn:e. 2:lia.
      rewrite andb_true_iff,!Nat.leb_le in e. assert (i=15+k) by lia. now subst i.
    - intro h. apply (proj2 (split_law 43 classes w (S k))).
      exists (15+k). split. change(15+k<43). lia. exact (conj member h). }
  change(Changed w (S k)=w (15+k)).
  destruct (Changed w (S k)),(w (15+k));intuition congruence.
Qed.

Lemma extra_count w k (l:k<=13) :
    count (S k) (Changed w)= count k (Live w)+Fee w.
Proof.
  induction k as [|k ih]. reflexivity.
  change (count (S k) (Changed w)+(if Changed w (S k) then 1 else 0)=
    count (S k) (Live w)+Fee w).
  rewrite ih by lia. rewrite (live_class w k l). cbn [count]. lia.
Qed.

Theorem pattern_law : PatternLaw.
Proof.
  intros w slots. apply (iff_trans (TwoStates.cost_law _ _ _ _ _ fixed_law fixed_law 42 w slots)).
  change (14+count 14 (Changed w)<=slots <->14+(count 13 (Live w)+Fee w)<=slots).
  rewrite (extra_count w 13 (Nat.le_refl _)). tauto.
Qed.
Lemma concat_count (w:Seen) a b :
  count (a+b) w=count a w+count b (fun i=>w (a+i)).
Proof.
  induction b as [|b ih]. rewrite Nat.add_0_r. cbn [count]. lia.
  rewrite Nat.add_succ_r. cbn [count]. rewrite ih. lia.
Qed.
Lemma bounded_count n (w:Seen) : count n w<=n.
Proof. induction n. reflexivity. cbn [count]. destruct (w n);lia. Qed.
Lemma absent n (w:Seen) (h:forall i,i<n->w i=false) : count n w=0.
Proof.
  induction n as [|n ih]. reflexivity. cbn [count].
  rewrite ih by(intros;apply h;lia). rewrite (h n ltac:(lia)). reflexivity.
Qed.
Lemma bound (w:Seen) :
  count 43 w<=count 13 (Live w)+30*Fee w /\ Fee w<=1.
Proof.
  assert (e:count 43 w=count 15 w+count 13 (Live w)+count 15 (fun i=>w (28+i))).
  { transitivity (count 28 w+count 15 (fun i=>w (28+i))).
    exact (concat_count w 28 15). f_equal. exact (concat_count w 15 13). }
  change (count 43 w<=count 13 (Live w)+30*(if Changed w 0 then 1 else 0) /\
     (if Changed w 0 then 1 else 0)<=1).
  destruct (Changed w 0)eqn:h.
  - pose proof (bounded_count 15 w).
    pose proof (bounded_count 15 (fun i=>w (28+i))). lia.
  - assert (no:forall i,i<43 -> i<15 \/ 27<i -> w i=false).
    { intros i lim outside.
      assert (c:classes i=0).
      { rewrite convert_class. destruct ((15<=?i)&&(i+15<=?42))eqn:br. 2:reflexivity.
        rewrite andb_true_iff,!Nat.leb_le in br. lia. }
      destruct (w i)eqn:x. 2:reflexivity.
      assert (z:Changed w 0=true).
      { apply (proj2 (split_law 43 classes w 0)). exists i. exact (conj lim (conj c x)). }
      congruence. }
    pose proof (absent 15 w ltac:(intros;apply no;lia)).
    pose proof (absent 15 (fun i=>w (28+i)) ltac:(intros;apply no;lia)). lia.
Qed.
Theorem initial_law : InitialLaw.
Proof.
  intros slots wanted cap. change(slots<=14)in cap. split.
  - intros [w [s e]]. pose proof (proj1 (pattern_law w slots) s)as low.
    change (14+(count 13 (Live w)+Fee w)<=slots)in low.
    pose proof (bound w). change (wanted<=count 43 w)in e.
    change (slots=14 /\ wanted=0). lia.
  - intros [hs hw]. change (slots=14) in hs. change (wanted=0)in hw. subst.
    exists empty. split. apply (proj2 (pattern_law _ _)). vm_compute. apply Nat.le_refl. apply Nat.le_0_l.
Qed.
Lemma spread_price e (l:e<=13) :
    Need (spread e)<=15+e /\ count 43 (spread e)=30+e.
Proof.
  do 14 (destruct e as [|e];[vm_compute;split;[apply Nat.le_refl|reflexivity]|]). lia.
Qed.

Theorem envelope_law : EnvelopeLaw.
Proof.
  intros extra wanted. change (Possible (15+extra) wanted <-> wanted<=43 /\ wanted<=30+extra).
  split.
  - intros [w [h n]]. pose proof (proj1 (pattern_law _ _) h)as low.
    change (14+(count 13 (Live w)+Fee w)<=15+extra)in low. change(wanted<=count 43 w)in n.
    pose proof (bounded_count 43 w). pose proof (bound w). lia.
  - intros [x y]. destruct (spread_price (Nat.min extra 13) (Nat.le_min_r _ _))as [low num].
    exists (spread (Nat.min extra 13)). split.
    + apply (proj2 (pattern_law _ _)). unfold leN. lia.
    + change (wanted<=count 43 (spread (Nat.min extra 13))). lia.
Qed.
Theorem ceiling_law : CeilingLaw.
Proof.
  intro wanted. apply (iff_trans (envelope_law 1 wanted)).
  change ((wanted<=43 /\ wanted<=31)<->wanted<=31). lia.
Qed.
Theorem every_law : EveryLaw.
Proof.
  intro slots. destruct (le_dec slots 14)as [low|low].
  - apply (iff_trans (initial_law slots 43 low)). change((slots=14 /\ 43=0)<->28<=slots). lia.
  - replace slots with (15+(slots-15)) by lia.
    apply (iff_trans (envelope_law (slots-15) 43)).
    change ((43<=43 /\ 43<=30+(slots-15))<->28<=15+(slots-15)). lia.
Qed.
