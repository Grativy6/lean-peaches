From Stdlib Require Import Arith Bool Lia.
Require Import RunNames Retired CompleteTable Keep.

Definition Points := nat -> Seen.
Definition somePoints (p : Points -> Prop) := exists f, p f.
Definition allPoints (p : Points -> Prop) := forall f, p f.
Definition flip (x : Seen) (i : nat) : Seen := fun j => if Nat.eq_dec j i then negb (x j) else x j.
Definition half (x : nat) := x/2.
Definition special : Seen := Retired.singleton 0.
Definition twoOn : Seen := firstTwo.

Definition Dist : nat -> Seen -> Seen -> nat :=
fun n x y => addN (gap n x y) (gap n y x)
.

Definition Spare : nat -> Rule -> Seen -> Prop :=
fun n f x => deny (CanChange n f x)
.

Definition Higher : nat -> Rule -> Seen -> nat -> Prop :=
fun n f x i => ltN (Height n f x) (Height n f (flip x i))
.

Definition Lower : nat -> Rule -> Seen -> nat -> Prop :=
fun n f x i => ltN (Height n f (flip x i)) (Height n f x)
.

Definition Bend : nat -> Rule -> Seen -> Prop :=
fun n f x => someN (fun i => someN (fun j => both (both (ltN i n) (ltN j n))
  (both (Higher n f x i) (Lower n f x j))))
.

Definition Distinct : nat -> nat -> Points -> Prop :=
fun n k w => allN (fun i => allN (fun j => implies (ltN i k) (implies (ltN j k)
  (implies (eqB (sameView n (w i) (w j)) lit) (eqN i j)))))
.

Definition Witness : nat -> Rule -> nat -> Points -> Prop :=
fun n f k w => both (Distinct n k w)
  (allN (fun i => implies (ltN i k) (Spare n f (w i))))
.

Definition AtLeast : nat -> Rule -> nat -> Prop :=
fun n f k => somePoints (fun w => Witness n f k w)
.

Definition HalfRule : nat -> Rule :=
fun n x => half (count n x)
.

Definition Exception : nat -> Rule :=
fun n => edited n (HalfRule n) special one
.

Definition EdgeLaw : Prop :=
allN (fun n => allRule (fun f => implies (Allowed n f)
  (allSeen (fun x => allN (fun i => implies (ltN i n)
    (either (eqN (Height n f (flip x i)) (successor (Height n f x)))
      (eqN (Height n f x) (successor (Height n f (flip x i))))))))))
.

Definition TurnLaw : Prop :=
allN (fun n => allRule (fun f => implies (Allowed n f)
  (allSeen (fun x => implies (different n x empty)
    (iffP (Spare n f x) (Bend n f x))))))
.

Definition SquareLaw : Prop :=
allN (fun n => allRule (fun f => implies (Allowed n f)
  (allSeen (fun x => allN (fun i => allN (fun j =>
    implies (ltN i n) (implies (ltN j n) (implies (Higher n f x i)
      (implies (Lower n f x j)
        (both (eqN (Height n f (flip (flip x i) j)) (Height n f x))
              (Bend n f (flip (flip x i) j))))))))))))
.

Definition GapLaw : Prop :=
allN (fun n => allRule (fun f => implies (Allowed n f)
  (allSeen (fun x => implies (different n x empty)
    (implies (Spare n f x) (AtLeast n f n))))))
.

Definition CeilingLaw : Prop :=
allN (fun n => both (Allowed n (HalfRule n))
  (allSeen (fun x => implies (different n x empty) (CanChange n (HalfRule n) x))))
.

Definition SharpLaw : Prop :=
allN (fun n => implies (leN two n)
  (both (Allowed n (Exception n))
    (both (Spare n (Exception n) twoOn)
      (both (AtLeast n (Exception n) n)
            (deny (AtLeast n (Exception n) (successor n)))))))
.

Definition DeskLaw : Prop :=
both (AtLeast five (Exception five) five)
     (deny (AtLeast five (Exception five) six))
.

Lemma dist_self n x : Dist n x x=0.
Proof. apply Nat.eqb_eq. exact (self_view n x). Qed.

Lemma dist_step n x y : Dist (S n) x y =
  Dist n x y+(if Bool.eqb (x n) (y n) then 0 else 1).
Proof.
  unfold Dist,addN,gap. cbn [count].
  destruct (x n),(y n);cbn [Bool.eqb negb andb];lia.
Qed.

Lemma point n x y : Dist n x y=0 <-> forall i,i<n -> x i=y i.
Proof.
  induction n as [|k ih].
  - split;[intros;lia|reflexivity].
  - rewrite dist_step. split.
    + intro e. destruct (Bool.eqb (x k) (y k)) eqn:s;[|lia].
      pose proof (proj1 (Bool.eqb_true_iff (x k) (y k)) s) as t. intros i h.
      destruct (Nat.eq_dec i k) as [eq|ne]; [subst i;exact t|].
      apply (proj1 ih ltac:(lia));lia.
    + intro h. rewrite (proj2 ih ltac:(intros;apply h;lia)),(h k ltac:(lia)),Bool.eqb_reflx.
      reflexivity.
Qed.

Lemma diff n x y : different n x y <-> Dist n x y<>0.
Proof. unfold different,sameView. apply Nat.eqb_neq. Qed.

Lemma exact_point n x y : sameView n x y=true <-> forall i,i<n -> x i=y i.
Proof. unfold sameView. rewrite Nat.eqb_eq. apply point. Qed.

Lemma tick x i : flip x i i=negb (x i).
Proof. unfold flip. now destruct (Nat.eq_dec i i). Qed.

Lemma miss x i j (h : j<>i) : flip x i j=x j.
Proof. unfold flip. now destruct (Nat.eq_dec j i). Qed.

Lemma one_step n x y i (h : i<n) (d : x i<>y i) :
    Dist n x y=Dist n (flip x i) y+1.
Proof.
  induction n as [|n ih];[lia|]. rewrite !dist_step.
  destruct (Nat.eq_dec i n) as [e|ne].
  - subst i.
    assert (aux : forall m,m<=n -> Dist m (flip x n) y=Dist m x y).
    { induction m as [|m t];intro l;[reflexivity|].
      rewrite !dist_step,miss by lia. rewrite t by lia. reflexivity. }
    rewrite (aux n ltac:(lia)),tick.
    destruct (x n),(y n);try contradiction;cbn [Bool.eqb negb];lia.
  - rewrite miss by lia. rewrite ih by lia. lia.
Qed.

Lemma double_flip x i t : flip (flip x i) i t=x t.
Proof.
  unfold flip. destruct (Nat.eq_dec t i);[apply negb_involutive|reflexivity].
Qed.

Lemma along n x i (h : i<n) : Dist n (flip x i) x=1.
Proof.
  assert (d : flip x i i<>x i) by (rewrite tick;destruct (x i);discriminate).
  rewrite (one_step n (flip x i) x i h d).
  rewrite (proj2 (point _ _ _) ltac:(intros;apply double_flip)). reflexivity.
Qed.

Lemma facts n f (ok : Allowed n f) x y :
    Height n f x<=Height n f y+Dist n x y /\
    Height n f y<=Height n f x+Dist n x y /\
    (Height n f x=Height n f y+Dist n x y <-> f x=f y+gap n x y) /\
    (Height n f y=Height n f x+Dist n x y <-> f y=f x+gap n y x).
Proof.
  pose proof (count_le n x). pose proof (count_le n y). pose proof (distance n x y).
  pose proof (proj2 (proj1 (rule_law _ _) ok)) as h.
  pose proof (h x y). pose proof (h y x).
  unfold Height,Dist,addN,double,subN,leN in *. lia.
Qed.

Lemma level n f (ok : Allowed n f) x y (e : forall i,i<n -> x i=y i) :
    Height n f x=Height n f y.
Proof. pose proof (proj2 (point _ _ _) e). pose proof (facts n f ok x y). lia. Qed.

Theorem edge_law : EdgeLaw.
Proof.
  intros n f ok x i hi. pose proof (along n x i hi).
  pose proof (distance n (flip x i) x).
  pose proof (count_le n (flip x i)). pose proof (count_le n x).
  pose proof (facts n f ok (flip x i) x).
  unfold either,eqN,successor,Height,Dist,addN,double,subN in *. lia.
Qed.

Lemma witness n x y (p : different n x y) : exists i,i<n /\ x i<>y i.
Proof.
  apply diff in p. induction n as [|n ih];[elim p;reflexivity|].
  rewrite dist_step in p.
  destruct (Bool.eqb (x n) (y n)) eqn:h.
  - destruct (ih ltac:(lia)) as [i [a b]]. exists i. split;[lia|exact b].
  - exists n. split; [lia|]. now apply Bool.eqb_false_iff.
Qed.

Lemma up_edit n f x (ok : Allowed n f) (root : different n x empty)
    (lo : forall i,i<n -> Higher n f x i) : Allowed n (edited n f x (S (f x))).
Proof.
  apply (edit n f x _ ok root). intros y p.
  destruct (witness n x y p) as [i [h e]].
  pose proof (one_step n x y i h e).
  specialize (lo i h). unfold Higher,ltN in lo.
  pose proof (facts n f ok (flip x i) y). pose proof (facts n f ok x y).
  pose proof (proj2 (proj1 (rule_law _ _) ok)) as d.
  pose proof (d x y). pose proof (d y x). unfold leN,addN in *. lia.
Qed.

Lemma down_edit n f x (ok : Allowed n f) (root : different n x empty)
    (high : forall i,i<n -> Lower n f x i) :
    0<f x /\ Allowed n (edited n f x (f x-1)).
Proof.
  assert (strict : forall y,different n x y -> f y<f x+gap n y x).
  { intros y p. destruct (witness n x y p) as [i [h e]].
    pose proof (one_step n x y i h e).
    specialize (high i h). unfold Lower,ltN in high.
    pose proof (facts n f ok (flip x i) y). pose proof (facts n f ok x y).
    pose proof (proj2 (proj1 (rule_law _ _) ok) y x). unfold leN,addN in *. lia. }
  pose proof (strict empty root) as a.
  rewrite (proj1 (sub_gap _ _ _ (bottom n x))) in a.
  split; [lia|]. apply (edit n f x _ ok root). intros y p.
  pose proof (proj2 (proj1 (rule_law _ _) ok) x y). specialize (strict y p).
  unfold leN,addN in *. lia.
Qed.

Lemma bent n f x (p : Bend n f x) : Spare n f x.
Proof.
  destruct p as [i [j [[hi hj] [up down]]]].
  intros [g [h [ne same]]].
  assert (away : forall k,k<n -> Height n g (flip x k)=Height n f (flip x k)).
  { intros k b. assert (w : different n x (flip x k)).
    { apply diff. intro d. pose proof (proj1 (point _ _ _) d k b) as t.
      rewrite tick in t. destruct (x k);discriminate. }
    unfold Height. rewrite (same _ w). reflexivity. }
  pose proof (edge_law n g h x i hi) as a.
  pose proof (edge_law n g h x j hj) as b.
  rewrite (away i hi) in a. rewrite (away j hj) in b.
  unfold Higher,Lower,ltN,either,eqN,successor in up,down,a,b.
  assert (e : Height n g x=Height n f x) by lia.
  unfold Height,addN,subN,double in e. apply ne. lia.
Qed.

Lemma polarity n f (ok : Allowed n f) x i (b : i<n) : Higher n f x i \/ Lower n f x i.
Proof.
  pose proof (edge_law n f ok x i b).
  unfold either,eqN,successor,Higher,Lower,ltN in *. lia.
Qed.

Lemma upward n f x k :
    (exists i,i<k /\ Higher n f x i) \/ (forall i,i<k -> ~Higher n f x i).
Proof.
  induction k as [|k ih].
  - right. intros. lia.
  - destruct (Nat.lt_ge_cases (Height n f x) (Height n f (flip x k))) as [up|no].
    + left. exists k. split;[lia|exact up].
    + destruct ih as [[i [b e]]|h].
      * left. exists i. split;[lia|exact e].
      * right. intros i b. destruct (Nat.eq_dec i k) as [q|q].
        -- subst i. unfold Higher,ltN. lia.
        -- apply h. lia.
Qed.

Lemma downward n f x k :
    (exists i,i<k /\ Lower n f x i) \/ (forall i,i<k -> ~Lower n f x i).
Proof.
  induction k as [|k ih].
  - right. intros. lia.
  - destruct (Nat.lt_ge_cases (Height n f (flip x k)) (Height n f x)) as [down|no].
    + left. exists k. split;[lia|exact down].
    + destruct ih as [[i [b e]]|h].
      * left. exists i. split;[lia|exact e].
      * right. intros i b. destruct (Nat.eq_dec i k) as [q|q].
        -- subst i. unfold Lower,ltN. lia.
        -- apply h. lia.
Qed.

Theorem turn_law : TurnLaw.
Proof.
  intros n f ok x root. split;[|apply bent]. intro spare.
  destruct (upward n f x n) as [[i [b h]]|none].
  - destruct (downward n f x n) as [[j [a d]]|none].
    + exists i,j. exact (conj (conj b a) (conj h d)).
    + assert (lo : forall j,j<n -> Higher n f x j).
      { intros j e. destruct (polarity n f ok x j e) as [l|r];[assumption|elim (none j e r)]. }
      apply False_ind. apply spare. apply (proj2 (unit_law n f ok x)).
      exists (S (f x)). split;[right;reflexivity|exact (up_edit _ _ _ ok root lo)].
  - assert (high : forall j,j<n -> Lower n f x j).
    { intros j e. destruct (polarity n f ok x j e) as [l|r];[elim (none j e l)|assumption]. }
    destruct (down_edit n f x ok root high) as [l e].
    apply False_ind. apply spare. apply (proj2 (unit_law n f ok x)).
    exists (f x-1). split;[left;unfold eqN,successor;lia|assumption].
Qed.

Lemma between n f x i j (ok : Allowed n f)
   (hi : i<n) (hj : j<n) (up : Higher n f x i) (down : Lower n f x j)
   y (ui : Height n f (flip y j)=Height n f (flip x i))
     (lj : Height n f (flip y i)=Height n f (flip x j)) :
   Height n f y=Height n f x /\ Bend n f y.
Proof.
  unfold Higher,ltN in up. unfold Lower,ltN in down.
  pose proof (edge_law n f ok y i hi) as a.
  pose proof (edge_law n f ok y j hj) as b.
  unfold either,eqN,successor in a,b.
  split;[lia|]. exists j,i. unfold both,Higher,Lower,ltN. lia.
Qed.

Lemma corner x i j t : flip (flip (flip x i) j) i t=flip x j t.
Proof.
  unfold flip. destruct (Nat.eq_dec t i),(Nat.eq_dec t j);destruct (x t);reflexivity.
Qed.

Theorem square_law : SquareLaw.
Proof.
  intros n f ok x i j hi hj up down.
  apply (between _ _ _ _ _ ok hi hj up down).
  - apply level; [exact ok|]. intros t _. apply double_flip.
  - apply level; [exact ok|]. intros t _. apply corner.
Qed.

Lemma other_way n f x i j (ok : Allowed n f)
    (hi : i<n) (hj : j<n) (up : Higher n f x i) (down : Lower n f x j) :
    Bend n f (flip (flip x j) i).
Proof.
  assert (u : Height n f (flip (flip (flip x j) i) j)=Height n f (flip x i)).
  { apply level;[exact ok|]. intros t _. apply corner. }
  assert (v : Height n f (flip (flip (flip x j) i) i)=Height n f (flip x j)).
  { apply level;[exact ok|]. intros t _. apply double_flip. }
  exact (proj2 (between _ _ _ _ _ ok hi hj up down _ u v)).
Qed.

Lemma fan n x f (ok : Allowed n f) (turn : Bend n f x) : AtLeast n f n.
Proof.
  destruct turn as [i [j [[hi hj] [up down]]]].
  set (mate:=fun k => if Nat.ltb (Height n f x) (Height n f (flip x k)) then j else i).
  set (w:=fun k => if Nat.eq_dec k i then x else flip (flip x k) (mate k)).
  assert (data : forall k,k<n ->
    mate k<>k /\ (mate k=i \/ mate k=j) /\ Bend n f (flip (flip x k) (mate k))).
  { intros k b. unfold mate.
    destruct (Nat.ltb (Height n f x) (Height n f (flip x k))) eqn:p.
    - apply Nat.ltb_lt in p. split.
      + intro e. subst k. unfold Lower,ltN in down. lia.
      + split;[auto|exact (proj2 (square_law n f ok x k j b hj p down))].
    - apply Nat.ltb_ge in p. split.
      + intro e. subst k. unfold Higher,ltN in up. lia.
      + split;[auto|]. apply (other_way n f x i k ok hi b up).
        destruct (polarity _ _ ok x k b) as [e|e];[unfold Higher,ltN in e;lia|exact e]. }
  assert (moved : forall k,k<n -> k<>i -> w k k<>x k).
  { intros k b ne. unfold w. destruct (Nat.eq_dec k i);[contradiction|].
    pose proof (proj1 (data k b)). rewrite miss by lia. rewrite tick. destruct (x k);discriminate. }
  assert (outside : forall k l,k<>l -> k<>mate l -> w l k=x k).
  { intros k l u m. unfold w. destruct (Nat.eq_dec l i); [reflexivity|].
    rewrite !miss by assumption. reflexivity. }
  exists w. split.
  - intros k l bk bl equal.
    pose proof (proj1 (exact_point _ _ _) equal) as each.
    destruct (Nat.eq_dec k l) as [v|v];[exact v|].
    assert (ki : k<>i).
    { intro e. specialize (each l bl). assert (w k=x) by (unfold w;destruct (Nat.eq_dec k i);congruence).
      rewrite H in each. elim (moved l bl ltac:(lia) (eq_sym each)). }
    assert (li : l<>i).
    { intro e. specialize (each k bk). assert (w l=x) by (unfold w;destruct (Nat.eq_dec l i);congruence).
      rewrite H in each. elim (moved k bk ki each). }
    destruct (Nat.eq_dec k (mate l)) as [m|m].
    + pose proof (proj1 (proj2 (data k bk))). pose proof (proj1 (proj2 (data l bl))).
      specialize (each l bl). rewrite (outside l k ltac:(lia) ltac:(lia)) in each.
      elim (moved l bl li (eq_sym each)).
    + specialize (each k bk). rewrite (outside k l v m) in each. elim (moved k bk ki each).
  - intros k bk. apply bent. unfold w. destruct (Nat.eq_dec k i).
    + exists i,j. exact (conj (conj hi hj) (conj up down)).
    + exact (proj2 (proj2 (data k bk))).
Qed.

Theorem gap_law : GapLaw.
Proof.
  intros n f ok x root omitted. exact (fan _ _ _ ok (proj1 (turn_law n f ok x root) omitted)).
Qed.

Lemma half_ok n : Allowed n (HalfRule n).
Proof.
  apply (proj2 (extension_law n _)). split.
  - unfold HalfRule. rewrite blank. reflexivity.
  - intros x y p. pose proof (less _ _ _ p) as h.
    unfold both,leN,addN,HalfRule,half.
    pose proof (Nat.div_mod (count n x) 2 ltac:(lia)).
    pose proof (Nat.div_mod (count n y) 2 ltac:(lia)).
    pose proof (Nat.mod_upper_bound (count n x) 2 ltac:(lia)).
    pose proof (Nat.mod_upper_bound (count n y) 2 ltac:(lia)).
    lia.
Qed.

Lemma band n x : Height n (HalfRule n) x<=n /\ n<=Height n (HalfRule n) x+1.
Proof.
  pose proof (count_le n x).
  pose proof (Nat.div_mod (count n x) 2 ltac:(lia)).
  pose proof (Nat.mod_upper_bound (count n x) 2 ltac:(lia)).
  unfold Height,addN,double,subN,HalfRule,half. lia.
Qed.

Lemma no_turn n x f
    (all : forall i,i<n -> Height n f (flip x i)<=n /\ n<=Height n f (flip x i)+1) :
    ~ Bend n f x.
Proof.
  intros [i [j [[hi hj] [u l]]]].
  pose proof (all i hi). pose proof (all j hj). unfold Higher,Lower,ltN in u,l. lia.
Qed.

Theorem ceiling_law : CeilingLaw.
Proof.
  intro n. split;[apply half_ok|].
  intros x root. apply (proj2 (unit_law n _ (half_ok n) x)).
  destruct (Nat.lt_ge_cases (Height n (HalfRule n) x) n) as [u|v].
  - exists (S (HalfRule n x)). split; [right;reflexivity|].
    apply (up_edit _ _ _ (half_ok n) root). intros i b.
    pose proof (band n (flip x i)). pose proof (edge_law _ _ (half_ok n) x i b).
    unfold either,eqN,successor,Higher,ltN in *. lia.
  - assert (high : forall i,i<n -> Lower n (HalfRule n) x i).
    { intros i b. pose proof (band n (flip x i)). pose proof (edge_law _ _ (half_ok n) x i b).
      unfold either,eqN,successor,Lower,ltN in *. lia. }
    destruct (down_edit _ _ _ (half_ok n) root high) as [pos proof].
    exists (HalfRule n x-1). split; [left;unfold eqN,successor;lia|exact proof].
Qed.

Lemma one_count i n (b : i<n) : count n (Retired.singleton i)=1.
Proof.
  assert (aux : forall k,k<=i -> count k (Retired.singleton i)=0).
  { induction k as [|j ih];intros l;[reflexivity|].
    cbn [count]. rewrite ih by lia.
    unfold Retired.singleton. rewrite (proj2 (Nat.eqb_neq j i) ltac:(lia)). reflexivity. }
  induction n as [|k ih];[lia|].
  cbn [count]. destruct (Nat.eq_dec i k) as [u|u].
  - rewrite aux by lia. subst i. unfold Retired.singleton. now rewrite Nat.eqb_refl.
  - rewrite ih by lia. unfold Retired.singleton. rewrite (proj2 (Nat.eqb_neq k i) ltac:(lia)). reflexivity.
Qed.

Lemma dot n (hn : 2<=n) :
    different n special empty /\ Height n (HalfRule n) special+1=n.
Proof.
  split.
  - unfold different. destruct (sameView n special empty) eqn:p;[|reflexivity].
    pose proof (proj1 (exact_point _ _ _) p 0 ltac:(lia)). discriminate.
  - unfold Height,addN,subN,double,HalfRule,half,special.
    rewrite one_count by lia. change (n-1+(0+0)+1=n). lia.
Qed.

Lemma special_ok n (hn : 2<=n) : Allowed n (Exception n).
Proof.
  destruct (dot n hn) as [b h].
  assert (up : forall i,i<n -> Higher n (HalfRule n) special i).
  { intros i k. pose proof (band n (flip special i)).
    pose proof (edge_law _ _ (half_ok n) special i k).
    unfold either,eqN,successor,Higher,ltN in *. lia. }
  pose proof (up_edit _ _ _ (half_ok n) b up) as q.
  assert (r : HalfRule n special=0) by
    (unfold HalfRule,special;rewrite one_count by lia;reflexivity).
  rewrite r in q. exact q.
Qed.

Lemma color_normal n x (h : different n special x) :
    Height n (Exception n) x=Height n (HalfRule n) x.
Proof. unfold Height,Exception,edited. rewrite h. reflexivity. Qed.

Lemma find_bit (b : nat->bool) k :
    (exists i,i<k /\ b i=true) \/ (forall i,i<k -> b i=false).
Proof.
  induction k as [|k ih].
  - right. intros. lia.
  - destruct (b k) eqn:v.
    + left. exists k. split;[lia|assumption].
    + destruct ih as [[i [e w]]|q].
      * left. exists i. split;[lia|assumption].
      * right. intros i e. destruct (Nat.eq_dec i k);[now subst|apply q;lia].
Qed.

Lemma exception_cover n (hn : 2<=n) x (e : Spare n (Exception n) x) :
    exists i,i<n /\ sameView n x (flip special i)=true.
Proof.
  destruct (sameView n x empty) eqn:p.
  - exists 0. split; [lia|]. apply exact_point. intros i hi.
    rewrite (proj1 (exact_point _ _ _) p i hi).
    unfold flip,special,Retired.singleton,empty.
    destruct (Nat.eq_dec i 0) as [eq|ne];[now subst|]. now rewrite (proj2 (Nat.eqb_neq _ _) ne).
  - pose proof (proj1 (turn_law _ _ (special_ok n hn) x p) e) as bend.
    destruct (find_bit (fun i=>sameView n x (flip special i)) n) as [yes|no];[exact yes|].
    exfalso. eapply (no_turn n x (Exception n));[|exact bend].
    intros i hi.
    assert (h : different n special (flip x i)).
    { unfold different. destruct (sameView n special (flip x i)) eqn:q;[|reflexivity].
      assert (u : sameView n x (flip special i)=true).
      { apply exact_point. intros j hj. pose proof (proj1 (exact_point _ _ _) q j hj) as v.
        destruct (Nat.eq_dec j i) as [eq|ne].
        - subst. rewrite tick,v,tick,negb_involutive. reflexivity.
        - rewrite miss,v,miss by assumption. reflexivity. }
      rewrite (no i hi) in u. discriminate. }
    rewrite (color_normal n _ h). apply band.
Qed.

Lemma off_top n (hn : 2<=n) :
    different n twoOn empty /\ Spare n (Exception n) twoOn.
Proof.
  assert (a : forall m,2<=m -> count m twoOn=2).
  { induction m as [|m ih];intro h;[lia|].
    destruct (Nat.eq_dec m 1) as [t|ne].
    - subst m. reflexivity.
    - cbn [count]. rewrite ih by lia. unfold twoOn,firstTwo.
      rewrite (proj2 (Nat.ltb_ge m 2) ltac:(lia)). reflexivity. }
  assert (dist : different n special twoOn).
  { unfold different. destruct (sameView n special twoOn) eqn:p;[|reflexivity].
    pose proof (proj1 (exact_point _ _ _) p 1 ltac:(lia)). discriminate. }
  assert (e : Height n (Exception n) twoOn=n).
  { rewrite color_normal by assumption. unfold Height,addN,subN,double,HalfRule,half.
    rewrite a by assumption. change (n-2+(1+1)=n). lia. }
  assert (plus : Height n (Exception n) (flip twoOn 1)=S n).
  { rewrite (level n _ (special_ok _ hn) (flip twoOn 1) special).
    - assert (u : Exception n special=1).
      { unfold Exception,edited. now rewrite self_view. }
      unfold Height,addN,subN,double. rewrite u. unfold special. rewrite one_count by lia. lia.
    - intros t l. destruct (Nat.eq_dec t 0) as [u|u];[now subst|].
      destruct (Nat.eq_dec t 1) as [v|v];[now subst|].
      rewrite miss by assumption. unfold special,twoOn,firstTwo,Retired.singleton.
      rewrite (proj2 (Nat.ltb_ge t 2) ltac:(lia)),(proj2 (Nat.eqb_neq t 0) u). reflexivity. }
  assert (minus : Height n (Exception n) (flip twoOn 0)+1=n).
  { rewrite (level n _ (special_ok _ hn) (flip twoOn 0) (Retired.singleton 1)).
    - assert (w : different n special (Retired.singleton 1)).
      { unfold different. destruct (sameView n special (Retired.singleton 1)) eqn:p;[|reflexivity].
        pose proof (proj1 (exact_point _ _ _) p 0 ltac:(lia)). discriminate. }
      rewrite color_normal by assumption. unfold Height,addN,subN,double,HalfRule,half.
      rewrite one_count by lia. change (n-1+(0+0)+1=n). lia.
    - intros t l. destruct (Nat.eq_dec t 0) as [u|u];[now subst|].
      destruct (Nat.eq_dec t 1) as [v|v];[now subst|].
      rewrite miss by assumption. unfold twoOn,firstTwo,Retired.singleton.
      rewrite (proj2 (Nat.ltb_ge t 2) ltac:(lia)),(proj2 (Nat.eqb_neq t 1) v). reflexivity. }
  split.
  - unfold different. destruct (sameView n twoOn empty) eqn:p;[|reflexivity].
    pose proof (proj1 (exact_point _ _ _) p 0 ltac:(lia)). discriminate.
  - apply bent. exists 1,0. unfold Higher,Lower,both,ltN. lia.
Qed.

Fixpoint locate (p : nat->bool) (n : nat) : nat :=
  match n with
  | 0=>0
  | S k=>if p k then k else locate p k
  end.

Lemma locate_spec p n (h : exists i,i<n /\ p i=true) : locate p n<n /\ p (locate p n)=true.
Proof.
  induction n as [|n ih].
  - destruct h as [i [u _]]. lia.
  - cbn [locate]. destruct (p n) eqn:e.
    + split;[lia|exact e].
    + destruct h as [i [u v]].
      assert (i<>n) by congruence.
      assert (w : i<n) by lia.
      destruct (ih (ex_intro _ i (conj w v))) as [l t].
      split; [lia|exact t].
Qed.

Theorem sharp_law : SharpLaw.
Proof.
  intros n hn. change (2<=n) in hn.
  pose proof (special_ok n hn) as ok.
  destruct (off_top n hn) as [p h].
  split; [exact ok|]. split; [exact h|]. split; [exact (gap_law n _ ok _ p h)|].
  intros [w [dis ex]].
  set (r:=fun i => locate (fun j=>sameView n (w i) (flip special j)) n).
  assert (spec : forall i, i<successor n ->
      r i<n /\ sameView n (w i) (flip special (r i))=true).
  { intros i b. exact (locate_spec (fun j=>sameView n (w i) (flip special j)) n
       (exception_cover n hn _ (ex i b))). }
  apply (Nat.nle_succ_diag_l n). apply (proj1 (capacity_law (S n) n)).
  exists r. split;[intros i l; exact (proj1 (spec _ l))|].
  apply (proj2 (label_law _ _)). intros i j a b e. apply (dis i j a b).
  apply exact_point. intros k l.
  pose proof (proj2 (spec i a)) as z. rewrite e in z.
  rewrite (proj1 (exact_point _ _ _) z k l),(proj1 (exact_point _ _ _) (proj2 (spec j b)) k l).
  reflexivity.
Qed.

Theorem desk_law : DeskLaw.
Proof. exact (proj2 (proj2 (sharp_law five ltac:(change (2<=5);lia)))). Qed.
