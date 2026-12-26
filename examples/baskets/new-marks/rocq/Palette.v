From Stdlib Require Import Arith Bool List Lia.
Require Import RunNames Lamp.
Import ListNotations.

Definition Tag := Tape -> nat.
Definition allTag (p : Tag -> Prop) := forall c, p c.
Definition someTag (p : Tag -> Prop) := exists c, p c.
Definition eqT (x y : Tape) := x = y.
Definition sameOld (x y : Tape) := map oldBit x = map oldBit y.
Fixpoint field (xs : Tape) : nat :=
  match xs with
  | [] => 0
  | once::ys => field ys
  | fresh::ys => 2 * field ys
  | spent::ys => 2 * field ys + 1
  end.
Fixpoint quiet (n i : nat) : Tape :=
  match n with
  | 0 => []
  | S k => (if Nat.eqb (i mod 2) 0 then fresh else spent) :: quiet k (i/2)
  end.
Definition leading (s : Tape) : Tape := once::s.
Definition rankRow (k i : nat) :=
  if Nat.ltb i (power (S k)) then quiet (S k) i else leading (quiet k (i - power (S k))).
Definition extra (n : nat) :=
  match n with 0 => 0 | S k => power k end.

Definition Amount : nat -> nat :=
fun n => addN (power n) (extra n)
.

Definition Space : nat -> nat -> Tag -> Prop :=
fun n slots code => allTape (fun xs => implies (eqN (size xs) n) (ltN (code xs) slots))
.

Definition Faithful : nat -> Tag -> Prop :=
fun n code => allTape (fun x => allTape (fun y => implies (eqN (size x) n)
  (implies (eqN (size y) n) (implies (sameOld x y)
    (implies (eqN (code x) (code y)) (eqT x y))))))
.

Definition LooksLike : Tag -> Tape -> Tape -> Tape -> Prop :=
fun code a b z => both (either (sameOld z a) (sameOld z b))
  (either (eqN (code z) (code a)) (eqN (code z) (code b)))
.

Definition Clean : nat -> Tag -> Prop :=
fun n code => allTape (fun p => allTape (fun s => implies (InDesk n p s)
  (allStage (fun x => allTape (fun z => implies (eqN (size z) n)
    (implies (LooksLike code (atCell p once s) (atCell p x s) z)
      (either (eqT z (atCell p once s)) (eqT z (atCell p x s)))))))))
.

Definition Disjoint : nat -> Tag -> Prop :=
fun n code => allTape (fun p => allTape (fun s => implies (InDesk n p s)
  (allTape (fun z => implies (eqN (size z) n)
    (implies (sameOld z (atCell p fresh s)) (neN (code z) (code (atCell p once s))))))))
.

Definition Good : nat -> Tag -> Prop :=
fun n code => both (Faithful n code) (Clean n code)
.

Definition Possible : nat -> nat -> Prop :=
fun n slots => someTag (fun code => both (Space n slots code) (Good n code))
.

Definition Assign : nat -> Tag :=
fun n xs => addN (choose (Visits xs) (power n) zero) (field xs)
.

Definition SplitLaw : Prop :=
allN (fun n => allTag (fun code => iffP (Good n code)
  (both (Faithful n code) (Disjoint n code))))
.

Definition PayloadLaw : Prop :=
allN (fun n => both (Faithful n field) (Space n (power n) field))
.

Definition QuietLaw : Prop :=
allN (fun n => allN (fun i => implies (ltN i (power n))
  (both (eqN (size (quiet n i)) n)
    (both (sameOld (quiet n i) (zeros n)) (eqN (field (quiet n i)) i)))))
.

Definition LowerLaw : Prop :=
allN (fun n => allN (fun slots => allTag (fun code =>
  implies (Space n slots code) (implies (Good n code) (leN (Amount n) slots)))))
.

Definition UpperLaw : Prop :=
allN (fun n => both (Space n (Amount n) (Assign n)) (Good n (Assign n)))
.

Definition RangeLaw : Prop :=
allN (fun n => allN (fun slots => iffP (Possible n slots) (leN (Amount n) slots)))
.

Definition WidthLaw : Prop :=
allN (fun k => allN (fun b =>
  iffP (Possible (successor k) (power b)) (ltN (successor k) b)))
.

Definition EmptyLaw : Prop :=
allN (fun b => Possible zero (power b))
.

Definition DeskLaw : Prop :=
both (Possible seventeen (power (successor seventeen)))
     (deny (Possible seventeen (power seventeen)))
.

Lemma width n p s x (len : InDesk n p s) : size (atCell p x s) = n.
Proof.
  unfold InDesk,eqN,atCell,size in *. rewrite length_app in *. exact len.
Qed.

Lemma different p s : ~ sameOld (atCell p once s) (atCell p fresh s).
Proof.
  unfold sameOld,atCell. rewrite !map_app. intro h.
  apply app_inv_head in h. discriminate.
Qed.

Lemma lift_old p s z (h : sameOld z (atCell p once s)) :
    exists u v, z = atCell u once v /\ sameOld u p /\ sameOld v s.
Proof.
  unfold sameOld,atCell in *. revert z h. induction p as [|x p ih]; intros [|y z] h;
    try discriminate.
  - simpl in h. destruct y; try discriminate. exists [],z. inversion h. auto.
  - cbn [app map] in h. injection h as e d.
    destruct (ih z d) as [u [v [g [a b]]]]. exists (y::u),v.
    cbn [app map]. now rewrite g,e,a.
Qed.

Lemma split_aux n c (h : Clean n c) : Disjoint n c.
Proof.
  intros p s len z hz old eq.
  assert (ne : z <> atCell p once s).
  { intro bad. subst. exact (different p s old). }
  assert (hit : forall x, oldBit x=false -> z=atCell p x s).
  { intros x hx.
    assert (e : sameOld z (atCell p x s)).
    { unfold sameOld,atCell in *. rewrite old,!map_app. cbn [map]. rewrite hx. reflexivity. }
    destruct (h p s len x z hz (conj (or_intror e) (or_introl eq))) as [b|b].
    - elim (ne b).
    - exact b. }
  pose proof (eq_trans (eq_sym (hit fresh eq_refl)) (hit spent eq_refl)) as bad.
  unfold atCell in bad. apply app_inv_head in bad. discriminate.
Qed.

Lemma split_back n c (h : Faithful n c) (sep : Disjoint n c) : Clean n c.
Proof.
  intros p s len x z hz [[old|old] [tag|tag]].
  - left. exact (h z _ hz (width n p s once len) old tag).
  - left. destruct (oldBit x) eqn:e.
    + destruct x; try discriminate. exact (h z _ hz (width n p s once len) old tag).
    + destruct (lift_old p s z old) as [u [v [d [a b]]]]. subst z.
      assert (w : InDesk n u v).
      { unfold InDesk,eqN,size,atCell in hz |- *. rewrite length_app in hz |- *. exact hz. }
      assert (link : sameOld (atCell p x s) (atCell u fresh v)).
      { unfold sameOld,atCell in *. rewrite !map_app. cbn [map]. rewrite e,a,b. reflexivity. }
      elim (sep u v w _ (width n p s x len) link (eq_sym tag)).
  - right. destruct (oldBit x) eqn:e.
    + destruct x; try discriminate. exact (h z _ hz (width n p s once len) old tag).
    + assert (link : sameOld z (atCell p fresh s)).
      { unfold sameOld,atCell in *. rewrite old,!map_app. cbn [map]. rewrite e. reflexivity. }
      elim (sep p s len z hz link tag).
  - right. exact (h z _ hz (width n p s x len) old tag).
Qed.

Theorem split_law : SplitLaw.
Proof.
  intros n c. split; intros [f e]; split; try assumption.
  - apply split_aux; assumption.
  - apply split_back; assumption.
Qed.

Lemma payload_inj x y (h : sameOld x y) (e : field x = field y) : x=y.
Proof.
  unfold sameOld in *. revert y h e.
  induction x as [|a x ih]; intros [|b y] h e; try discriminate; try reflexivity.
  cbn [map] in h. injection h as ab tail.
  destruct a,b; try discriminate; cbn [field] in e; try lia; f_equal; apply ih; auto; lia.
Qed.

Lemma bound (xs : Tape) : field xs < power (length xs) /\
    (Visits xs=true -> 2*(field xs+1) <= power (length xs)).
Proof.
  unfold power. induction xs as [|a xs [lo hi]].
  - split; [exact (Nat.lt_0_succ 0)|discriminate].
  - cbn [length]. rewrite Nat.pow_succ_r by lia. destruct a; cbn [field].
    + split; [lia|]. intro h. change (Visits xs=true) in h. specialize (hi h). lia.
    + split; [lia|intros;lia].
    + split; [lia|]. intro h. change (Visits xs=true) in h. specialize (hi h). lia.
Qed.

Theorem payload_law : PayloadLaw.
Proof.
  intro n. split.
  - intros a b _ _ h e. exact (payload_inj a b h e).
  - intros x hx. unfold eqN,size in hx. subst. exact (proj1 (bound x)).
Qed.

Theorem quiet_law : QuietLaw.
Proof.
  unfold QuietLaw,allN,implies,ltN,both,eqN,size,sameOld,zeros,power.
  intro n. induction n as [|k ih]; intros i h.
  - change (i<1) in h. assert (i=0) by lia. subst. repeat split; reflexivity.
  - rewrite Nat.pow_succ_r in h by lia.
    assert (hi : i/2 < 2^k) by (apply Nat.Div0.div_lt_upper_bound; lia).
    destruct (ih (i/2) hi) as [a [b c]].
    cbn [quiet repeat length map]. rewrite a,b.
    pose proof (Nat.div_mod i 2 ltac:(lia)) as div.
    pose proof (Nat.mod_upper_bound i 2 ltac:(lia)) as md.
    destruct (Nat.eqb (i mod 2) 0) eqn:e; cbn [field]; rewrite c.
    + apply Nat.eqb_eq in e. repeat split;try reflexivity;lia.
    + apply Nat.eqb_neq in e. repeat split;try reflexivity;lia.
Qed.

Lemma rank_len k i (h : i<Amount (S k)) : size (rankRow k i)=S k.
Proof.
  change (i < power (S k) + power k) in h.
  unfold rankRow. destruct (Nat.ltb i (power (S k))) eqn:b.
  - apply Nat.ltb_lt in b. exact (proj1 (quiet_law _ _ b)).
  - apply Nat.ltb_ge in b.
    change (S (size (quiet k (i-power (S k))))=S k). apply f_equal.
    apply (proj1 (quiet_law k (i-power (S k)) ltac:(unfold ltN;lia))).
Qed.

Lemma cross_rank c k i j (sep : Disjoint (S k) c)
    (hi : i < power (S k)) (hj : j < power k) :
    c (quiet (S k) i) <> c (leading (quiet k j)).
Proof.
  destruct (quiet_law _ _ hi) as [len [old _]].
  destruct (quiet_law _ _ hj) as [l [w _]].
  apply (sep [] (quiet k j) (f_equal S l) _ len).
  unfold sameOld,zeros,atCell in *. rewrite old. cbn [app repeat map]. now rewrite w.
Qed.

Lemma rank_inj c k (g : Good (S k) c) :
    Separate (Amount (S k)) (fun i => c (rankRow k i)).
Proof.
  pose proof (proj2 (proj1 (split_law _ _) g)) as sep.
  intros i j hi hj eq.
  change (i < power (S k) + power k) in hi.
  change (j < power (S k) + power k) in hj.
  unfold eqN,rankRow in eq. unfold eqN.
  destruct (Nat.ltb i (power (S k))) eqn:a, (Nat.ltb j (power (S k))) eqn:b;
    (apply Nat.ltb_lt in a || apply Nat.ltb_ge in a);
    (apply Nat.ltb_lt in b || apply Nat.ltb_ge in b).
  - destruct (quiet_law _ _ a) as [l [x u]]. destruct (quiet_law _ _ b) as [m [y v]].
    pose proof (proj1 g _ _ l m (eq_trans x (eq_sym y)) eq) as E.
    exact (eq_trans (eq_sym u) (eq_trans (f_equal field E) v)).
  - elim (cross_rank c k i (j-power (S k)) sep a ltac:(lia) eq).
  - elim (cross_rank c k j (i-power (S k)) sep b ltac:(lia) (eq_sym eq)).
  - destruct (quiet_law k (i-power (S k)) ltac:(unfold ltN;lia)) as [l [x u]].
    destruct (quiet_law k (j-power (S k)) ltac:(unfold ltN;lia)) as [m [y v]].
    assert (e : i-power (S k) = j-power (S k)).
    { pose proof (proj1 g (leading (quiet k (i-power (S k)))) (leading (quiet k (j-power (S k))))
         (f_equal S l) (f_equal S m) (f_equal (cons true) (eq_trans x (eq_sym y))) eq) as E.
      exact (eq_trans (eq_sym u) (eq_trans (f_equal field E) v)). }
    lia.
Qed.

Theorem lower_law : LowerLaw.
Proof.
  intros [|k] slots c fits g.
  - specialize (fits [] eq_refl). change (1<=slots). unfold ltN in fits. lia.
  - apply (proj1 (capacity_law _ _)).
    exists (fun i => c (rankRow k i)). split.
    + intros i h. exact (fits _ (rank_len k i h)).
    + apply (proj2 (label_law _ _)). apply rank_inj. exact g.
Qed.

Lemma visits_eq x y (h : sameOld x y) : Visits x=Visits y.
Proof.
  unfold sameOld in h. revert y h. induction x as [|a x ih]; intros [|b y] h;
    try discriminate; try reflexivity.
  cbn [map] in h. injection h as e tail.
  change (flipB (oldBit a) (Visits x)=flipB (oldBit b) (Visits y)). now rewrite e,(ih y tail).
Qed.

Lemma switch p s : Visits (atCell p once s) = negb (Visits (atCell p fresh s)).
Proof.
  induction p as [|y p ih].
  - change (flipB true (Visits s)=negb (flipB false (Visits s))).
    destruct (Visits s); reflexivity.
  - change (flipB (oldBit y) (Visits (atCell p once s)) =
      negb (flipB (oldBit y) (Visits (atCell p fresh s)))).
    rewrite ih. destruct (oldBit y),(Visits (atCell p fresh s)); reflexivity.
Qed.

Lemma fits_assign n : Space n (Amount n) (Assign n).
Proof.
  intros x hx. unfold eqN,size in hx. unfold ltN,Assign,Amount,addN,choose,zero.
  destruct (bound x) as [lo hi]. rewrite hx in lo,hi.
  destruct (Visits x) eqn:e; [|lia]. specialize (hi eq_refl).
  destruct n.
  - destruct x;discriminate.
  - cbn [extra]. unfold power in *. rewrite Nat.pow_succ_r in hi by lia. lia.
Qed.

Theorem upper_law : UpperLaw.
Proof.
  intro n. split; [apply fits_assign|]. apply (proj2 (split_law _ _)). split.
  - intros a b _ _ eq tag. unfold eqN,Assign,addN in tag. rewrite (visits_eq _ _ eq) in tag.
    apply (payload_inj a b eq). lia.
  - intros p s len z hz eq tag.
    pose proof (proj2 (payload_law n) z hz) as lo.
    pose proof (proj2 (payload_law n) _ (width n p s once len)) as hi.
    unfold ltN in lo,hi. unfold Assign,addN,choose,zero in tag.
    rewrite (visits_eq _ _ eq),switch in tag.
    destruct (Visits (atCell p fresh s)); cbn [negb] in tag; lia.
Qed.

Theorem range_law : RangeLaw.
Proof.
  intros n slots. split.
  - intros [c [s g]]. exact (lower_law n slots c s g).
  - intro h. exists (Assign n). split.
    + intros x e. exact (Nat.lt_le_trans _ _ _ (proj1 (upper_law n) x e) h).
    + exact (proj2 (upper_law n)).
Qed.

Theorem width_law : WidthLaw.
Proof.
  intros k b. unfold iffP.
  pose proof (range_law (S k) (power b)) as r. unfold iffP in r.
  unfold successor. rewrite r.
  change (2^(S k)+2^k <= 2^b <-> S k < b).
  split.
  - intro h. destruct (Nat.le_gt_cases b (S k)) as [le|gt]; [|exact gt].
    pose proof (Nat.pow_le_mono_r 2 b (S k) ltac:(lia) le).
    assert (2^k<>0) by (apply Nat.pow_nonzero;lia). lia.
  - intro h. apply Nat.le_trans with (2^(S (S k))).
    + pose proof (Nat.pow_le_mono_r 2 k (S k) ltac:(lia) ltac:(lia)).
      rewrite (Nat.pow_succ_r 2 (S k)) by lia. lia.
    + apply Nat.pow_le_mono_r;lia.
Qed.

Theorem empty_law : EmptyLaw.
Proof.
  intro b. apply (proj2 (range_law _ _)).
  change (1<=2^b). pose proof (Nat.pow_nonzero 2 b ltac:(lia)). lia.
Qed.

Theorem desk_law : DeskLaw.
Proof.
  split.
  - exact (proj2 (width_law 16 18) (Nat.lt_succ_diag_r 17)).
  - intro h. exact (Nat.lt_irrefl 17 (proj1 (width_law 16 17) h)).
Qed.
