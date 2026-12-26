From Stdlib Require Import Arith List Lia.
Require Import RunNames.
Import ListNotations.

Definition Row := list nat.
Definition Book := nat -> Row.
Definition Selector := Row -> nat.
Definition allRow (p : Row -> Prop) := forall xs, p xs.
Definition someRow (p : Row -> Prop) := exists xs, p xs.
Definition allBook (p : Book -> Prop) := forall f, p f.
Definition someBook (p : Book -> Prop) := exists f, p f.
Definition someSelector (p : Selector -> Prop) := exists f, p f.
Definition size (xs : Row) := length xs.
Fixpoint total (xs : Row) : nat := match xs with []=>0 | a::ys=>a+total ys end.
Definition eqR (xs ys : Row) := xs=ys.
Fixpoint below (xs ys : Row) : Prop :=
  match xs,ys with
  | [],[] => True
  | x::xx,y::yy => x<=y /\ below xx yy
  | _,_ => False
  end.
Definition bump (xs : Row) :=
  match xs with [] => [] | a::ys => S a::ys end.
Definition fill (r : nat) (xs : Row) :=
  match xs with [] => [] | a::ys => (a+(r-total xs))::ys end.
Fixpoint ways (k r : nat) {struct k} : nat :=
  match k with
  | 0 => 1
  | S h =>
    let fix go (u : nat) : nat :=
      match u with 0 => 1 | S t => ways h (S t)+go t end
    in go r
  end.
Fixpoint grant (k r i : nat) {struct k} : Row :=
  match k with
  | 0 => [r]
  | S h =>
    let fix go (u j : nat) : Row :=
      match u with
      | 0 => repeat 0 (S k)
      | S t => if Nat.ltb j (ways h (S t)) then 0::grant h (S t) j
               else bump (go t (j-ways h (S t)))
      end
    in go r i
  end.
Fixpoint rankOf (k r : nat) (xs : Row) {struct k} : nat :=
  match k with
  | 0 => 0
  | S h =>
    let fix go (u : nat) (ys : Row) : nat :=
      match u,ys with
      | 0,_ | _,[] => 0
      | S t,0::zs => rankOf h (S t) zs
      | S t,(S x)::zs => ways h (S t)+go t (x::zs)
      end
    in go r xs
  end.
Definition oneSide (p q : Prop) := p \/ q.
Definition seven := 7.
Definition eight := 8.
Definition nine := 9.
Definition price := 220.

Definition Within : nat -> nat -> Row -> Prop :=
fun k r xs => both (eqN (size xs) (successor k)) (leN (total xs) r)
.

Definition Full : nat -> nat -> Row -> Prop :=
fun k r xs => both (eqN (size xs) (successor k)) (eqN (total xs) r)
.

Definition Works : nat -> nat -> nat -> Book -> Selector -> Prop :=
fun k r m table pick => both (allN (fun i => implies (ltN i m) (Within k r (table i))))
  (allRow (fun xs => implies (Within k r xs)
    (both (ltN (pick xs) m) (below xs (table (pick xs))))))
.

Definition Possible : nat -> nat -> nat -> Prop :=
fun k r m => someBook (fun table => someSelector (fun pick => Works k r m table pick))
.

Definition ExtendLaw : Prop :=
allN (fun k => allN (fun r => allRow (fun xs => implies (Within k r xs)
  (both (Full k r (fill r xs)) (below xs (fill r xs))))))
.

Definition TightLaw : Prop :=
allN (fun k => allN (fun r => allRow (fun xs => allRow (fun ys =>
  implies (Full k r xs) (implies (Within k r ys) (implies (below xs ys) (eqR xs ys)))))))
.

Definition DecodeLaw : Prop :=
allN (fun k => allN (fun r => allN (fun i => implies (ltN i (ways k r))
  (both (Full k r (grant k r i)) (eqN (rankOf k r (grant k r i)) i)))))
.

Definition EncodeLaw : Prop :=
allN (fun k => allN (fun r => allRow (fun xs => implies (Full k r xs)
  (both (ltN (rankOf k r xs) (ways k r)) (eqR (grant k r (rankOf k r xs)) xs)))))
.

Definition BuildLaw : Prop :=
allN (fun k => allN (fun r => Works k r (ways k r) (grant k r)
  (fun xs => rankOf k r (fill r xs))))
.

Definition PriceLaw : Prop :=
allN (fun k => allN (fun r => allN (fun m => implies (Possible k r m) (leN (ways k r) m))))
.

Definition ExactLaw : Prop :=
allN (fun k => allN (fun r => allN (fun m => iffP (Possible k r m) (leN (ways k r) m))))
.

Definition FixedLaw : Prop :=
allN (fun k => allN (fun r => iffP (Possible k r one)
  (oneSide (eqN k zero) (eqN r zero))))
.

Definition DeskLaw : Prop :=
both (eqN (ways three nine) price)
  (both (Possible three nine (power eight)) (deny (Possible three nine (power seven))))
.

Lemma reflexive (xs : Row) : below xs xs.
Proof.
  induction xs as [|a xs ih];[constructor|].
  exact (conj (Nat.le_refl _) ih).
Qed.

Theorem extend_law : ExtendLaw.
Proof.
  intros k r xs [len b]. destruct xs as [|a xs];[discriminate|].
  unfold leN in b. cbn [total] in b.
  split.
  - split;[exact len|]. unfold eqN,fill. cbn [total]. lia.
  - split;[apply Nat.le_add_r|apply reflexive].
Qed.

Lemma monotone xs ys (h : below xs ys) : total xs<=total ys.
Proof.
  revert ys h. induction xs as [|a xs ih];intros [|b ys] h; try contradiction; try (apply Nat.le_0_l).
  destruct h as [u v]. apply Nat.add_le_mono;[exact u|now apply ih].
Qed.

Lemma rigid xs ys (h : below xs ys) (e : total ys<=total xs) : xs=ys.
Proof.
  revert ys h e. induction xs as [|a xs ih];intros [|b ys] h e;try contradiction;try reflexivity.
  destruct h as [x y]. pose proof (monotone xs ys y) as t.
  cbn [total] in e. f_equal;[lia|apply ih;auto;lia].
Qed.

Theorem tight_law : TightLaw.
Proof.
  intros k r xs ys [_ f] [_ s] h. apply rigid; [exact h|].
  unfold leN,eqN in *. lia.
Qed.

Lemma zero_sum k : total (repeat 0 k)=0.
Proof.
  induction k as [|k ih];[reflexivity|].
  cbn [total repeat]. exact ih.
Qed.

Lemma blank xs (e : total xs=0) : xs=repeat 0 (length xs).
Proof.
  induction xs as [|x xs ih];[reflexivity|].
  cbn [total] in e. cbn [length repeat]. f_equal; [lia|apply ih;lia].
Qed.

Lemma ways_step k r : ways (S k) (S r)=ways k (S r)+ways (S k) r.
Proof. reflexivity. Qed.

Lemma grant_step k r i : grant (S k) (S r) i =
    if Nat.ltb i (ways k (S r)) then 0::grant k (S r) i else bump (grant (S k) r (i-ways k (S r))).
Proof. reflexivity. Qed.

Lemma rank_up k r x xs : rankOf (S k) (S r) (S x::xs) = ways k (S r)+rankOf (S k) r (x::xs).
Proof. reflexivity. Qed.

Theorem decode_law : DecodeLaw.
Proof.
  intro k. induction k as [|k outer].
  - intros r i h. change (i<1) in h. assert (i=0) by lia. subst.
    repeat split;try reflexivity. change (r+0=r). lia.
  - intro r. induction r as [|r inner].
    + intros i h. change (i<1) in h. assert (i=0) by lia. subst.
      split;[split;[apply repeat_length|apply zero_sum]|reflexivity].
    + intros i h. unfold ltN in h. rewrite ways_step in h. rewrite grant_step.
      destruct (Nat.ltb i (ways k (S r))) eqn:e.
      * apply Nat.ltb_lt in e. destruct (outer _ _ e) as [[len s] eq].
        split; [split; [exact (f_equal S len)|exact s]|exact eq].
      * apply Nat.ltb_ge in e.
        destruct (inner (i-ways k (S r)) ltac:(unfold ltN;lia)) as [[len s] eq].
        destruct (grant (S k) r (i-ways k (S r))) as [|x xs];[discriminate|].
        split.
        -- split; [exact len|]. unfold eqN in *. cbn [bump total] in *. lia.
        -- cbn [bump]. rewrite rank_up,eq. unfold eqN. lia.
Qed.

Theorem encode_law : EncodeLaw.
Proof.
  intro k. induction k as [|k outer].
  - intros r xs [len s].
    destruct xs as [|x [|y ys]];try discriminate.
    change (x+0=r) in s. rewrite Nat.add_0_r in s. subst r.
    split; [exact (Nat.lt_0_succ 0)|reflexivity].
  - intro r. induction r as [|r inner].
    + intros xs [len s]. pose proof (blank _ s) as b. unfold eqN,size in len. rewrite len in b.
      split;[exact (Nat.lt_0_succ 0)|exact (eq_sym b)].
    + intros xs [len s]. destruct xs as [|[|x] ys];try discriminate.
      * assert (t : Full k (S r) ys).
        { split;[apply Nat.succ_inj;exact len|exact s]. }
        destruct (outer (S r) ys t) as [b g].
        change (both (ltN (rankOf k (S r) ys) (ways (S k) (S r)))
          (eqR (grant (S k) (S r) (rankOf k (S r) ys)) (0::ys))).
        rewrite ways_step,grant_step,(proj2 (Nat.ltb_lt _ _) b).
        split;[unfold ltN in *;lia|exact (f_equal (cons 0) g)].
      * assert (t : Full (S k) r (x::ys)).
        { split;[exact len|apply Nat.succ_inj;exact s]. }
        destruct (inner _ t) as [b g].
        rewrite rank_up,ways_step,grant_step.
        rewrite (proj2 (Nat.ltb_ge (ways k (S r)+rankOf (S k) r (x::ys)) (ways k (S r))) ltac:(lia)).
        replace (ways k (S r)+rankOf (S k) r (x::ys)-ways k (S r))
          with (rankOf (S k) r (x::ys)) by lia.
        rewrite g. split;[unfold ltN in *;lia|reflexivity].
Qed.

Theorem build_law : BuildLaw.
Proof.
  intros k r. split.
  - intros i h. destruct (proj1 (decode_law _ _ _ h)) as [l t].
    split;[exact l|]. unfold eqN,leN in *. lia.
  - intros xs h. destruct (extend_law k r xs h) as [full inc].
    destruct (encode_law _ _ _ full) as [b e]. split;[exact b|]. now rewrite e.
Qed.

Theorem price_law : PriceLaw.
Proof.
  intros k r m [table [pick [safe can]]].
  set (tag:=fun i => pick (grant k r i)).
  assert (bind : forall i, i<ways k r -> tag i<m /\ grant k r i=table (tag i)).
  { intros i h. pose proof (proj1 (decode_law k r i h)) as b.
    assert (w : Within k r (grant k r i)).
    { split;[exact (proj1 b)|]. rewrite (proj2 b). reflexivity. }
    destruct (can _ w) as [l under]. split;[exact l|].
    exact (tight_law k r _ _ b (safe _ l) under). }
  apply (proj1 (capacity_law _ _)). exists tag. split.
  - intros i h. exact (proj1 (bind _ h)).
  - apply (proj2 (label_law _ _)). intros i j hi hj e.
    assert (v : grant k r i=grant k r j).
    { rewrite (proj2 (bind _ hi)),(proj2 (bind _ hj)),e. reflexivity. }
    exact (eq_trans (eq_sym (proj2 (decode_law _ _ _ hi)))
       (eq_trans (f_equal (rankOf k r) v) (proj2 (decode_law _ _ _ hj)))).
Qed.

Theorem exact_law : ExactLaw.
Proof.
  intros k r m. split; [apply price_law|].
  intro le. set (table:=fun i=>if Nat.ltb i (ways k r) then grant k r i else repeat 0 (S k)).
  destruct (build_law k r) as [safe can]. exists table,(fun xs=>rankOf k r (fill r xs)). split.
  - intros i _. unfold table. destruct (Nat.ltb i (ways k r)) eqn:h.
    + apply safe. now apply Nat.ltb_lt.
    + split; [apply repeat_length|]. unfold leN. rewrite zero_sum. lia.
  - intros xs h. destruct (can xs h) as [b g].
    split;[exact (Nat.lt_le_trans _ _ _ b le)|].
    unfold table. rewrite (proj2 (Nat.ltb_lt _ _) b). exact g.
Qed.

Lemma pos k r : 0<ways k r.
Proof.
  revert r. induction k as [|k ih];intro r.
  - exact (Nat.lt_0_succ 0).
  - induction r as [|r inner].
    + exact (Nat.lt_0_succ 0).
    + rewrite ways_step. lia.
Qed.

Theorem fixed_law : FixedLaw.
Proof.
  intros k r. pose proof (exact_law k r one) as e. unfold iffP in *. rewrite e.
  unfold oneSide,eqN,leN,zero,one.
  destruct k as [|k],r as [|r];try (split;[lia|intro;reflexivity]).
  rewrite ways_step. pose proof (pos k (S r)). pose proof (pos (S k) r). lia.
Qed.

Theorem desk_law : DeskLaw.
Proof.
  split; [reflexivity|]. split.
  - apply (proj2 (exact_law _ _ _)). change (220<=256). lia.
  - intro h. pose proof (proj1 (exact_law _ _ _) h) as x. change (220<=128) in x. lia.
Qed.
