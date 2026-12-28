From Stdlib Require Import Arith Lia.
Require Import BlindReview.

(* The Blind Review • The Same B
   The complete vocabulary used by common/Review.terms. *)
Definition someN (p : nat -> Prop) : Prop := exists x, p x.
Definition everyN (p : nat -> Prop) : Prop := forall x, p x.
Definition someCode (p : (nat -> nat) -> Prop) : Prop := exists x, p x.
Definition everyCode (p : (nat -> nat) -> Prop) : Prop := forall x, p x.
Definition someTest (p : (nat -> nat -> bool) -> Prop) : Prop := exists x, p x.
Definition everyTag (p : (nat -> nat -> nat) -> Prop) : Prop := forall x, p x.
Definition leN (x y : nat) : Prop := x <= y.
Definition ltN (x y : nat) : Prop := x < y.
Definition eqN (x y : nat) : Prop := x = y.
Definition plusN (x y : nat) : nat := x + y.
Definition minusN (x y : nat) : nat := x - y.
Definition timesN (x y : nat) : nat := x * y.
Definition quotN (x y : nat) : nat := x / y.
Definition both (p q : Prop) : Prop := p /\ q.
Definition either (p q : Prop) : Prop := p \/ q.
Definition implies (p q : Prop) : Prop := p -> q.
Definition denied (p : Prop) : Prop := ~p.
Definition iffP (p q : Prop) : Prop := p <-> q.
Definition isYes (b : bool) : Prop := b = true.

Definition Occupied : nat -> nat -> nat -> nat -> Prop :=
fun n r i j =>
  someN (fun d =>
    both (leN 1 d)
    (both (ltN d r)
    (either (eqN (plusN j d) i) (eqN (plusN j d) (plusN n i)))))
.

Definition Review : nat -> nat -> nat -> nat -> Prop :=
fun n r u v =>
  someCode (fun a => someCode (fun b => someTest (fun check =>
    both (everyN (fun i => implies (ltN i n) (ltN (a i) u)))
    (both (everyN (fun j => implies (ltN j n) (ltN (b j) v)))
    (everyN (fun i => everyN (fun j =>
      implies (ltN i n) (implies (ltN j n)
      (implies (denied (Occupied n r i j))
        (iffP (isYes (check (a i) (b j))) (eqN i j)))))))))))
.

Definition Budget : nat -> nat -> nat -> nat -> Prop :=
fun n r u v =>
  both (leN n (timesN u (quotN n (minusN (plusN n 1) r))))
       (leN n (timesN v (quotN n (minusN (plusN n 1) r))))
.

Definition MinimumLaw : Prop :=
everyN (fun n => everyN (fun r => everyN (fun u => everyN (fun v =>
  implies (leN 2 r) (implies (leN r n)
    (iffP (Review n r u v) (Budget n r u v)))))))
.

Definition SameB : nat -> nat -> nat -> nat -> Prop :=
fun e x f y =>
  both (eqN e f) (eqN x y)
.

Definition Accurate : (nat -> nat -> nat) -> (nat -> nat -> nat) -> Prop :=
fun leftCode rightCode =>
  everyN (fun e => everyN (fun x => everyN (fun f => everyN (fun y =>
    iffP (eqN (leftCode e x) (rightCode f y)) (SameB e x f y)))))
.

Definition Aligned : (nat -> nat -> nat) -> (nat -> nat -> nat) -> Prop :=
fun leftCode rightCode =>
  both (everyN (fun e => everyN (fun x => eqN (leftCode e x) (rightCode e x))))
       (everyN (fun e => everyN (fun x => everyN (fun f => everyN (fun y =>
         implies (eqN (leftCode e x) (leftCode f y)) (SameB e x f y))))))
.

Definition NamingLaw : Prop :=
everyTag (fun leftCode => everyTag (fun rightCode =>
  iffP (Accurate leftCode rightCode) (Aligned leftCode rightCode)))
.

Definition Joined : (nat -> nat) -> nat -> nat -> nat -> nat -> nat -> nat -> Prop :=
fun nextName a e x f y c =>
  both (eqN (nextName a) x) (both (SameB e x f y) (eqN (nextName y) c))
.

Definition Chain : (nat -> nat) -> nat -> nat -> nat -> nat -> nat -> nat -> Prop :=
fun nextName a e x f y c =>
  someN (fun draw => someN (fun middle =>
    both (eqN e draw) (both (eqN f draw)
    (both (eqN x middle) (both (eqN y middle)
    (both (eqN (nextName a) middle) (eqN (nextName middle) c)))))))
.

Definition JoinLaw : Prop :=
everyCode (fun nextName => everyN (fun a =>
  everyN (fun e => everyN (fun x => everyN (fun f => everyN (fun y => everyN (fun c =>
    iffP (Joined nextName a e x f y c) (Chain nextName a e x f y c))))))))
.

Definition Pack : nat -> nat -> nat :=
fun e x => plusN (timesN (plusN e x) (plusN e x)) x
.

Definition CheckOffer : nat -> nat -> nat -> nat -> nat -> Prop :=
fun e x raw d z =>
  both (SameB e x d z) (eqN (Pack d z) raw)
.

Definition OfferLaw : Prop :=
everyN (fun e => everyN (fun x => everyN (fun f => everyN (fun y =>
  everyN (fun d => everyN (fun z =>
    iffP (CheckOffer e x (Pack f y) d z)
         (both (SameB e x f y) (SameB e x d z))))))))
.

Definition Fuse : (nat -> nat) -> nat -> nat -> nat -> nat -> nat -> nat -> nat -> nat -> Prop :=
fun nextName a e x raw y c d z =>
  both (eqN (nextName a) x)
       (both (CheckOffer e x raw d z) (eqN (nextName y) c))
.

Definition FusionLaw : Prop :=
everyCode (fun nextName => everyN (fun a =>
  everyN (fun e => everyN (fun x => everyN (fun f => everyN (fun y => everyN (fun c =>
    everyN (fun d => everyN (fun z =>
      iffP (Fuse nextName a e x (Pack f y) y c d z)
           (both (Chain nextName a e x f y c) (SameB e x d z)))))))))))
.

(* Compare the actual propositions for every input, not just their answers. *)
Theorem same_protocol n r u v : Review n r u v <-> Protocol n r u v.
Proof. reflexivity. Qed.

Theorem minimum_law : MinimumLaw.
Proof. intros n r u v H R. exact (review_iff n r u v H R). Qed.

Theorem occurrence e x f y : SameB e x f y <-> (e,x) = (f,y).
Proof.
  unfold SameB, both, eqN. split.
  - intros [-> ->]. reflexivity.
  - intro h. inversion h. auto.
Qed.

Theorem naming_law : NamingLaw.
Proof.
  unfold NamingLaw, everyTag, iffP, Accurate, Aligned, everyN, implies,
         SameB, eqN, both. intros L R. split.
  - intro correct.
    assert (same : forall e x, L e x = R e x).
    { intros. apply correct. auto. }
    split; [exact same|].
    intros e x f y collision. apply correct. rewrite collision. apply same.
  - intros [same inj] e x f y. rewrite <- same. split.
    + apply inj.
    + intros [-> ->]. reflexivity.
Qed.

Theorem join_law : JoinLaw.
Proof.
  unfold JoinLaw, everyCode, everyN, iffP, Joined, Chain, SameB, someN, both, eqN.
  intros g a e x f y c. split.
  - intros [A [[E B] C]]. subst f. subst y. exists e,x. auto 8.
  - intros [d [b [E [F [X [Y [A C]]]]]]]. subst. auto.
Qed.

Theorem checked_chain L R (ok : Aligned L R) (g : nat -> nat) a e x f y c :
   (g a = x /\ L e x = R f y /\ g y = c) <-> Chain g a e x f y c.
Proof.
  pose proof (proj2 (naming_law L R) ok e x f y) as names.
  change (L e x = R f y <-> SameB e x f y) in names.
  rewrite names. exact (join_law g a e x f y c).
Qed.

Theorem different_draw :
    S 0 = 1 /\ S 1 = 2 /\ ~ Chain S 0 17 1 18 1 2.
Proof.
  repeat split. intros H.
  destruct (proj2 (join_law S 0 17 1 18 1 2) H) as [_ [[no _] _]].
  discriminate no.
Qed.

Theorem split_middle : ~ Chain (fun x => (x+1) mod 5) 0 17 1 17 3 4.
Proof.
  intro H.
  destruct (proj2 (join_law _ _ _ _ _ _ _) H) as [_ [[_ no] _]].
  discriminate no.
Qed.

(* The left uses two fields. The right uses one number. A third party
   supplies any proposed meeting point d,z, with no honesty assumption. *)
Lemma pack_iff e x f y : Pack e x = Pack f y <-> SameB e x f y.
Proof.
  unfold Pack, timesN, plusN, SameB, both, eqN.
  split; [|intros [-> ->]; reflexivity].
  intro h.
  assert (diag : e+x=f+y).
  { destruct (Nat.lt_trichotomy (e+x) (f+y)) as [lt|[eq|gt]]; try assumption.
    - assert (sq := Nat.mul_le_mono (S (e+x)) (f+y) (S (e+x)) (f+y) lt lt). nia.
    - assert (sq := Nat.mul_le_mono (S (f+y)) (e+x) (S (f+y)) (e+x) gt gt). nia. }
  rewrite diag in h. lia.
Qed.

Theorem offer_law : OfferLaw.
Proof.
  unfold OfferLaw, everyN, iffP, CheckOffer, both, eqN.
  intros e x f y d z. rewrite pack_iff.
  unfold SameB, both, eqN. intuition congruence.
Qed.

Theorem offer_exists e x f y :
    (exists d z, CheckOffer e x (Pack f y) d z) <-> SameB e x f y.
Proof.
  split.
  - intros [d [z h]]. exact (proj1 (proj1 (offer_law e x f y d z) h)).
  - intro h. exists e,x. apply (proj2 (offer_law e x f y e x)).
    split; [exact h|]. split; reflexivity.
Qed.

Theorem raw_iff e x raw :
    (exists d z, CheckOffer e x raw d z) <-> Pack e x = raw.
Proof.
  unfold CheckOffer, SameB, both, eqN. split.
  - intros [d [z [[-> ->] h]]]. exact h.
  - intros h. exists e,x. auto.
Qed.

(* Conjunction of the local verdicts with the checked offer is exactly
   a chain at one occurrence and the correct proposed witness. *)
Theorem fusion_law : FusionLaw.
Proof.
  intros g a e x f y c d z.
  change ((g a = x /\ CheckOffer e x (Pack f y) d z /\ g y = c) <->
          (Chain g a e x f y c /\ SameB e x d z)).
  assert (offer : CheckOffer e x (Pack f y) d z <-> (SameB e x f y /\ SameB e x d z))
    by exact (offer_law e x f y d z).
  assert (link : (g a = x /\ SameB e x f y /\ g y = c) <-> Chain g a e x f y c)
    by exact (join_law g a e x f y c).
  rewrite offer, <- link. tauto.
Qed.

Theorem example_keys : Pack 17 1 = 325 /\ Pack 18 1 = 362.
Proof. split; reflexivity. Qed.

Theorem no_fake_join d z : ~ Fuse S 0 17 1 362 1 2 d z.
Proof.
  intro yes. apply (proj2 (proj2 different_draw)).
  exact (proj1 (proj1 (fusion_law S 0 17 1 18 1 2 d z) yes)).
Qed.
