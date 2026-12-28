From Stdlib Require Import Arith Bool List Lia.
Require Import RunNames Retired CompleteTable Keep Roof Window Faces Radius Count Seven Courier Divider Seal.
Require Import LineItems Shortest Interval Position Quotes Routing Panel Grants Calibration.
Import ListNotations.
Require Import Columns Omissions Edges Bill Frontier Direct.
Require Import Switch TwoStates ThirtyOne Sight Mirror ModePairs.
Definition slow:=228.
Definition fast:=184.
Definition buy (label:bool) slots lists cost :=
  exists n,n<=lists /\ exists f q,recorded reserve reserve 42 n f /\ tests n f q label slots /\
    bill n (q false)+bill n (q true)<=cost.

Definition FullPriceLaw : Prop :=
allB (fun label => allN (fun slots => allN (fun n => allN (fun cost =>
   implies (ltN fourteen slots) (iffP (buy label slots n cost)
     (eitherBits (both (leN seven n) (leN slow cost))
                 (both (leN eight n) (leN fast cost))))))))
.

Definition DeviceLaw : Prop :=
allB (fun label => allN (fun cost =>
    both (iffP (buy label (power four) seven cost) (leN slow cost))
         (iffP (buy label (power four) eight cost) (leN fast cost))))
.

Definition BoundLaw : Prop :=
allN (fun n => allPanels (fun f => allQueries (fun q => allB (fun label =>
   implies (recorded reserve reserve fortyTwo n f)
     (implies (tests n f q label (power four))
       (both (leN ninetyTwo (bill n (q off))) (leN ninetyTwo (bill n (q lit)))))))))
.

Definition SafeLaw : Prop :=
allN (fun slots => allB (fun label =>
  both (tests seven (truth Short) (twice (ask Short)) label slots)
       (tests eight (truth Cheap) (twice (ask Cheap)) label slots)))
.

Lemma universal n f q label slots (ok:Detect 42 15 15 n f q) :
    tests n f (twice q) label slots.
Proof.
  intros g _ h. apply (proj2 (usable_law _ _)).
  intros i j x y b d mode eq.
  exact (duplicate_law n f q label ok i j x y b d mode (h _ _ x y b d mode eq)).
Qed.
Theorem safe_law : SafeLaw.
Proof.
  intros slots label. split.
  - exact (universal 7 _ _ label slots (proj1 (proj2 Frontier.short_law))).
  - exact (universal 8 _ _ label slots (proj1 (proj2 cheap_law))).
Qed.

Theorem full_price_law : FullPriceLaw.
Proof.
  intros label slots n c spare.
  change (buy label slots n c <->(7<=n /\ 228<=c) \/ (8<=n /\ 184<=c)).
  split.
  - intros [j [l [f [q [r [h fee]]]]]].
    pose proof (proj1 (spare_law j f q label slots spare r) h)as exposed.
    assert (need:forall b,7<=j /\ 92<=bill j (q b) /\ (j<=7->114<=bill j (q b))).
    { intro b. split.
      - exact (Edges.ceiling_law j f (q b) r (section_law _ _ _ _ exposed b)).
      - exact (bill_law j f (q b) r (section_law _ _ _ _ exposed b)). }
    pose proof (need false). pose proof (need true). lia.
  - intros [[l c1]|[l c2]].
    + exists 7. split. exact l. exists (truth Short),(twice (ask Short)).
      split. exact (proj1 Frontier.short_law). split. exact(proj1 (safe_law slots label)).
      change(bill 7 (ask Short)+bill 7 (ask Short)<=c).
      assert(e:bill 7 (ask Short)=114)by exact(proj2 (proj2 Frontier.short_law)). lia.
    + exists 8. split. exact l. exists (truth Cheap),(twice (ask Cheap)).
      split. exact (proj1 cheap_law). split. exact(proj2 (safe_law slots label)).
      change(bill 8 (ask Cheap)+bill 8 (ask Cheap)<=c).
      assert(e:bill 8 (ask Cheap)=92)by exact(proj2 (proj2 cheap_law)). lia.
Qed.
Theorem device_law : DeviceLaw.
Proof.
  intros label c.
  pose proof (full_price_law label (power 4) 7 c ltac:(change(14<16);lia))as h.
  pose proof (full_price_law label (power 4) 8 c ltac:(change(14<16);lia))as u.
  change (buy label (power 4) 7 c <->(7<=7 /\ 228<=c) \/ (8<=7 /\ 184<=c))in h.
  change (buy label (power 4) 8 c <->(7<=8 /\ 228<=c) \/ (8<=8 /\ 184<=c))in u.
  change ((buy label (power 4) 7 c <-> 228<=c) /\ (buy label (power 4) 8 c <->184<=c)).
  rewrite h,u. lia.
Qed.
Theorem bound_law : BoundLaw.
Proof.
  intros n f q label r h.
  pose proof (proj1 (spare_law n f q label (power 4) ltac:(change(14<16);lia) r) h)as sep.
  split.
  - exact (proj1 (bill_law _ _ _ r (section_law _ _ _ _ sep false))).
  - exact (proj1 (bill_law _ _ _ r (section_law _ _ _ _ sep true))).
Qed.
