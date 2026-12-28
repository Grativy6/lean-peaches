From Stdlib Require Import NArith List Bool Lia PeanoNat.
Require Import Layouts Candidates Inspect SmallMessages StarLabels ThreeMarks PrivateLabels Sunflower EveryVoice CountPetals.
Import ListNotations.
Open Scope N_scope.
Local Opaque grid designs winners maximal quartets rows.


(* Known pool u. Some x adds one complete, unmarked observer row. *)
Definition Possible (u:N) (r:option N) (xs:list N) :=
  Minimum 4 xs /\ pool xs=u /\ forall x,r=Some x -> In x xs.

(* Messages need only fit for possible input histories. *)
Definition Fits (u:N) (r:option N) (slots:nat) :=
  exists send:list N -> nat, exists read:nat->list N,
    forall xs, Possible u r xs -> (send xs < slots)%nat /\ SameTeam xs (read (send xs)).
Definition identify (xs:list N) : Code :=
  (pool xs,match xs with x::y::_=>N.land x y | _=>0 end).

Theorem pool_law (xs ys:list N) (e:SameTeam xs ys) : pool xs=pool ys.
Proof.
  apply N.le_antisymm.
  - exact (Sunflower.shrink_law _ _ (PrivateLabels.monotone_law _ _ (fun x=>proj1 (e x)))).
  - exact (Sunflower.shrink_law _ _ (PrivateLabels.monotone_law _ _ (fun x=>proj2 (e x)))).
Qed.
Theorem source_law (u:N) (r:option N) (t:Code) (i:In t (choices u r)) :
    Possible u r (rows t).
Proof.
  apply choices_law in i. destruct i as [k [e a]].
  destruct (sound_law 4 t (proj1 (forallb_forall _ _) pass4_law t k)) as [m [p _]].
  exact (conj m (conj (eq_trans p e) a)).
Qed.

Theorem read_law (u:N) (r:option N) (xs:list N) (a:Possible u r xs) :
    In (identify xs) (choices u r) /\ SameTeam xs (rows (identify xs)).
Proof.
  destruct a as [m [p h]].
  destruct (proj1 (proj2 (proj2 (proj2 quartets_law))) xs m) as [t [i e]].
  pose proof (proj1 (forallb_forall _ _) pass4_law t i) as cert.
  pose proof (eq_trans (pool_law _ _ e) (proj1 (proj2 (sound_law 4 t cert)))) as eq.
  assert (key:identify xs=t).
  { pose proof (proj1 (proj1 m)) as nd. pose proof (proj1 (proj2 (proj2 m))) as len.
    destruct xs as [|x [|y ys]];try discriminate.
    assert (ne:x<>y) by (inversion nd as [|? ? miss _];subst;intros ->;apply miss;left;reflexivity).
    pose proof (CountPetals.identify_law 4 t cert x y
      (proj1 (e x) (or_introl eq_refl)) (proj1 (e y) (or_intror (or_introl eq_refl))) ne) as core.
    unfold identify. rewrite eq,core. symmetry. apply surjective_pairing. }
  rewrite key. split.
  - apply choices_law. split. exact i. split. exact (eq_trans (eq_sym eq) p).
    intros x z. apply (proj1 (e x)),h,z.
  - exact e.
Qed.

Theorem budget_law (u:N) (r:option N) (s:nat) :
   Fits u r s <-> (length (choices u r) <= s)%nat.
Proof.
  split.
  - intros [send [read correct]].
    apply (capacity_law _ (SmallMessages.distinct_law u r) (fun t=>send (rows t)) s).
    + intros t i. exact (proj1 (correct _ (source_law u r t i))).
    + intros t q i j eq.
      pose proof (proj2 (correct _ (source_law u r t i))) as a.
      pose proof (proj2 (correct _ (source_law u r q j))) as b.
      rewrite eq in a. apply (proj2 (proj2 (proj2 (proj2 quartets_law))) t q).
      * exact (proj1 (proj1 (choices_law _ _ _) i)).
      * exact (proj1 (proj1 (choices_law _ _ _) j)).
      * intros x. exact (iff_trans (a x) (iff_sym (b x))).
  - intros h. exists (fun xs=>pos (identify xs) (choices u r)).
    exists (fun j=>match nth_error (choices u r) j with Some t=>rows t | None=>[] end).
    intros xs a. destruct (read_law _ _ _ a) as [i e].
    destruct (position_law _ _ i) as [b v]. split. lia. rewrite v. exact e.
Qed.

Theorem bits_law (u:N) (b:nat) :
  Fits u None (2^b)%nat <-> (multiplicity u<=2^b)%nat.
Proof. rewrite budget_law,bare_law. reflexivity. Qed.
Theorem five_law (u:N) (b:nat) (h:multiplicity u=5%nat) :
  Fits u None (2^b)%nat <-> (3<=b)%nat.
Proof. rewrite bits_law,h,width_law. reflexivity. Qed.
Theorem one_law (u:N) (h:multiplicity u=1%nat) : Fits u None (2^0)%nat.
Proof. rewrite bits_law,h. reflexivity. Qed.
Theorem observer_law (u:N) (b:nat) (x:N) (h:multiplicity u=5%nat)
    (known:exists xs, Possible u (Some x) xs) :
    Fits u (Some x) (2^b)%nat <-> (1<=b)%nat.
Proof.
  destruct known as [xs p].
  destruct (proj1 (choices_law _ _ _) (proj1 (read_law _ _ _ p))) as [i [e k]].
  pose proof (local_law _ i (eq_trans (f_equal multiplicity e) h) x (k x eq_refl)) as d.
  rewrite e in d. rewrite budget_law,d,pair_law. reflexivity.
Qed.

Theorem fixed_law (u:N) (xs:list N) (p:Possible u None xs) :
  (flag (identify xs)<8)%nat /\
  SameTeam xs (match back u (flag (identify xs)) with Some t=>rows t | None=>[] end).
Proof.
  destruct (read_law _ _ _ p) as [i e]. apply choices_law in i.
  destruct i as [j [u0 _]]. destruct (decode_law _ j) as [b h].
  rewrite u0 in h. rewrite h. exact (conj b e).
Qed.

Theorem all_pools_law (b:nat) :
    (forall u,Fits u None (2^b)%nat) <-> (3<=b)%nat.
Proof.
  split.
  - intros h. apply (proj1 (five_law 447 b (ltac:(vm_compute;reflexivity)))). exact (h 447).
  - intros h u. exists (fun xs=>flag (identify xs)).
    exists (fun c=>match back u c with Some t=>rows t | None=>[] end).
    intros xs p. destruct (fixed_law u xs p) as [bound e].
    split. exact (Nat.lt_le_trans _ _ _ bound (Nat.pow_le_mono_r 2 3 b (ltac:(lia)) h)). exact e.
Qed.
