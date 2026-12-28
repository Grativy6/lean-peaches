From Stdlib Require Import NArith List Bool Lia PeanoNat.
Require Import Layouts Candidates Inspect SmallMessages.
Import ListNotations.
Open Scope N_scope.


(* The bit for Xi has value 2^(i-1). With five candidates the unique
   winning five meets each core in one label. Known singletons use 0. *)
Definition spot (t:Code) :=
  if Nat.eqb (multiplicity (fst t)) 1 then 0 else N.land (snd t) (hd 0 (hits (fst t))).
Definition paint (x:N) : nat :=
  if N.eqb x 2 || N.eqb x 256 then 1%nat else if N.eqb x 4 then 2%nat else
  if N.eqb x 16 then 3%nat else if N.eqb x 64 then 4%nat else if N.eqb x 128 then 5%nat else
  if N.eqb x 512 then 6%nat else if N.eqb x 1024 then 7%nat else 0%nat.
Definition flag (t:Code) := paint (spot t).
Definition back (u:N) (c:nat) := find (fun t=>Nat.eqb (flag t) c) (choices u None).
Definition good (t:Code) :=
  let m:=multiplicity (fst t) in
  ((Nat.eqb m 1 && N.eqb (spot t) 0) ||
    (Nat.eqb m 5 && (Nat.eqb (length (hits (fst t))) 1 && Nat.eqb (weight (spot t)) 1))) &&
  (Nat.ltb (flag t) 8 && match back (fst t) (flag t) with
                        | Some r=>if eqCode r t then true else false
                        | None=>false end).

Theorem table_law : forallb good quartets=true.
Proof. vm_compute. reflexivity. Qed.

Definition localTest (t:Code) := Nat.eqb (multiplicity (fst t)) 1 ||
  forallb (fun x=>Nat.eqb (length (choices (fst t) (Some x))) 2) (rows t).
Theorem local_table_law : forallb localTest quartets=true.
Proof. vm_compute. reflexivity. Qed.

(* A label tag is fixed before the pool is known. The receiver still knows the pool. *)
Definition Palette (s:nat) := exists f:N->nat,
   (forall t,In t quartets -> (f (spot t)<s)%nat) /\
   (forall t r,In t quartets -> In r quartets -> fst t=fst r -> f (spot t)=f (spot r) -> t=r).
Definition clique : list N := [1;2;4;16;64;128;512;1024].
Definition witnessPools : list N := [447;831;955;958;1003;1006;1151;1530;1914;2033].
Definition offers (u a:N) := existsb (fun t=>N.eqb (spot t) a) (choices u None).
Definition meet (a b:N) := existsb (fun u=>offers u a && offers u b) witnessPools.
Theorem clique_law : NoDup clique /\ length clique=8%nat /\
    forallb (fun a=>forallb (meet a) clique) clique=true.
Proof.
  split.
  - unfold clique. repeat (constructor;[simpl;intuition discriminate|]). constructor.
  - vm_compute. split;reflexivity.
Qed.

Local Opaque quartets hits rows choices multiplicity spot flag clique witnessPools.

Theorem mode_law (t:Code) (i:In t quartets) :
  (multiplicity (fst t)=1%nat /\ spot t=0) \/
  (multiplicity (fst t)=5%nat /\ length (hits (fst t))=1%nat /\ weight (spot t)=1%nat).
Proof.
  pose proof (proj1 (forallb_forall _ _) table_law t i) as h.
  unfold good in h. apply andb_true_iff in h. destruct h as [h _].
  rewrite orb_true_iff in h. repeat rewrite andb_true_iff in h.
  repeat rewrite Nat.eqb_eq in h. rewrite N.eqb_eq in h. exact h.
Qed.
Theorem decode_law (t:Code) (i:In t quartets) :
  (flag t<8)%nat /\ back (fst t) (flag t)=Some t.
Proof.
  pose proof (proj1 (forallb_forall _ _) table_law t i) as h.
  unfold good in h. apply andb_true_iff in h. destruct h as [_ h].
  apply andb_true_iff in h. destruct h as [a b]. split. apply Nat.ltb_lt. exact a.
  destruct (back (fst t) (flag t)) as [r|];try discriminate.
  destruct (eqCode r t);congruence.
Qed.

Theorem local_law (t:Code) (i:In t quartets) (m:multiplicity (fst t)=5%nat)
    (x:N) (j:In x (rows t)) : length (choices (fst t) (Some x))=2%nat.
Proof.
  pose proof (proj1 (forallb_forall _ _) local_table_law t i) as h.
  unfold localTest in h. rewrite m in h. cbn [Nat.eqb orb] in h.
  apply Nat.eqb_eq. exact (proj1 (forallb_forall _ _) h x j).
Qed.

Theorem coexist_law (a b:N) (ia:In a clique) (ib:In b clique) :
  exists t r,In t quartets /\ In r quartets /\ fst t=fst r /\ spot t=a /\ spot r=b.
Proof.
  pose proof (proj1 (forallb_forall _ _) (proj2 (proj2 clique_law)) a ia) as h.
  pose proof (proj1 (forallb_forall _ _) h b ib) as e.
  unfold meet in e. apply existsb_exists in e. destruct e as [u [_ p]].
  apply andb_true_iff in p. destruct p as [l k].
  unfold offers in l,k. apply existsb_exists in l,k.
  destruct l as [t [it ht]]. destruct k as [r [ir hr]].
  apply choices_law in it,ir. apply N.eqb_eq in ht,hr.
  destruct it as [i [x _]]. destruct ir as [j [y _]].
  exists t,r. repeat split;congruence.
Qed.

Local Transparent flag.
Theorem palette_law (s:nat) : Palette s <-> (8<=s)%nat.
Proof.
  split.
  - intros [f [bound sep]]. rewrite <- (proj1 (proj2 clique_law)).
    apply (capacity_law _ (proj1 clique_law) f).
    + intros a h. destruct (coexist_law a a h h) as [t [_ [i [_ [_ [e _]]]]]].
      rewrite <-e. apply bound,i.
    + intros a b h k eq. destruct (coexist_law a b h k) as [t [r [i [j [u [x y]]]]]].
      rewrite <- x,<- y in eq |- *. now rewrite (sep t r i j u eq).
  - intros h. exists paint. split.
    + intros t i. exact (Nat.lt_le_trans _ _ _ (proj1 (decode_law t i)) h).
    + intros t r i j u eq. pose proof (proj2 (decode_law t i)) as e.
      change (flag t=flag r) in eq. rewrite u,eq,(proj2 (decode_law r j)) in e. congruence.
Qed.
