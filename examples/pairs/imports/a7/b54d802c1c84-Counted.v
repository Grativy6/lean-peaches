From Stdlib Require Import Arith Bool Lia List PeanoNat.
Require CutMenus.
Import ListNotations.
Abbreviation Row := CutMenus.Row.
Abbreviation A := CutMenus.A.
Abbreviation B := CutMenus.B.
Abbreviation C := CutMenus.C.

(* A subset of e+2 places is the binary mask z < 4*2^e.
   Add one per low selected place for A or per high selected place for B.
   For C add two if the largest place is selected. *)
Definition top e := 4*2^e+1.
Definition mass m i z :=
  match i with
  | A => z + z mod 2 + (z/2) mod 2
  | B => z + (if z<?m then 0 else if z<?3*m then 1 else 2)
  | C => z + (if z<?2*m then 0 else 2)
  end.
Fixpoint ones (n z:nat) := match n with
  | 0 => 0
  | S j => z mod 2 + ones j (z/2)
  end.
Definition picks e i t k :=
  exists z, z<4*2^e /\ mass (2^e) i z=t /\ ones (e+2) z=k.
Definition available e i t := exists k,picks e i t k.
Definition offset t := if t mod 4=?0 then t else if t mod 4=?1 then t-2 else t-1.
Definition source m i t := match i with
  | A => offset t
  | B => if m<?t then t-1 else t
  | C => t
  end.

Ltac parts z b :=
  pose proof (Nat.mod_upper_bound z b ltac:(lia));
  pose proof (Nat.div_mod z b ltac:(lia)).

Lemma small n z : ones n z<=n.
Proof.
 revert z. induction n as [|n ih]; [cbn;lia|].
 intro z. change (z mod 2+ones n (z/2)<=S n).
 specialize (ih (z/2)). parts z 2. lia.
Qed.

Lemma width e : 2^(e+2)=4*2^e.
Proof. rewrite Nat.pow_add_r. change (2^e*4=4*2^e). lia. Qed.

Lemma negated n z : z<2^n -> ones n (2^n-1-z)=n-ones n z.
Proof.
 revert z. induction n as [|n ih]; [auto|].
 intros z. rewrite Nat.pow_succ_r' . intro h.
 change ((2*2^n-1-z) mod 2+ones n ((2*2^n-1-z)/2)=S n-(z mod 2+ones n (z/2))).
 parts (2*2^n-1-z) 2. parts z 2.
 replace ((2*2^n-1-z)/2) with (2^n-1-z/2) by lia.
 rewrite (ih (z/2)) by lia. pose proof (small n (z/2)). lia.
Qed.

Lemma reflected_mass m i z : m>0 -> z<4*m ->
    mass m i (4*m-1-z)+mass m i z=4*m+1.
Proof.
 intros h a. parts z 2. parts (z/2) 2. parts (4*m-1-z) 2. parts ((4*m-1-z)/2) 2.
 destruct i; unfold mass;
 repeat match goal with |- context[?u <? ?v] => destruct (Nat.ltb_spec0 u v) end; lia.
Qed.

Lemma reflected e t k i : picks e i t k -> t <= top e ->
  picks e i (top e-t) (e+2-k).
Proof.
 intros [z [a [b c]]] le. subst t k. exists (4*2^e-1-z).
 assert (pos:2^e>0) by (pose proof (Nat.pow_nonzero 2 e (ltac:(lia)));lia).
 pose proof (reflected_mass _ i z pos a). unfold top. split; [lia|].
 split; [lia|]. rewrite <-width. apply negated. rewrite width;exact a.
Qed.

Lemma lower_mask m t i : 0<m -> t<=2*m -> forall z,
  (z<4*m /\ mass m i z=t) <-> (t<>CutMenus.lo m i /\ z=source m i t).
Proof.
 intros p h z. parts z 2. parts (z/2) 2. parts t 4. destruct i; unfold mass,source,offset,CutMenus.lo;
 repeat match goal with
 | |- context[?u <? ?v] => destruct (Nat.ltb_spec0 u v)
 | |- context[?u =? ?v] => destruct (Nat.eqb_spec u v)
 end; lia.
Qed.

Lemma lower_read e t : t<=2*2^e -> forall i k,
  picks e i t k <-> t<>CutMenus.lo (2^e) i /\ k=ones (e+2) (source (2^e) i t).
Proof.
 intro h. intros i k.
 assert (p:0<2^e) by (pose proof (Nat.pow_nonzero 2 e (ltac:(lia)));lia).
 split.
 - intros [z [a [b c]]]. destruct (proj1 (lower_mask _ _ i p h z) (conj a b)).
   split;congruence.
 - intros [ne ->]. exists (source (2^e) i t).
   destruct (proj2 (lower_mask _ _ i p h _) (conj ne eq_refl)). auto.
Qed.

Lemma upper_read e t : t<=2*2^e -> forall i k,
  picks e i (top e-t) k <-> t<>CutMenus.lo (2^e) i /\ k=e+2-ones (e+2) (source (2^e) i t).
Proof.
 intro h. intros i k. assert (le:t<=top e) by (unfold top;lia).
 split.
 - intro a. pose proof (reflected _ _ _ _ a (Nat.le_sub_l _ _)) as r.
   replace (top e-(top e-t)) with t in r by lia.
   apply (lower_read _ _ h) in r. destruct a as [z [_ [_ b]]].
   pose proof (small (e+2) z). lia.
 - intros [a ->]. apply reflected; [apply lower_read; auto|auto].
Qed.

Lemma actual e i t : available e i t <-> CutMenus.sees (2^e) 0 i 0 t.
Proof.
 assert (pos:0<2^e) by (pose proof (Nat.pow_nonzero 2 e (ltac:(lia)));lia).
 unfold available,CutMenus.sees,CutMenus.out.
 destruct (le_dec t (2*2^e)) as [lo|hi].
 - setoid_rewrite (lower_read e t lo).
   split; [intros [k [p eq]]|intros [_ [p _]]; eexists;split;[exact p|reflexivity]].
   destruct i; unfold CutMenus.lo,CutMenus.hi in *; lia.
 - destruct (le_dec t (top e)) as [le|no].
   + pose proof (upper_read e (top e-t) (ltac:(unfold top in *;lia)) i) as q.
     replace (top e-(top e-t)) with t in q by lia. setoid_rewrite q.
     split; [intros [k [ne eq]]|intros [_ [_ [ne _]]];eexists;split;[|reflexivity]];
       destruct i;unfold top,CutMenus.lo,CutMenus.hi in *;lia.
   + unfold top in no. split; [|lia]. intros [k [z [a [b _]]]].
     pose proof (reflected_mass _ i z pos a). lia.
Qed.
