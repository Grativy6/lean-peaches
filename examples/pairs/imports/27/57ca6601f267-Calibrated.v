From Stdlib Require Import Arith Lia Bool Ring.
Require Import Evaluation Images Remeasure.
Require IntegerPanel.

Section Proof.
Context {p:nat} (X:Frame p).
Local Abbreviation R := (tgt p X).
Local Abbreviation T := (power R (num R p)).
Add Ring RR : (laws R).

Definition valid r d a b :=
  forall (c:nat->nat) y,
  (raw X r d c (num R (mag p d (c r))) y <-> divides R (T a) y) /\
  (raw X r d c (T d) y <-> divides R (T a) y) /\
  (raw X r d c (neg R (T d)) y <-> divides R (T b) y).

Lemma calibrated : twoUnit X -> forall r d,r<=d+1 -> valid r d r (Nat.min r d).
Proof.
 intros u r d h c y. destruct (adjust X r d h c) as [v [eq hv]].
 rewrite !hv,eq. exact (conj (previous X r d v y)
    (conj (positive_image X r d v y) (negative_image X u r d v y))).
Qed.
Lemma strict : twoUnit X -> forall d c,
   ~raw X (d+1) d c (T d) (T d) /\ raw X (d+1) d c (neg R (T d)) (T d).
Proof.
 intros u d c. destruct (calibrated u _ _ (le_n (d+1)) c (T d)) as [_ [a b]].
 rewrite Nat.min_r in b by lia. split.
 - intro h. apply (distinct X d). replace (S d) with (d+1) by lia. apply a;auto.
 - apply b. exists (one R). ring.
Qed.
End Proof.

Import IntegerPanel.
Definition fill n a b c := if a && b && c then n else scalar a b c.
Definition check n a b c x y z :=
  let u:=fill n (a||x) (b||y) (c||z) in
  let i:=fill n (a&&x) (b&&y) (c&&z) in
  let l:=fill n a b c in
  let r:=fill n x y z in
  l+r<=u+i /\ u+i+scalar a b c+scalar x y z<=
      l+r+scalar (a||x) (b||y) (c||z)+scalar (a&&x) (b&&y) (c&&z).
Definition admissible n := forall a b c x y z,check n a b c x y z.

Lemma window n : admissible n <-> n=18 \/ n=19.
Proof.
 split.
 - intro h. specialize (h true true false false true true).
   change (17+1<=n+0 /\ n+0+17+1<=17+1+19+0) in h. lia.
 - intros [e|e];subst n;intros a b c x y z;
   destruct a,b,c,x,y,z;vm_compute;split;lia.
Qed.
Lemma envelope a b : admissible a -> admissible b -> a<=b+1 /\ b<=a+1.
Proof. rewrite !window. lia. Qed.
Lemma profiles (X:Frame 17) : twoUnit X -> forall x y,
    valid X 0 1 0 0 /\ valid X (bit x) 1 (bit x) (bit x) /\
    valid X (bit x+bit y) 1 (exp x y false) (exp x y true).
Proof.
 intros u x y. split; [apply (calibrated X u 0 1);lia|].
 split.
 - pose proof (calibrated X u (bit x) 1) as h. destruct x;apply h;cbn;lia.
 - apply (calibrated X u (bit x+bit y) 1). destruct x,y;cbn;lia.
Qed.
