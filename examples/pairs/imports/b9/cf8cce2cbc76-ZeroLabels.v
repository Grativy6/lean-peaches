(* Use integer polynomial values at explicit representatives. Neither
   a late power of two nor a unique power per branch is presumed. *)
From Stdlib Require Import List ZArith Arith Lia.
Require Import PolynomialRows SplitRows PolynomialJump CountGate.
Require RowScale.
Import ListNotations.
Open Scope bool_scope.
Open Scope Z_scope.

Definition low (x:Z) := x mod 256.
Definition ending (k:nat) (a:Z) :=
  exists n:nat, paid k n (Z.of_nat (2*k)) /\ low (Z.of_nat n)=a.

Fixpoint apart (xs:list Z) :=
  match xs with
  | []=>true
  | x::ys=>negb (existsb (Z.eqb x) ys) && apart ys
  end.
Lemma distinct xs : apart xs=true <-> NoDup xs.
Proof.
  induction xs as [|x xs ih];[split;[constructor|reflexivity]|].
  cbn [apart]. rewrite Bool.andb_true_iff,Bool.negb_true_iff,ih.
  assert (yes:existsb (Z.eqb x) xs=true <-> In x xs).
  { rewrite existsb_exists. split.
    - intros [z [h he]]. apply Z.eqb_eq in he;subst;assumption.
    - intro h. exists x;split;[exact h|apply Z.eqb_refl]. }
  split.
  - intros [off rest];constructor;[rewrite <-yes;congruence|exact rest].
  - intro h. inversion h;subst. split;[destruct (existsb _ _) eqn:e;[exfalso;tauto|reflexivity]|assumption].
Qed.

Lemma project (f:Z->Z) xs (ok:NoDup xs) :
    NoDup (map f xs) <-> forall a b, In a xs -> In b xs -> f a=f b -> a=b.
Proof.
  induction ok as [|x xs fresh nd ih].
  - split;[intros any a b h;contradiction|constructor].
  - cbn [map In]. split.
    + intros all a b ha hb he. inversion all as [|? ? before later];subst.
      destruct ha as [<-|ha],hb as [<-|hb];[reflexivity| | |apply (proj1 ih later a b ha hb he)].
      * exfalso;apply before. rewrite he;apply in_map;assumption.
      * exfalso;apply before. rewrite <-he;apply in_map;assumption.
    + intro h;constructor.
      * intro inc. apply in_map_iff in inc. destruct inc as [a [eq ha]].
        apply fresh. rewrite (h x a (or_introl eq_refl) (or_intror ha) (eq_sym eq)). exact ha.
      * apply ih. intros a b ha hb;exact (h a b (or_intror ha) (or_intror hb)).
Qed.

Definition rightSize (k w:nat) (xs:list Z) :=
  (Nat.eqb (length xs) k && Nat.ltb 0 k && apart (map low xs) &&
   (0<?fact k) && (fact k mod bits w =? 0) &&
   forallb (fun z=>
     (0<=?z) && (poly k z mod (fact k*bits (2*k)) =? 0) &&
     negb (slope k z z mod bits 20 =? 0) &&
     Nat.leb (1+cost z xs+20) (S (2*k+w))) xs)%bool.

Record Data (k w:nat) (xs:list Z) : Prop := {
  number : length xs=k;
  live : (0<k)%nat;
  unique : NoDup (map low xs);
  positive_fact : 0<fact k;
  scale : (bits w | fact k);
  sample : forall z,In z xs ->
    0<=z /\ (fact k*bits (2*k)|poly k z) /\ ~(bits 20|slope k z z) /\
      (1+cost z xs+20<=S (2*k+w))%nat
}.

Lemma checked k w xs : rightSize k w xs=true -> Data k w xs.
Proof.
  unfold rightSize. rewrite !Bool.andb_true_iff,Nat.eqb_eq,Nat.ltb_lt,distinct,Z.ltb_lt,
     Z.eqb_eq,Z.mod_divide by apply nonzero.
  rewrite forallb_forall. intros [[[[[len size] sep] pos] div] table].
  constructor;try assumption. intros z inc. specialize (table z inc).
  rewrite !Bool.andb_true_iff,Z.leb_le,Z.eqb_eq,Bool.negb_true_iff,Z.eqb_neq,Nat.leb_le in table.
  rewrite !Z.mod_divide in table by (try apply nonzero;pose proof (positive (2*k));nia).
  tauto.
Qed.

Arguments sample {k w xs}.
Arguments unique {k w xs}.
Arguments number {k w xs}.
Arguments scale {k w xs}.
Arguments positive_fact {k w xs}.
Arguments live {k w xs}.

Lemma locate k w xs (data:Data k w xs) x (deep:paid k x (Z.of_nat (2*k))) :
    exists z,In z xs /\ (bits 20 | z-Z.of_nat x) /\ low z=low (Z.of_nat x).
Proof.
  destruct (existsb (fun z=>(z-Z.of_nat x) mod bits 20 =? 0) xs) eqn:h.
  - apply existsb_exists in h. destruct h as [z [inc mod0]].
    apply Z.eqb_eq in mod0. apply Z.mod_divide in mod0;[|apply nonzero].
    exists z. split;[exact inc|split;[exact mod0|]].
    apply (lower 8 20 _ ltac:(lia)) in mod0.
    change (256|z-Z.of_nat x) in mod0.
    destruct mod0 as [b hb].
    unfold low. replace z with (Z.of_nat x+b*256) by lia. apply Z.mod_add;lia.
  - exfalso. eapply (split_rows false 0 1 20 k (2*k+w) xs (Z.of_nat x)).
    + intro bad. pose proof (number data);pose proof (live data);subst xs;cbn in *;lia.
    + exact (NoDup_map_inv _ _ (unique data)).
    + cbn [remnant]. pose proof (number data);lia.
    + reflexivity.
    + intros z inc. destruct (sample data z inc) as [_ [dv _]].
      eapply Z.divide_trans;[|exact dv].
      rewrite concat,Z.mul_comm. apply Z.mul_divide_mono_r. exact (scale data).
    + intros z inc. exact (proj2 (proj2 (proj2 (sample data z inc)))).
    + intros z inc near. enough (existsb (fun z=>(z-Z.of_nat x) mod bits 20 =? 0) xs=true) by congruence.
      apply existsb_exists. exists z;split;[exact inc|]. apply Z.eqb_eq,Z.mod_divide;[apply nonzero|exact near].
    + rewrite poly_eq,concat.
      change (bits (2*k) | Z.of_nat (RowScale.ways x k)) in deep.
      destruct (scale data) as [t ht]. destruct deep as [u hu].
      exists (t*u);rewrite ht,hu;ring.
Qed.

Theorem labels k w xs (data:Data k w xs) a : ending k a <-> In a (map low xs).
Proof.
  split.
  - intros [n [test eq]]. destruct (locate _ _ _ data n test) as [z [inc [_ e]]].
    rewrite <-eq,<-e. apply in_map;exact inc.
  - intro inc;apply in_map_iff in inc. destruct inc as [z [<- inc]].
    destruct (sample data z inc) as [pos [[u hu] _]].
    exists (Z.to_nat z);split;[|rewrite Z2Nat.id by lia;reflexivity].
    replace z with (Z.of_nat (Z.to_nat z)) in hu at 1 by lia.
    rewrite poly_eq in hu.
    exists u. apply (proj1 (Z.mul_cancel_l _ _ (fact k) ltac:(pose proof (positive_fact data);lia))).
    rewrite hu. unfold bits;ring.
Qed.
