(* Restore the absolute natural row and ordinary count. The signed
   fit may be negative, so take the Euclidean remainder before casting. *)
From Stdlib Require Import Arith List Bool ZArith PeanoNat Lia.
Require Import PolynomialRows FitWord Cells20 Witness20 Panels20 Stair20
    Twenty PermanentFit Nearest Trade20.
Open Scope nat_scope.

Definition seen L x := Z.to_nat (obs L (ob x)).
Definition bit x i := Z.testbit (Z.of_nat (seen (S i) x)) (Z.of_nat i).
Definition decides d L B N :=
   forall x y,N<=x -> N<=y -> counts d x -> counts d y ->
      seen L x=seen L y -> x mod 2^B=y mod 2^B.
Definition reads d N (l:Panel) :=
   forall x y,N<=x -> N<=y -> counts d x -> counts d y ->
     (forall i,In i l -> bit x i=bit y i) -> x mod 2^target d=y mod 2^target d.

Local Opaque word P pass.
Lemma read_bit x i : bit x i=digit (word (ob x)) i.
Proof.
  unfold bit,seen,digit.
  pose proof (Z.mod_pos_bound (word (ob x)) (bits (S i)) (positive _)).
  unfold obs. rewrite Z2Nat.id by lia.
  unfold bits. rewrite Z.mod_pow2_bits_low by lia;easy.
Qed.
Lemma read_obs x y L : seen L x=seen L y <-> obs L (ob x)=obs L (ob y).
Proof.
  unfold seen,obs. apply Z2Nat.inj_iff;apply Z.mod_pos_bound,positive.
Qed.
Lemma congr x y B : x mod 2^B=y mod 2^B <-> close B (ob x) (ob y).
Proof. rewrite <-Nat2Z.inj_iff,!Nat2Z.inj_mod,Nat2Z.inj_pow,mod_eq;easy. Qed.
Lemma to_nat d N x :
 (ob N<=x)%Z -> pass d x -> N<=Z.to_nat x /\ counts d (Z.to_nat x) /\ ob (Z.to_nat x)=x.
Proof.
  unfold ob. intros X Y. rewrite original. unfold ob. rewrite Z2Nat.id by lia. split;[lia|easy].
Qed.
Theorem natural d L B N : decides d L B N <-> decideZ d L B (ob N).
Proof.
  split.
  - intros F x y X Y V W E.
    destruct (to_nat _ _ _ X V) as [I [P A]], (to_nat _ _ _ Y W) as [J [T C]].
    assert (K:seen L (Z.to_nat x)=seen L (Z.to_nat y)) by (apply read_obs;now rewrite A,C).
    specialize (F _ _ I J P T K). apply congr in F;now rewrite A,C in F.
  - intros F x y X Y V W E. apply read_obs in E. apply congr.
    exact (F _ _ (proj1 (Nat2Z.inj_le _ _) X) (proj1 (Nat2Z.inj_le _ _) Y)
      (proj1 (original _ _) V) (proj1 (original _ _) W) E).
Qed.
Theorem panel d N l : reads d N l <-> good d (ob N) l.
Proof.
  split.
  - intros F x y X Y V W E.
    destruct (to_nat _ _ _ X V) as [I [P A]], (to_nat _ _ _ Y W) as [J [T C]].
    assert (K:forall i,In i l -> bit (Z.to_nat x) i=bit (Z.to_nat y) i).
    { intros i M. rewrite !read_bit,A,C. exact (E _ M). }
    specialize (F _ _ I J P T K). apply congr in F;now rewrite A,C in F.
  - intros F x y X Y V W E. apply congr.
    apply (F _ _ (proj1 (Nat2Z.inj_le _ _) X) (proj1 (Nat2Z.inj_le _ _) Y)
      (proj1 (original _ _) V) (proj1 (original _ _) W)).
    intros i I. rewrite <-!read_bit;auto.
Qed.

Theorem stairs d L B N : 6<=d ->
 (decides d L B N <-> B<=cap d L).
Proof. intro D. rewrite natural. exact (staircase _ _ _ _ D). Qed.

Definition cost d N b := exists l:Panel,length l<=b /\ reads d N l.
Definition watched d N W b := exists l:Panel,within l W /\ length l<=b /\ reads d N l.
Lemma prices d N b : 6<=d -> (cost d N b <-> price d<=b).
Proof.
  intro H. rewrite <-(exact_cost d (ob N) b H). unfold cost,sufficient.
  split;intros [l [L G]];exists l;split;[easy|apply panel;easy|easy|apply panel;easy].
Qed.
Lemma bounds d N W b : 6<=d -> (watched d N W b <-> price_ok d W b).
Proof.
  intro H. rewrite <-(boundary d (ob N) W b H).
  split;intros [l [A [L G]]];exists l;split;[easy|split;[easy|apply panel;easy]|easy|split;[easy|apply panel;easy]].
Qed.
Theorem outcome d x y : counts d x -> counts d y ->
   (x mod 256=y mod 256 <-> x mod 2^target d=y mod 2^target d).
Proof.
  intros X Y. change (x mod 2^8=y mod 2^8 <-> x mod 2^target d=y mod 2^target d). rewrite !congr.
  split.
  - intro T. unfold target. destruct (Nat.max_spec 8 (d-1)) as [[_ ->]|[_ ->]];[|easy].
    exact (RowCharge.locked d _ _ (proj1 (original _ _) X) (proj1 (original _ _) Y) T).
  - exact (reduce _ _ _ _ (Nat.le_max_l _ _)).
Qed.

Definition lasts d N a := exists n,N<=n /\ counts d n /\ n mod 256=a.
Definition roster a := In (ob a) addresses.
Lemma places : forallb survives (rows 1)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma low_byte x : ob (x mod 256)=(ob x mod bits 8)%Z.
Proof. unfold ob. rewrite Nat2Z.inj_mod;easy. Qed.
Theorem exactly d N a : 7<=d -> (lasts d N a <-> roster a).
Proof.
  intro H. split.
  - intros [x [_ [X <-]]]. apply original in X.
    pose proof (hits 1 _ (relax 7 d _ H X)) as K.
    pose proof places as L. rewrite forallb_forall in L.
    specialize (L _ K). unfold survives in L. apply existsb_exists in L as [y [M Q]].
    apply Z.eqb_eq in Q. unfold roster. rewrite low_byte.
    pose proof (reduce 8 (rank (6+1)) _ _ ltac:(unfold rank;lia)
      (point (rank (6+1)) (ob x))) as U. apply mod_eq in U.
    now rewrite U,Q.
  - intro A. destruct (recurring (ob a) A d (ob N)) as [x [P [Q R]]].
    destruct (to_nat _ _ _ P Q) as [I [J T]].
    exists (Z.to_nat x). split;[easy|]. split;[easy|]. apply Nat2Z.inj.
    change (ob (Z.to_nat x mod 256)=ob a).
    rewrite low_byte,T. apply mod_eq in R. rewrite R. exact (proj2 compact _ A).
Qed.
