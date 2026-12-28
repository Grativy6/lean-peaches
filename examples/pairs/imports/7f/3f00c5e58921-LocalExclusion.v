(* Unconditional separation. No upper bound for the row or word exponents.
   High divisibility suffices here. The exact power assumption will be needed
   only for the opposite direction, producing an equality of products. *)
From Stdlib Require Import Arith ZArith List Lia.
Require Import LiftBits WordRows Reconstruction Readings53 Decode53 LocalSamples MoveSamples LiftRoots SeedCheck.
Open Scope Z_scope.

Definition choose n k := Z.to_nat (n mod k).
Lemma chosen n k (pos:0<k) :
    (choose n k<Z.to_nat k)%nat /\ n=Z.of_nat (choose n k)+k*(n/k) /\ n mod k=Z.of_nat (choose n k).
Proof.
  unfold choose. pose proof (Z.mod_pos_bound n k pos).
  rewrite Z2Nat.id by lia. pose proof (Z.div_mod n k ltac:(lia)). lia.
Qed.

Definition equal4 n x y :=
  forall t z:Z,0<=t->(2^t|val quartic z)->
     let row:=column4 n (choose n 3) z in same t (word 6 row x) (word 6 row y).
Definition equal6 n x y :=
  forall t z:Z,0<=t->(2^t|val sextic z)->
     let row:=column6 (choose n 15) (n/15) z in same t (word 9 row x) (word 9 row y).
Definition equal8 n x y :=
  forall t z d:Z,0<=t->(2^t|val octic z)->same t (315*d) (n-z)->
     let row:=column8 (choose n 9) (choose n 5) (choose n 7) d z in
     same t (word 12 row x) (word 12 row y).

Definition injective m (E:vec->vec->Prop) := forall x y:vec,
    valid m x -> valid m y -> E x y -> matches m x y.
Definition repeated m (E:vec->vec->Prop) := exists x y:vec,
    valid m x /\ valid m y /\ ~matches m x y /\ E x y.

Theorem unique4 n (deep:(2^29|val quartic n)) : injective 6 (equal4 n).
Proof.
  destruct (pick _ _ _ _ _ survey4 n deep) as [i [hi near]].
  destruct (chosen n 3 ltac:(lia)) as [ht [_ index]].
  change (choose n 3<3)%nat in ht.
  intros x y a b eq. apply (faithful _ _ 11 _ _ ltac:(lia) (decode4 _ _ hi ht) x y a b).
  intros k hk t pos.
  pose proof (good_seed _ _ _ _ _ survey4 _ (smaller k i 3 hk)) as seed.
  destruct (lift _ _ _ _ seed t pos) as [z [small root]].
  exists (column4 n (choose n 3) z). split.
  - apply transfer4;assumption.
  - exact (eq t z pos root).
Qed.

Theorem unique6 n (deep:(2^76|val sextic n)) : injective 9 (equal6 n).
Proof.
  destruct (pick _ _ _ _ _ survey6 n deep) as [i [hi near]].
  destruct (chosen n 15 ltac:(lia)) as [ht [form _]].
  change (choose n 15<15)%nat in ht.
  intros x y a b eq. apply (faithful _ _ 11 _ _ ltac:(lia) (decode6 _ _ hi ht) x y a b).
  intros k hk t pos.
  pose proof (good_seed _ _ _ _ _ survey6 _ (smaller k i 5 hk)) as seed.
  destruct (lift _ _ _ _ seed t pos) as [z [small root]].
  exists (column6 (choose n 15) (n/15) z). split.
  - apply transfer6;try assumption. now rewrite <-form.
  - exact (eq t z pos root).
Qed.

Lemma divide315 t (pos:0<=t) : forall x,exists d,same t (315*d) x.
Proof.
  revert t pos. refine (ind0 (fun i=>forall x,exists d,same i (315*d) x) _ _).
  - intro x. exists 0,(-x). change (315*0-x=(-x)*1). ring.
  - intros j l ih x. destruct (ih x) as [d [k h]].
    exists (d+k*2^j),(158*k). rewrite Z.pow_add_r by lia.
    change (2^1) with 2. nia.
Qed.

Theorem unique8 n (deep:(2^108|val octic n)) : injective 12 (equal8 n).
Proof.
  destruct (pick _ _ _ _ _ survey8 n deep) as [i [hi near]].
  pose proof (proj1 (chosen n 9 ltac:(lia))) as ha. change (choose n 9<9)%nat in ha.
  pose proof (proj1 (chosen n 5 ltac:(lia))) as hb. change (choose n 5<5)%nat in hb.
  pose proof (proj1 (chosen n 7 ltac:(lia))) as hc. change (choose n 7<7)%nat in hc.
  intros x y a b eq.
  apply (faithful _ _ 20 _ _ ltac:(lia) (decode8 _ _ _ _ hi ha hb hc) x y a b).
  intros k hk t pos.
  pose proof (good_seed _ _ _ _ _ survey8 _ (smaller k i 7 hk)) as seed.
  set (w:=t+104). assert (p:0<=w) by (unfold w;lia).
  destruct (lift _ _ _ _ seed w p) as [z [small root]].
  destruct (divide315 w p (n-z)) as [d reading].
  exists (column8 (choose n 9) (choose n 5) (choose n 7) d z).
  split.
  - eapply (transfer8 n);try eassumption. apply (lower _ w);[unfold w;lia|exact reading].
  - exact (lower t w _ _ ltac:(unfold w;lia) (eq w z d p root reading)).
Qed.

Lemma separate m E : injective m E -> ~ repeated m E.
Proof. intros h [x [y [a [b [ne eq]]]]]. apply ne. exact (h x y a b eq). Qed.
