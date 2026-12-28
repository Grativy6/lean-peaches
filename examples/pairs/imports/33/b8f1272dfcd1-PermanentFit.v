(* Lift witnesses above arbitrary cutoffs, keeping the first fifteen
   shifted fit bits. Check necessity by removing one position at a time. *)
From Stdlib Require Import List ZArith Arith PeanoNat Lia Bool.
Require Import PolynomialRows SplitRows FitWord Cells20 RowCharge Witness20 Panels20 OuterBits.
Import ListNotations.
Open Scope Z_scope.
Definition within (l:Panel) (w:nat) := forall i,In i l -> (i<w)%nat.
Definition survives x := existsb (Z.eqb (x mod bits 8)) addresses.
Definition fresh (e:Edge) :=
   (test 17 e && survives (fst e) && survives (snd e))%bool.

Local Opaque P pass word.

Lemma late x d N : pass 17 x -> survives x=true ->
  exists z,N<=z /\ pass d z /\ close 8 z x /\ obs 15 z=obs 15 x.
Proof.
  intros X T. unfold survives in T. apply existsb_exists in T as [a [A B]]. apply Z.eqb_eq in B.
  subst a. destruct (recurring _ A (Nat.max d 17) N) as [z [Z [H C]]].
  pose proof (chain _ _ _ _ C (turn _ _ _ (point 8 x))) as R.
  pose proof (locked _ _ _ (relax 17 _ _ (Nat.le_max_r _ _) H) X R) as J.
  exact (ex_intro _ z (conj Z (conj (relax _ _ _ (Nat.le_max_l _ _) H)
    (conj R (congruent 15 z x J))))).
Qed.

Lemma force d N l w x y :
  good d N l -> (w<=15)%nat -> within l w -> fresh (x,y)=true ->
  exists i,In i l /\ (i<w)%nat /\ digit (mask w (x,y)) i=true.
Proof.
  intros G L B T. unfold fresh,test in T. cbn [fst snd] in T.
  rewrite !Bool.andb_true_iff,!check_ok,negb_true_iff,Z.eqb_neq,<-mod_eq in T.
  destruct T as [[[[X Y] E] J] K].
  destruct (late x d N X J) as [a [A [Q [U S]]]].
  destruct (late y d N Y K) as [b [F [R [V H]]]].
  set (z:=mask w (x,y)).
  destruct (existsb (digit z) l) eqn:M.
  - apply existsb_exists in M as [i [I D]]. exists i;split;[easy|split;[apply B|];easy].
  - exfalso. apply E.
    assert (W : equal l (word a) (word b)).
    { intros i I. pose proof (B i I) as T.
      assert (D:digit z i=false).
      { destruct (digit z i) eqn:C;[|easy].
        assert (O:existsb (digit z) l=true) by (rewrite existsb_exists;exists i;easy).
        congruence. }
      unfold z,mask,digit,obs,bits in D;cbn [fst snd] in D.
      rewrite Z.lxor_spec,!Z.mod_pow2_bits_low in D by lia.
      rewrite (bit_same _ _ _ i S ltac:(lia)),(bit_same _ _ _ i H ltac:(lia)).
      unfold digit. destruct Z.testbit,Z.testbit;easy. }
    pose proof (G _ _ A F Q R W) as T.
    exact (chain _ _ _ _ (turn _ _ _ U)
      (chain _ _ _ _ (reduce 8 _ _ _ (Nat.le_max_l _ _) T) V)).
Qed.

Definition forbid w b es i :=
  negb (search w b (map (fun e=>Z.clearbit (mask w e) (Z.of_nat i)) es)).
Lemma must d N l w b es i :
  good d N l -> (w<=15)%nat -> within l w -> (length l<=b)%nat ->
  forallb fresh es=true -> forbid w b es i=true -> In i l.
Proof.
  intros G V B L T F. unfold forbid in F. rewrite Bool.negb_true_iff in F.
  destruct (in_dec Nat.eq_dec i l) as [I|I];[easy|].
  exfalso. apply Bool.diff_true_false. rewrite <-F. symmetry.
  apply (necessary w b l _ L). intros m M. rewrite in_map_iff in M.
  destruct M as [[x y] [<- H]]. rewrite forallb_forall in T.
  destruct (force d N l w x y G V B (T _ H)) as [j [J [W C]]].
  exists j. split;[easy|]. split;[easy|]. unfold digit in *. rewrite Z.clearbit_neq;[easy|].
  intro E;apply I. replace i with j by lia;easy.
Qed.

Lemma more d N l l' : incl l l' -> good d N l -> good d N l'.
Proof. intros I G x y X Y A B E. apply G;try easy. intros i J. apply E,I;easy. Qed.
