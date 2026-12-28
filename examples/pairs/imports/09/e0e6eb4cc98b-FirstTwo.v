From Stdlib Require Import Arith ZArith Lia.
Require Import PolynomialRows SplitRows ForkModel FixedCosts SlopeBudget
  Toggle MoveTriple ReadIndex Triples FourColumns OpeningTable DigitPair Routes.
Open Scope Z_scope.
Local Opaque local.

Definition seed c := if c mod 4=?0 then 2%nat else O.
Lemma early b i y c l : read4 (Z.of_nat b) y c l=true ->
  let f:=local (append b 1 i) y 1 in
  exists u v w,
    f O=bits 140*(c+4*u) /\
    f 1%nat=2*bits 140*(2*(l+2*v)) /\
    f 2%nat=4*bits 140*(1+2*w) /\ high 142 f.
Proof.
  intro T. destruct (sound _ _ _ _ T) as [C [L [Q H]]].
  set (f:=local (append b 1 i) y 1).
  assert (K:forall j,(bits (142+j*2)| f j-local b y 1 j)).
  { intro j. exact (rest b i 1 y 9 j ltac:(lia)). }
  assert (P:high 142 f).
  { intros j J. destruct (Nat.eq_dec j 3) as [->|U].
    - pose proof (lower 144 148 _ ltac:(lia) (K 3%nat)) as D.
      replace (f 3%nat) with (f 3%nat-local b y 1 3%nat+local b y 1 3%nat) by ring.
      apply Z.divide_add_r;auto.
    - pose proof (piece_depth (Z.of_nat (append b 1 i)) y 1 137 ltac:(lia) j) as M.
      rewrite (proj1 (proj2 facts)) in M. eapply lower;[|exact M];lia. }
  pose proof (Z.divide_add_r _ _ _ (K O) C) as X.
  pose proof (Z.divide_add_r _ _ _ (lower 143 144 _ ltac:(lia) (K 1%nat)) L) as Y.
  pose proof (Z.divide_add_r _ _ _ (lower 143 146 _ ltac:(lia) (K 2%nat)) Q) as Z0.
  destruct X as [u U], Y as [v V], Z0 as [w W].
  exists u,v,w. change (bits (142+0*2)) with (bits 142) in U.
  assert (A:bits 142=4*bits 140) by (change (bits 142) with (bits (S (S 140)));rewrite (twice 141),(twice 140);ring).
  assert (B:bits 143=8*bits 140) by (change (bits 143) with (bits (S 142));rewrite (twice 142),A;ring).
  rewrite A in U. rewrite A,B in V. rewrite A,B in W. repeat split;auto;nia.
Qed.

Lemma initial b y c l : 0<=y<2 -> read4 (Z.of_nat b) y c l=true ->
  (forall i,mark (append b 1 i) y 1 (seed c)) /\
  (c=0 -> live b 1 y (l mod 2 =? 0)).
Proof.
  intros Y T. split.
  - intro i. destruct (early b i _ _ _ T) as [u [v [w [C [L [Q H]]]]]].
    set (a:=c+4*u). set (e:=2*(l+2*v)).
    assert (F:result a e=seed c).
    { assert (U:a mod 4=c mod 4) by (unfold a;rewrite Z.mul_comm,Z.mod_add;lia).
      assert (V:e mod 2=0) by (unfold e;rewrite Z.mul_comm,Z.mod_mul;lia).
      unfold result,seed. rewrite U,V,(reduce a c U).
      destruct (Z.eqb_spec (c mod 4) 0) as [X|X].
      - rewrite (reduce c 0 X). reflexivity.
      - destruct (c mod 2 =? 0);reflexivity. }
    assert (G:(1+2*w) mod 2=1) by (rewrite Z.mul_comm,Z.mod_add by lia;easy).
    destruct (classify 140 _ _ _ _ C L Q G H) as [p [D I]].
    rewrite <-F. exact (read (append b 1 i) y 1 (result a e) p Y ltac:(lia) D I).
  - intros ->. destruct (early b O _ _ _ T) as [u [v [w [C [L [Q H]]]]]].
    rewrite append_zero in C,L,Q,H.
    split;[exact Y|]. split;[lia|].
    exists u,(l+2*v),(1+2*w).
    assert (A:bits 142=4*bits 140) by (change (bits 142) with (bits (S (S 140)));rewrite (twice 141),(twice 140);ring).
    change (orderAt 1) with 142%nat. unfold state.
    repeat split;try assumption.
    + rewrite C,A;ring.
    + rewrite L,A;ring.

    + rewrite Z.mul_comm,Z.mod_add by lia;easy.
    + rewrite Z.mul_comm,Z.mod_add by lia;easy.
Qed.


Definition first_action (go:bool) (i:nat) :=
  match i with O=>carry false go | 3%nat=>carry true go | _=>lost end.

Local Opaque read4.
Lemma open_cases :
  (forall i,(i<4)%nat -> rule (append 59 0 i) 0 0 (first_action false i)) /\
  (forall i,(i<4)%nat -> rule (append 78 0 i) 0 0 (first_action true i)).
Proof.
  pose proof OpeningTable.record as T.
  destruct (proj1 (Bool.andb_true_iff _ _) T) as [T0 Y462]. clear T. rename T0 into T.
  destruct (proj1 (Bool.andb_true_iff _ _) T) as [T0 X462]. clear T. rename T0 into T.
  destruct (proj1 (Bool.andb_true_iff _ _) T) as [T0 Y334]. clear T. rename T0 into T.
  destruct (proj1 (Bool.andb_true_iff _ _) T) as [T0 X334]. clear T. rename T0 into T.
  destruct (proj1 (Bool.andb_true_iff _ _) T) as [T0 Y206]. clear T. rename T0 into T.
  destruct (proj1 (Bool.andb_true_iff _ _) T) as [T0 X206]. clear T. rename T0 into T.
  destruct (proj1 (Bool.andb_true_iff _ _) T) as [T0 Y78]. clear T. rename T0 into T.
  destruct (proj1 (Bool.andb_true_iff _ _) T) as [T0 X78]. clear T. rename T0 into T.
  destruct (proj1 (Bool.andb_true_iff _ _) T) as [T0 Y443]. clear T. rename T0 into T.
  destruct (proj1 (Bool.andb_true_iff _ _) T) as [T0 X443]. clear T. rename T0 into T.
  destruct (proj1 (Bool.andb_true_iff _ _) T) as [T0 Y315]. clear T. rename T0 into T.
  destruct (proj1 (Bool.andb_true_iff _ _) T) as [T0 X315]. clear T. rename T0 into T.
  destruct (proj1 (Bool.andb_true_iff _ _) T) as [T0 Y187]. clear T. rename T0 into T.
  destruct (proj1 (Bool.andb_true_iff _ _) T) as [T0 X187]. clear T. rename T0 into T.
  destruct (proj1 (Bool.andb_true_iff _ _) T) as [X59 Y59].
  destruct (initial 59 0 0 1 ltac:(lia) X59) as [MX59 LX59].
  destruct (initial 59 1 3 0 ltac:(lia) Y59) as [MY59 LY59].
  destruct (initial 187 0 1 0 ltac:(lia) X187) as [MX187 LX187].
  destruct (initial 187 1 2 1 ltac:(lia) Y187) as [MY187 LY187].
  destruct (initial 315 0 2 1 ltac:(lia) X315) as [MX315 LX315].
  destruct (initial 315 1 1 0 ltac:(lia) Y315) as [MY315 LY315].
  destruct (initial 443 0 3 0 ltac:(lia) X443) as [MX443 LX443].
  destruct (initial 443 1 0 1 ltac:(lia) Y443) as [MY443 LY443].
  destruct (initial 78 0 0 0 ltac:(lia) X78) as [MX78 LX78].
  destruct (initial 78 1 1 1 ltac:(lia) Y78) as [MY78 LY78].
  destruct (initial 206 0 3 1 ltac:(lia) X206) as [MX206 LX206].
  destruct (initial 206 1 2 0 ltac:(lia) Y206) as [MY206 LY206].
  destruct (initial 334 0 2 0 ltac:(lia) X334) as [MX334 LX334].
  destruct (initial 334 1 3 1 ltac:(lia) Y334) as [MY334 LY334].
  destruct (initial 462 0 1 1 ltac:(lia) X462) as [MX462 LX462].
  destruct (initial 462 1 0 0 ltac:(lia) Y462) as [MY462 LY462].
  split.
  + intros [|[|[|[|i]]]] I;[| | | |lia].
    * exact (conj MX59 (conj MY59 (LX59 eq_refl))).
    * exact (conj MX187 MY187).
    * exact (conj MX315 MY315).
    * exact (conj MX443 (conj MY443 (LY443 eq_refl))).
  + intros [|[|[|[|i]]]] I;[| | | |lia].
    * exact (conj MX78 (conj MY78 (LX78 eq_refl))).
    * exact (conj MX206 MY206).
    * exact (conj MX334 MY334).
    * exact (conj MX462 (conj MY462 (LY462 eq_refl))).
Qed.
