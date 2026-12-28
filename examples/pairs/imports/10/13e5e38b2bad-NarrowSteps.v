(* Each node has its own loss. A coarse agreement at twelve bits
   leaves just two possible values of the slope at thirteen bits. *)
From Stdlib Require Import List ZArith Arith Lia.
Require Import PolynomialRows CheckPascal SplitRows CertifiedRows HeightSteps PolynomialJump.
Import ListNotations.
Open Scope Z_scope.

Lemma slope_near k a b x z (near:(8192|a-x)) (same:(8192|b-z)) :
    (8192|fallDiff k a b-fallDiff k x z) /\ (8192|slope k a b-slope k x z).
Proof.
  induction k as [|i [hf hp]].
  - cbn [fallDiff slope];split;apply Z.divide_0_r.
  - assert (step:(8192|fallDiff (S i) a b-fallDiff (S i) x z)).
    { cbn [fallDiff].
      replace ((b-Z.of_nat i)*fallDiff i a b+falling i a-
            ((z-Z.of_nat i)*fallDiff i x z+falling i x))
        with (((b-Z.of_nat i)*fallDiff i a b-(z-Z.of_nat i)*fallDiff i x z)+
          (falling i a-falling i x)) by ring.
      apply Z.divide_add_r.
      - apply mul_gap;[replace (b-Z.of_nat i-(z-Z.of_nat i)) with (b-z) by ring|];assumption.
      - rewrite (proj1 (divided i x a));apply Z.divide_mul_r;exact near. }
    split;[exact step|].
    replace (slope (S i) a b-slope (S i) x z)
      with ((fallDiff (S i) a b-fallDiff (S i) x z)+
        Z.of_nat (S i)*(slope i a b-slope i x z)) by (cbn [slope];ring).
    apply Z.divide_add_r;[exact step|apply Z.divide_mul_r;exact hp].
Qed.

Definition side k z y := slope k (z mod 8192) (z mod 8192+y).
Definition loss k z := depth (side k z 0).
Definition localCheck k z :=
  let c:=loss k z in
  (Nat.ltb c 13 && negb (side k z 0 mod bits (S c) =? 0) &&
    negb (side k z 4096 mod bits (S c) =? 0))%bool.

Lemma local_ok k z n (yes:localCheck k z=true) (near:(bits 12|z-n)) :
   slope k z n<>0 /\ (depth (slope k z n)<=loss k z)%nat.
Proof.
  unfold localCheck in yes. rewrite !Bool.andb_true_iff,Nat.ltb_lt,
    !Bool.negb_true_iff,!Z.eqb_neq,!Z.mod_divide in yes by apply nonzero.
  set (c:=loss k z) in *. destruct yes as [[limit at0] at1].
  assert (a:(8192|z mod 8192-z)) by (exists (-(z/8192));rewrite Z.mod_eq by lia;ring).
  change (4096|z-n) in near.
  assert (two:(8192|z mod 8192+0-n) \/ (8192|z mod 8192+4096-n)).
  { destruct near as [j e]. destruct a as [d hd].
    pose proof (Z.mod_pos_bound j 2 ltac:(lia)).
    pose proof (Z.div_mod j 2 ltac:(lia)).
    destruct (Z.eq_dec (j mod 2) 0).
    - left. exists (j/2+d);lia.
    - right. exists (j/2+1+d);lia. }
  assert (fail:~(bits (S c)|slope k z n)).
  { intro high. destruct two as [left|right].
    - apply at0. replace (side k z 0) with (side k z 0-slope k z n+slope k z n) by ring.
      apply Z.divide_add_r;[|exact high]. apply (lower (S c) 13 _ ltac:(lia)).
      exact (proj2 (slope_near _ _ _ _ _ a left)).
    - apply at1. replace (side k z 4096) with (side k z 4096-slope k z n+slope k z n) by ring.
      apply Z.divide_add_r;[|exact high]. apply (lower (S c) 13 _ ltac:(lia)).
      exact (proj2 (slope_near _ _ _ _ _ a right)). }
  destruct (far _ _ fail);split;[assumption|lia].
Qed.

Definition strong_node k d h xs a b z :=
  (Nat.leb (h+cost z xs+12) (S d) && localCheck k z &&
   (b<=?a+(z-a) mod bits (d-loss k z)))%bool.

Definition cover k d h r xs a b :=
  let two:=negb (Nat.eqb k (length xs)) in
  (negb (Nat.eqb (length xs) 0) && distinct xs &&
   Nat.eqb k (length xs+remnant two) &&
   obstruct two r h (leading k) (second k) xs &&
   forallb (strong_node k d h xs a b) xs &&
   forallb (fun x=>snd (sweep (Z.ones (Z.of_nat d)) x k) =? 0) xs)%bool.

Lemma cover_ok k d h r xs a b (deep:(13<=d)%nat)
    (ok:cover k d h r xs a b=true) n (gt:a<=n) (dv:(bits d|poly k n)) : b<=n.
Proof.
  unfold cover in ok. set (two:=negb (Nat.eqb k (length xs))) in *.
  rewrite !Bool.andb_true_iff,Bool.negb_true_iff,Nat.eqb_neq,Nat.eqb_eq,!forallb_forall in ok.
  destruct ok as [[[[[P U] V] X] C] T].
  assert (atRoots:forall x,In x xs -> (bits d|poly k x)).
  { intros x I. specialize (T x I). apply Z.eqb_eq in T.
    pose proof (proj2 (sweep_ok d x k)) as G. rewrite T,Z.sub_0_r in G. exact G. }
  destruct (Z_le_gt_dec b n) as [|L];[assumption|exfalso].
  eapply (by_node two r h (fun _=>12%nat) k d xs n);
    [|apply distinct_ok;exact U|exact V|exact X|exact atRoots| | |exact dv].
  - intros ->;contradiction.
  - intros x I. specialize (C x I). unfold strong_node in C.
    rewrite !Bool.andb_true_iff,Nat.leb_le in C. tauto.
  - intros x I near. specialize (C x I). unfold strong_node in C.
    rewrite !Bool.andb_true_iff,Z.leb_le in C. destruct C as [[_ checks] bound].
    destruct (local_ok _ _ _ checks near) as [nz le].
    assert (small:(loss k x<13)%nat) by
      (unfold localCheck in checks;rewrite !Bool.andb_true_iff,Nat.ltb_lt in checks;tauto).
    set (q:=(d-loss k x)%nat).
    assert (close:(bits q|n-x)).
    { apply (strip (slope k x n) _ q d nz ltac:(unfold q;lia)).
      rewrite <- (proj2 (divided k x n)). apply Z.divide_sub_r;[assumption|auto]. }
    assert (eg:(bits q|(x-a)-(n-a))).
    { destruct close as [j hj]. exists (-j);nia. }
    destruct (residue q (x-a) (n-a) ltac:(lia) eg) as (j&J&E).
    fold q in bound. pose proof (positive q). nia.
Qed.

Definition jump k w d h r xs b :=
  ((13<=?Z.of_nat (d+w)) && (fact k mod bits w =? 0) &&
    cover k (d+w) h r xs (Z.of_nat (2*k+2)) b)%bool.

Lemma jumped k w d h r xs b (ok:jump k w d h r xs b=true) : floor_row k d b.
Proof.
  unfold jump in ok. rewrite !Bool.andb_true_iff,Z.leb_le,Z.eqb_eq,Z.mod_divide in ok by apply nonzero.
  destruct ok as [[large [u U]] C]. intros n L [v V].
  apply (cover_ok k (d+w) h r xs _ b ltac:(lia) C).
  - unfold later in L;lia.
  - rewrite poly_eq,concat,U. unfold total in V. rewrite V. exists (u*v);ring.
Qed.

Definition mark k d b height :=
  ((Z.of_nat (2*k+1) <? b) && (sample k b mod bits d =? 0) &&
   (bits height<=?sample k b) && (sample k b<?bits (S height)))%bool.

Definition crossing k d b height :=
   floor_row k d b /\ Z.of_nat (2*k+1)<b /\ zeros k d (Z.to_nat b) /\
   forall t,gate k t d <-> (t<=height)%nat.

Theorem exact_value k d b height (low:floor_row k d b)
    (success:mark k d b height=true) : crossing k d b height.
Proof.
  unfold mark in success.
  rewrite !Bool.andb_true_iff,!Z.ltb_lt,Z.leb_le,Z.eqb_eq,Z.mod_divide in success by apply nonzero.
  destruct success as [[[gt yes] hit] no]. assert (pos:0<=b) by lia.
  split;[exact low|split;[exact gt|split]].
  - unfold zeros;rewrite read by assumption;assumption.
  - intro t. split.
    + intro g. specialize (g (Z.to_nat b) ltac:(unfold later;lia)).
      unfold zeros in g. rewrite read in g by assumption. specialize (g yes).
      unfold bits in g,no. assert (R:2^Z.of_nat t<2^Z.of_nat (S height)) by lia. apply (proj2 (Z.pow_lt_mono_r_iff 2 (Z.of_nat t) (Z.of_nat (S height)) ltac:(lia) ltac:(lia))) in R.
      lia.
    + intros small n live test.
      assert (bound:bits t<=bits height) by (unfold bits;apply Z.pow_le_mono_r;lia).
      pose proof (ShortPrice.grows (Z.to_nat b) n k ltac:(pose proof (low n live test);lia)) as up.
      change (RowScale.ways (Z.to_nat b) k<=RowScale.ways n k)%nat in up.
      assert (mono:total k (Z.to_nat b)<=total k n) by (unfold total;lia).
      rewrite read in mono by assumption;lia.
Qed.
