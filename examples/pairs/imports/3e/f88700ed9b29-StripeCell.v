From Stdlib Require Import Arith Bool ZArith Lia.
Require Import ThreeCorners PolynomialRows Segment FourSums FourSites ScanWidth OneSided PaidSignal.
Open Scope Z_scope.
Record Cell := cell { word:Z; width:nat }.
Definition fits c k := Z.of_nat k mod bits (width c)=word c.
Record Fact := checkAt {
   label:Cell; address:Z; parent:nat;
   outer:nat; center:nat; sideL:nat; sideR:nat
}.
Definition check u :=
   let b:=word (label u) in let e:=width (label u) in
   let a:=address u in let d:=parent u in
   (0<?b) && (b<?bits e) &&
   Nat.leb (outer u+sideL u+sideR u) (3*center u) &&
   equal_at b e a d (outer u) && lower_at b e a (S d) (center u) &&
   equal_at b e a (S (S d)) (sideL u) &&
   equal_at b e (a+bits (S d)) (S (S d)) (sideR u).

Lemma reading k u : fits (label u) k -> check u=true -> shortage k.
Proof.
  intro R. unfold check. rewrite !Bool.andb_true_iff,!Z.ltb_lt,Nat.leb_le.
  intros [[[[[[P D] H] A] B] C0] E].
  set (b:=Z.to_nat (word (label u))).
  assert (T:word (label u)=Z.of_nat b) by (unfold b;rewrite Z2Nat.id by lia;easy).
  assert (F:ending k b (width (label u))).
  { unfold fits in R. rewrite T in R.
    assert (J:(k mod 2^(width (label u))=b)%nat).
    { apply Nat2Z.inj;rewrite Nat2Z.inj_mod,Nat2Z.inj_pow;exact R. }
    exists (k/2^(width (label u)))%nat.
    pose proof (Nat.div_mod k (2^(width (label u))) ltac:(apply Nat.pow_nonzero;lia)). nia. }
  assert (K:(0<k)%nat) by (destruct F as [m M];lia).
  rewrite T in A,B,C0,E.
  exact (lower_test _ _ _ _ _ _ _ K
     (equal_ok _ _ _ _ _ _ F A) (lower_ok _ _ _ _ _ _ F B)
     (equal_ok _ _ _ _ _ _ F C0) (equal_ok _ _ _ _ _ _ F E) H).
Qed.
