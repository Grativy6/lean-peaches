(* A separate finite pair in base 17. The first reading is the same
   ordinary count scaled by 2^16 * 16!. *)
From Stdlib Require Import List ZArith Bool PeanoNat Arith Lia.
Require Import PolynomialRows SlopeAt Tape19.
Import ListNotations.
Local Open Scope Z_scope.

Definition left x := 2^16*poly 16 x.
Definition fit := [3764683449368576;370199211540480;18649572966400;724020756480;
                 25276317696;880803840;9175040;0;65536].
Fixpoint eval (xs:list Z) (t:Z) :=
 match xs with []=>0|a::s=>a+t*eval s t end.
Definition right x := eval fit (2*x-13).
Definition pair m x := (left x mod m=37585 mod m /\ right x mod m=16254 mod m).
Definition pass m x :=
  (Z.eqb (left x mod m) (37585 mod m) && Z.eqb (right x mod m) (16254 mod m))%bool.

Lemma accurate m x : pass m x=true <-> pair m x.
Proof. unfold pass,pair. rewrite andb_true_iff,!Z.eqb_eq;easy. Qed.
Lemma shift_left m x y : (m|y-x) -> (m|left y-left x).
Proof.
  intro D. destruct (dp_ok x 16 m x y ltac:(rewrite Z.sub_diag;apply Z.divide_0_r) D) as [r R].
  unfold left. rewrite <-Z.mul_sub_distr_l,R. apply Z.divide_mul_r,Z.divide_mul_l;easy.
Qed.
Lemma shift_right m x y : (m|y-x) -> (m|right y-right x).
Proof.
  intro D. unfold right. generalize fit. intro xs;induction xs as [|u l IH];[cbn;apply Z.divide_0_r|].
  cbn [eval]. replace (u+(2*y-13)*eval l (2*y-13)-(u+(2*x-13)*eval l (2*x-13)))
    with ((2*y-13)*(eval l (2*y-13)-eval l (2*x-13))+(y-x)*(2*eval l (2*x-13))) by ring.
  apply Z.divide_add_r;[apply Z.divide_mul_r|apply Z.divide_mul_l];easy.
Qed.
Lemma replace_at m x y : 0<m -> (m|y-x) -> (pair m y <-> pair m x).
Proof.
  intros P D. unfold pair. rewrite (proj1 (congr _ _ _ P) (shift_left _ _ _ D)),
      (proj1 (congr _ _ _ P) (shift_right _ _ _ D));easy.
Qed.
Lemma reduce u v x : 0<u -> 0<v -> (u|v) -> pair v x -> pair u x.
Proof.
  intros U V M. unfold pair. rewrite <-!congr by easy.
  intros [A B]. split;[exact (Z.divide_trans _ _ _ M A)|exact (Z.divide_trans _ _ _ M B)].
Qed.

Definition next m (xs:list Z) :=
  flat_map (fun a=>map (fun i=>a+m*Z.of_nat i) (seq 0 17)) xs.
Definition survivors m xs := filter (pass (m*17)) (next m xs).
Definition exact m xs := forall n,pair m n <-> In (n mod m) xs.

Lemma init : exact 1 [0].
Proof.
  intro n. unfold pair. rewrite !Z.mod_1_r. cbn;tauto.
Qed.
Lemma lift m xs : 0<m -> exact m xs -> exact (m*17) (survivors m xs).
Proof.
  intros P E n. unfold survivors. rewrite filter_In,accurate.
  rewrite <-(replace_at (m*17) _ _ ltac:(nia) (rem (m*17) n ltac:(nia))).
  split;[intro H|tauto]. split;[|easy].
  pose proof (reduce m (m*17) n P ltac:(nia) ltac:(apply Z.divide_factor_l) H) as U.
  apply E in U. unfold next. apply in_flat_map. exists (n mod m). split;[easy|].
  apply in_map_iff. exists (Z.to_nat ((n/m) mod 17)).
  pose proof (Z.mod_pos_bound (n/m) 17 ltac:(lia)).
  split.
  - rewrite Z2Nat.id by lia. apply Z.mod_unique with (n/m/17).
    + left. pose proof (Z.mod_pos_bound n m P);nia.
    + pose proof (Z.div_mod n m ltac:(lia)). pose proof (Z.div_mod (n/m) 17 ltac:(lia)). nia.
  - apply in_seq. lia.
Qed.

Lemma one : exact 17 [1;9].
Proof.
  pose proof (lift 1 [0] ltac:(lia) init) as H.
  assert (E : survivors 1 [0]=[1;9]) by (vm_compute;reflexivity). rewrite E in H;exact H.
Qed.
Lemma two : exact 289 [52;43].
Proof.
  pose proof (lift 17 _ ltac:(lia) one) as H.
  assert (E : survivors 17 [1;9]=[52;43]) by (vm_compute;reflexivity). rewrite E in H;exact H.
Qed.
Lemma three : exact 4913 [43].
Proof.
  pose proof (lift 289 _ ltac:(lia) two) as H.
  assert (E : survivors 289 [52;43]=[43]) by (vm_compute;reflexivity). rewrite E in H;exact H.
Qed.
Lemma four : exact 83521 [].
Proof.
  pose proof (lift 4913 _ ltac:(lia) three) as H.
  assert (E : survivors 4913 [43]=[]) by (vm_compute;reflexivity). rewrite E in H;exact H.
Qed.
Lemma different19 : forall x,
  left x mod 19=15 -> x mod 19=5 /\ right x mod 19=7.
Proof.
  intro x. set (u:=x mod 19).
  assert (T : forallb (fun i=>negb ((left (Z.of_nat i) mod 19)=?15) ||
    ((Z.of_nat i=?5) && (right (Z.of_nat i) mod 19=?7))) (seq 0 19)=true) by (vm_compute;easy).
  pose proof (Z.mod_pos_bound x 19 ltac:(lia)) as V;fold u in V.
  rewrite forallb_forall in T. specialize (T (Z.to_nat u) ltac:(apply in_seq;lia)).
  rewrite Z2Nat.id in T by lia. pose proof (rem 19 x ltac:(lia)) as D. fold u in D.
  rewrite (proj1 (congr 19 _ _ ltac:(lia)) (shift_left _ _ _ D)),
      (proj1 (congr 19 _ _ ltac:(lia)) (shift_right _ _ _ D)).
  intro H. rewrite H,Z.eqb_refl in T. cbn [orb negb] in T. rewrite andb_true_iff,!Z.eqb_eq in T;easy.
Qed.
