From Stdlib Require Import Reals ZArith Psatz List Arith Ring.
Require Import ArrowRadicals ArrowFrame ArrowLabels.
Import ListNotations.
Open Scope Z_scope.

Definition arrows := [
  mark 0 0 6 6 (-12) 0 0 0 0;
  mark 0 0 6 6 12 0 0 0 0;
  mark (-12) 0 0 0 6 6 0 0 0;
  mark 12 0 0 0 6 6 0 0 0;
  mark (-6) (-6) 12 0 0 0 0 0 0;
  mark 6 6 12 0 0 0 0 0 0;
  mark 3 (-3) 3 (-3) 3 (-3) 3 1 0;
  mark (-3) 3 (-3) 3 (-3) 3 (-3) 1 0;
  mark 6 2 6 2 6 2 (-2) 0 1;
  mark (-6) (-2) (-6) (-2) (-6) (-2) 2 0 1;
  mark 3 1 3 1 3 1 (-1) (-1) (-1);
  mark (-3) (-1) (-3) (-1) (-3) (-1) 1 (-1) (-1)].
Definition center := mark 0 0 18 6 6 6 0 0 0.
Definition code (g:nat -> Z) :=
  let r := g 6%nat - g 7%nat in
  let s := g 8%nat - g 9%nat in
  let t := g 10%nat - g 11%nat in
  let h := 3*r-2*s-t in
  let d := 3*r+6*s+3*t in
  mark (12*(-g 2%nat+g 3%nat)+6*(-g 4%nat+g 5%nat)+d) (6*(-g 4%nat+g 5%nat)-h)
    (6*(g 0%nat+g 1%nat)+12*(g 4%nat+g 5%nat)+d) (6*(g 0%nat+g 1%nat)-h)
    (12*(-g 0%nat+g 1%nat)+6*(g 2%nat+g 3%nat)+d) (6*(g 2%nat+g 3%nat)-h) h
    (g 6%nat+g 7%nat-g 10%nat-g 11%nat) (g 8%nat+g 9%nat-g 10%nat-g 11%nat).

Definition bit m i := Z.of_nat (Nat.b2n (Nat.testbit m i)).
Fixpoint number (g:nat -> Z) k := match k with
 | O => 0
 | S i => number g i + 2^Z.of_nat i*g i end.
Lemma recover m k : number (bit m) k = Z.of_nat (m mod (2^k)).
Proof.
  induction k as [|j IH].
  - rewrite Nat.mod_1_r;easy.
  - change (number (bit m) j + 2^Z.of_nat j*bit m j = Z.of_nat (m mod (2^S j))).
    rewrite IH,Nat.pow_succ_r' ,Nat.mul_comm,Nat.Div0.mod_mul_r.
    unfold bit. rewrite Nat.testbit_spec',Nat2Z.inj_add,Nat2Z.inj_mul,Nat2Z.inj_pow;easy.
Qed.
Definition indexed := combine (seq 0 12) arrows.
Definition assemble (g:nat->Z) (xs:list (nat*label)) :=
  fold_right (fun p v => mix (times (g (fst p)) (snd p)) v) empty xs.
Lemma from_arrows g : assemble g indexed = code g.
Proof.
  unfold assemble,indexed,arrows,code.
  cbn [seq combine fold_right fst snd].
  apply by_fields;cbv [mix times empty a0 a5 b0 b5 c0 c5 h2 ha hb];ring.
Qed.

Open Scope nat_scope.
Definition tet := [2375;2405;2381;1424].
Definition oct := [1615;1639;1645;2480;2456;2450].
Definition cube := [58;57;10;9;54;53;6;5].
Definition ico := [1351;1381;1357;2747;2730;2750;1348;1365;1345;2744;2714;2738].
Definition dod := [47;35;44;32;31;19;28;16;62;59;42;49;8;22;14;55;41;1;4;21].
Definition masks := tet ++ oct ++ cube ++ ico ++ dod.

Open Scope R_scope.
Definition choose A B (m:nat) (xs:list (nat*label)) :=
  fold_right (fun p v => if Nat.testbit m (fst p) then add (actual A B (snd p)) v
                    else v) zero xs.
Definition chosen A B m := choose A B m indexed.
Lemma fold_transfer A B m xs :
  actual A B (assemble (bit m) xs)=choose A B m xs.
Proof.
  unfold assemble,choose. induction xs as [|[i t] xs IH].
  - apply actual_zero.
  - cbn [fold_right fst snd]. rewrite actual_add,actual_times,IH.
    unfold bit. destruct (Nat.testbit m i);
      cbn [Nat.b2n Z.of_nat];apply ext;unfold add,mul;cbn [px py pz];ring.
Qed.
Theorem selection A B m : actual A B (code (bit m))=chosen A B m.
Proof. rewrite <-from_arrows;apply fold_transfer. Qed.
