(* Reuse the signed shift law from #083 and Room B's Pascal row.
   On a power of two, the lower column is identically one. *)
From Stdlib Require Import Arith ZArith Lia PeanoNat Bool List.
Require Import OrbitCounts PublicCounter ShiftedRow.
Require RowScale.
Open Scope Z_scope.
Definition dark (x d:Z) := if x mod d =? 0 then 1 else 0.
Lemma split_dark x y d q : 0<d -> y-x=(2*q+1)*d ->
  dark x (2*d)+dark y (2*d)=dark x d.
Proof.
  intros P H. unfold dark. destruct (Z.eqb_spec (x mod d) 0) as [E|E].
  - apply Z.mod_divide in E as [r R];[|lia].
    assert (X : x mod (2*d)=0 <-> r mod 2=0).
    { rewrite !Z.mod_divide by lia. split.
      - intros [a A]. exists a. apply (proj1 (Z.mul_cancel_r r (a*2) d ltac:(lia)));nia.
      - intros [a ->]. exists a;nia. }
    assert (Y : y mod (2*d)=0 <-> r mod 2=1).
    { pose proof (Z.mod_pos_bound r 2 ltac:(lia)). pose proof (Z.div_mod r 2 ltac:(lia)).
      rewrite Z.mod_divide by lia. split.
      - intros [a A]. assert (r+2*q+1=a*2).
        { apply (proj1 (Z.mul_cancel_r _ _ d ltac:(lia)));nia. }
        lia.
      - intro L. exists (r/2+q+1);nia. }
    pose proof (Z.mod_pos_bound r 2 ltac:(lia)).
    destruct (Z.eqb_spec (x mod (2*d)) 0),(Z.eqb_spec (y mod (2*d)) 0);lia.
  - destruct (Z.eqb_spec (x mod (2*d)) 0) as [X|X].
    + apply Z.mod_divide in X as [a A];[|lia]. exfalso;apply E.
      apply Z.mod_divide;[lia|exists (a*2);nia].
    + destruct (Z.eqb_spec (y mod (2*d)) 0) as [Y|Y];[|easy].
      apply Z.mod_divide in Y as [a A];[|lia]. exfalso;apply E.
      apply Z.mod_divide;[lia|exists (a*2-2*q-1);nia].
Qed.
Open Scope nat_scope.

Definition spot k b n := if (RowScale.ways n k mod 2^b =? 0) then 1 else 0.
Lemma cast k b n : Z.of_nat (spot k b n)=dark (row n (S k)) (unit b).
Proof.
  unfold spot,dark,unit,pow. rewrite read_row,<-Nat2Z.inj_mod.
  destruct (Nat.eqb_spec (RowScale.ways n k mod 2^b) 0),
    (Z.eqb_spec (Z.of_nat (RowScale.ways n k mod 2^b)) 0);easy || lia.
Qed.
Lemma halves m b n :
    spot (pow m) (S b) n + spot (pow m) (S b) (n+pow (m+b))=spot (pow m) b n.
Proof.
  apply Nat2Z.inj. rewrite Nat2Z.inj_add,!cast,unit_step.
  pose proof (power m). destruct (lift m b n (S (pow m)) ltac:(lia)) as [q L].
  unfold error in L. replace (S (pow m)-pow m) with 1 in L by lia.
  rewrite row1,unit_step in L. apply (split_dark _ _ _ q).
  - unfold unit. pose proof (power b);lia.
  - nia.
Qed.

Lemma chunks m b j :
  total_rows (pow m) (S b) (j+pow (m+b)) + total_rows (pow m) (S b) j =
  total_rows (pow m) (S b) (pow (m+b)) + total_rows (pow m) b j.
Proof.
  induction j;[cbn [total_rows Nat.add];lia|].
  replace (S j+pow (m+b)) with (S (j+pow (m+b))) by lia.
  cbn [total_rows]. pose proof (halves m b j) as H. unfold spot in H;lia.
Qed.
Lemma initial k n : total_rows k 0 n=n.
Proof.
  induction n;[easy|]. cbn [total_rows]. rewrite Nat.mod_1_r,IHn. cbn;lia.
Qed.
Theorem uniform m b : seen (2^m) b=2^m.
Proof.
  unfold seen. rewrite Nat.log2_pow2 by lia. induction b.
  - rewrite Nat.add_0_r,initial;easy.
  - change (total_rows (pow m) (S b) (pow (m+S b))=pow m).
    rewrite more. pose proof (chunks m b (pow (m+b))) as L.
    change (total_rows (pow m) b (pow (m+b))=pow m) in IHb. lia.
Qed.
