(* Height, degree and evaluation bounds for a translated coefficient. *)
From Stdlib Require Import Arith ZArith List Lia.
Require Import PolynomialRows SplitRows HighFactors RowPolys TapeShift.
Open Scope Z_scope.
Import ListNotations.

Fixpoint mass (p:tape) := match p with
| []=>0 | a::q=> Z.abs a+mass q end.
Definition limited (h:Z) p := forall c,In c p -> Z.abs c<=h.

Lemma positive_mass p : 0<=mass p.
Proof. induction p;cbn [mass];lia. Qed.
Lemma mass_add p q : mass (add p q)<=mass p+mass q.
Proof.
  revert q;induction p as [|a p I];intros [|b q];cbn [add mass];try lia.
  specialize (I q). lia.
Qed.
Lemma mass_scale c p : mass (scale c p)=Z.abs c*mass p.
Proof.
  induction p as [|a p I];unfold scale in *;cbn [map mass];[ring|].
  rewrite Z.abs_mul,I;ring.
Qed.
Lemma mass_binds p : limited (mass p) p.
Proof.
  induction p as [|a p I];[intros c H;contradiction|].
  intros c [<-|H];cbn [mass];[pose proof (positive_mass p);lia|specialize (I c H);lia].
Qed.
Lemma bound_val x p : 1<=x -> Z.abs (val x p) <= mass p*x^Z.of_nat (length p).
Proof.
  intro H. induction p as [|a p I];cbn [mass length val];[lia|].
  rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia.
  eapply Z.le_trans;[apply Z.abs_triangle|]. rewrite Z.abs_mul,(Z.abs_eq x) by lia.
  assert (U:1<=x^Z.of_nat (length p)).
  { pose proof (Z.pow_pos_nonneg x (Z.of_nat (length p)) ltac:(lia) ltac:(lia));lia. }
  assert (T:Z.abs a<=Z.abs a*(x*x^Z.of_nat (length p))) by
    (assert (V:1<=x*x^Z.of_nat (length p)) by nia;nia).
  rewrite Z.mul_add_distr_r. apply Z.add_le_mono;[exact T|].
  eapply Z.le_trans;[apply Z.mul_le_mono_nonneg_l;[lia|exact I]|].
  replace (x*(mass p*x^Z.of_nat (length p))) with (mass p*(x*x^Z.of_nat (length p))) by ring;lia.
Qed.

Fixpoint column (p:tape) (i:nat) : tape :=
  match p with
  | []=>[]
  | a::q=> match i with
    | O=>a::q
    | S j=>add (column q j) (0::column q (S j)) end
  end.
Lemma column_at p i x : val x (column p i)=key i x p.
Proof.
  revert i;induction p as [|a p I];intro i.
  - change (0=atIndex i []);now rewrite empty.
  - destruct i;[symmetry;apply base_key|]. cbn [column].
    rewrite one_step,add_at. cbn [val]. rewrite !I;ring.
Qed.
Lemma column_size p i : (length (column p i)<=length p)%nat.
Proof.
  revert i;induction p;intros [|i];cbn [column];try lia.
  rewrite len_add. cbn [length]. pose proof (IHp i);pose proof (IHp (S i));lia.
Qed.
Lemma mass_column h p : 0<=h -> limited h p ->
  forall r,mass (column p r) <= h * bits (length p).
Proof.
  intros P. induction p as [|c p I];intros B [|i];cbn [length column mass];try (change (0<=h*1);lia).
  - assert (H:Z.abs c<=h) by (apply B;now left).
    specialize (I ltac:(intros u U;apply B;now right) O).
    assert (E:column p 0=p) by (destruct p;easy).
    rewrite E in I. rewrite twice.
    pose proof (positive (length p));nia.
  - specialize (I ltac:(intros u U;apply B;now right)).
    eapply Z.le_trans;[apply mass_add|].
    cbn [mass]. rewrite twice.
    pose proof (I i). pose proof (I (S i));lia.
Qed.

Lemma block_power a b : (bits a)^Z.of_nat b=bits (a*b).
Proof. unfold bits. rewrite Nat2Z.inj_mul,Z.pow_mul_r by lia;reflexivity. Qed.

Lemma one_read p d L x u r :
   (length p<=S d)%nat -> limited (bits L) p -> 1<=x<bits (S u) ->
   Z.abs (key r x p) <= bits (L+(d+1)*(u+2)).
Proof.
  intros D H [X U]. rewrite <-column_at.
  eapply Z.le_trans;[exact (bound_val _ _ X)|].
  replace (L+(d+1)*(u+2))%nat with (L+S d+S u*S d)%nat by ring.
  rewrite concat,(concat L),<-block_power.
  apply Z.mul_le_mono_nonneg;[apply positive_mass| |apply Z.pow_nonneg;lia|].
  - pose proof (positive L). eapply Z.le_trans;[apply (mass_column (bits L) _ ltac:(lia) H)|].
    apply Z.mul_le_mono_nonneg_l;[lia|now apply bits_mono].
  - eapply Z.le_trans;[apply (Z.pow_le_mono_l x (bits (S u)));split;lia|].
    apply Z.pow_le_mono_r;[apply positive|pose proof (column_size p r);lia].
Qed.
Theorem read_bound p q d L x y u v r :
   (length p<=S d)%nat -> (length q<=S d)%nat ->
   limited (bits L) p -> limited (bits L) q ->
   1<=x<bits (S u) -> 0<=y<bits (S v) ->
   Z.abs (pairKey p q y r x)<=bits (L+(d+1)*(u+2)+S v).
Proof.
  intros D E P Q X [Y V].
  pose proof (one_read _ _ _ _ _ r D P X) as A.
  pose proof (one_read _ _ _ _ _ r E Q X) as B.
  unfold pairKey. eapply Z.le_trans;[apply Z.abs_triangle|].
  rewrite Z.abs_mul,(Z.abs_eq y) by lia. rewrite concat.
  set (a:=bits (L+(d+1)*(u+2))) in *. assert (0<a) by apply positive. nia.
Qed.

Definition line p q r := add (column p r) (0::column q r).
Lemma line_at p q i x : val x (line p q i)=pairKey p q x i x.
Proof.
  unfold line,pairKey. rewrite add_at. cbn [val]. rewrite !column_at;ring.
Qed.
Lemma line_cost p q d L i :
   (length p<=S d)%nat -> (length q<=S d)%nat ->
   limited (bits L) p -> limited (bits L) q ->
   (length (line p q i)<=d+2)%nat /\ mass (line p q i)<=bits (L+(d+2)).
Proof.
  intros D E P Q. unfold line. split.
  - rewrite len_add. cbn [length]. pose proof (column_size p i). pose proof (column_size q i). lia.
  - eapply Z.le_trans;[apply mass_add|]. cbn [mass]. rewrite concat.
    replace (d+2)%nat with (S (S d)) by lia. rewrite twice.
    pose proof (positive L).
    pose proof (mass_column (bits L) _ ltac:(lia) P i).
    pose proof (mass_column (bits L) _ ltac:(lia) Q i).
    pose proof (bits_mono _ _ D). pose proof (bits_mono _ _ E). nia.
Qed.
