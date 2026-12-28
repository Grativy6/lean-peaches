(* 137 samples. Low-bit checks use Room B's masked Pascal sweep. *)
From Stdlib Require Import ZArith Arith Lia List Bool Sorting.Permutation.
Require Import CheckPascal PolynomialRows SplitRows MeterForm LastNode CellLaw
   DeepCells AnyRoster CounterAmounts ModelsAndTests RivalCount.
Import ListNotations.
Local Open Scope Z_scope.

Definition addresses:list Z :=
  [0;1;2;3;6;8;9;10;11;12;13;14;15;16;17;18;
   19;20;21;22;23;24;25;26;27;28;29;30;31;32;33;34;
   35;36;37;38;39;40;41;42;43;44;45;46;47;48;49;50;
   51;52;53;54;55;56;57;58;59;60;61;62;63;64;65;66;
   67;68;69;70;71;72;73;74;75;76;77;78;79;80;81;82;
   83;84;85;86;87;88;89;90;91;92;93;94;95;96;97;98;
   99;100;101;102;103;104;105;106;107;108;109;110;111;112;113;114;
   115;116;117;118;119;120;121;122;123;124;125;126;127;132;133;134;
   135;136;137;255;275;389;391;1156;2146].
Definition floorOK xs := forall i,In i xs -> (127<=cost i xs)%nat.
Definition meter xs := ready 137 134 xs /\ floorOK xs.
Definition rate := ask 134.
Definition fullCost xs := sumOn (rate xs) xs.
Definition rows xs := sumOn (fun i=>radius i xs) xs.
Definition states xs := sumOn (fun i=>Nat.pow 2 (cost i xs-127)) xs.

Lemma fact137 : unit_at 137 134.
Proof.
  assert (u:depth (fact 137)=134%nat) by (vm_compute;reflexivity).
  destruct (extract (fact 137) ltac:(vm_compute;discriminate)) as [j a].
  exists j;now rewrite u in a.
Qed.

Fixpoint distinctB (xs:list Z) :=
   match xs with []=>true | i::ys=>negb (existsb (Z.eqb i) ys) && distinctB ys end.
Lemma distinctProof xs : distinctB xs=true -> NoDup xs.
Proof.
  induction xs as [|i xs ih];[constructor|].
  cbn [distinctB]. rewrite Bool.andb_true_iff,Bool.negb_true_iff.
  intros [a b];constructor;[|now apply ih].
  intro mem. assert (existsb (Z.eqb i) xs=true) by
    (apply existsb_exists;exists i;split;[assumption|apply Z.eqb_refl]). congruence.
Qed.
Definition passes i :=
   let q:=(134+rate addresses i)%nat in
     (0<=?i) && Nat.leb 127 (cost i addresses) && Nat.leb (rate addresses i) 13 &&
       (snd (sweep (Z.ones (Z.of_nat q)) i 137)=?0).

Lemma tested : forallb passes addresses=true.
Proof. vm_compute;reflexivity. Qed.
Lemma facts i (mem:In i addresses) :
   0<=i /\ (127<=cost i addresses)%nat /\ (rate addresses i<=13)%nat /\
   deep (rate addresses i) (count 137 i).
Proof.
  pose proof tested as t;rewrite forallb_forall in t;specialize (t i mem).
  unfold passes in t;cbv zeta in t.
  rewrite !Bool.andb_true_iff,Z.leb_le,!Nat.leb_le,Z.eqb_eq in t.
  destruct t as [[[pos low] cheap] value].
  split;[assumption|split;[assumption|split;[assumption|]]].
  apply (proj1 (clear _ _ _ _ fact137)). rewrite <-truthful by lia.
  pose proof (proj2 (sweep_ok (134+rate addresses i) i 137)) as v.
  rewrite value,Z.sub_0_r in v;exact v.
Qed.

Theorem complete : meter addresses.
Proof.
  split.
  - split;[exact fact137|split;[apply distinctProof;vm_compute;reflexivity|]].
    split;[reflexivity|split;intros i mem;pose proof (facts _ mem);tauto].
  - intros i m;exact (proj1 (proj2 (facts _ m))).
Qed.

Theorem numbers : fullCost addresses=351%nat /\ rows addresses=997%nat /\ states addresses=2816%nat.
Proof. vm_compute;repeat split. Qed.

Local Open Scope nat_scope.

Lemma shape xs (ok:meter xs) : exists g, same xs addresses g.
Proof.
  pose proof (proj1 ok) as h;pose proof (proj1 complete) as ref.
  apply (match_all _ _ _ (whole _ _ _ h) (whole _ _ _ ref)).
  - now rewrite (proj1 (proj2 (proj2 h))),(proj1 (proj2 (proj2 ref))).
  - exact (proj1 (proj2 (proj2 (proj2 h)))).
Qed.

Theorem any_numbers xs (ok:meter xs) :
   fullCost xs=351 /\ rows xs=997 /\ states xs=2816.
Proof.
  destruct (shape _ ok) as [g iso]. destruct numbers as [a [b c]].
  split.
  - rewrite <-a;exact (same_total _ _ _ iso (fun r d=>r+d-134)).
  - split;[rewrite <-b;exact (same_total _ _ _ iso (fun _ d=>d))|].
    rewrite <-c;exact (same_total _ _ _ iso (fun r _=>2^(r-127))).
Qed.
Lemma ceiling xs (ok:meter xs) : forall i,In i xs -> rate xs i<=13.
Proof.
  destruct (shape _ ok) as [g iso].
  apply (same_upper _ _ _ iso (fun r d=>r+d-134) 13).
  intros j m;exact (proj1 (proj2 (proj2 (facts j m)))).
Qed.
Theorem exact xs B t (ok:meter xs) (late:13<=B) :
    supported 137 xs t B <-> forall i,In i xs -> rate xs i<=t i.
Proof.
  apply (precise _ _ _ _ _ (proj1 ok)).
  intros i m;exact (Nat.le_trans _ _ _ (ceiling xs ok i m) late).
Qed.

Definition possible B m :=
  exists xs, meter xs /\ exists t, sumOn t xs<=m /\ supported 137 xs t B.
Theorem any_list_351 B m (late:13<=B) : possible B m <-> 351<=m.
Proof.
  split.
  - intros [xs [ok [t [bound safe]]]].
    pose proof (monotone_sum _ _ _ (proj1 (exact _ _ _ ok late) safe)) as pay.
    change (fullCost xs<=sumOn t xs) in pay. rewrite (proj1 (any_numbers _ ok)) in pay;lia.
  - intro bound. exists addresses;split;[exact complete|exists (rate addresses);split].
    + change (fullCost addresses<=m);now rewrite (proj1 numbers).
    + apply (proj2 (exact _ _ _ complete late));intros;lia.
Qed.

Theorem fail_one xs t i (ok:meter xs) (mem:In i xs) (miss:t i<rate xs i) :
   exists f, model 137 f /\ reads 137 xs t f /\ forall n,(0<=n)%Z ->
       near i n (radius i xs) -> ~deep 13 (f n).
Proof.
  destruct (withhold _ _ _ _ _ (proj1 ok) mem miss) as [f [a [b c]]].
  exists f;split;[assumption|split;[assumption|]].
  intros n pos h yes;exact (c _ pos h (falls _ _ _ (ceiling _ ok _ mem) yes)).
Qed.
