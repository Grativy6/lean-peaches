From Stdlib Require Import List ZArith Arith Bool Lia.
Require Import ResidueRow TurnsScreen LiftLabels LabelProgram AllExponents.
Import ListNotations.
Require Import CutoffSteps JoinPrefix EighteenRows SortedGap.
Local Open Scope nat_scope.

Definition leftPrimes := [19;23;37;47;53;59;67;79;17;31].
Definition rightPrimes := [29;41;43;61;71;73].
Definition bank n := fits 82 n 4200.

Local Open Scope Z_scope.
Definition goal : Z := 2^4200.
Definition residues p :=
  map Z.of_nat (filter (fun i=>smallValue p i=?goal mod p) (seq 0 (Z.to_nat p))).
Definition extend q (prior:Z*list Z) :=
  let good:=residues q in
  let a:=fst prior in
  (a*q,flat_map (fun x=>
     filter (fun v=>existsb (Z.eqb (v mod q)) good)
            (map (fun i=>x+a*Z.of_nat i) (seq 0 (Z.to_nat q)))) (snd prior)).
Fixpoint combine qs := match qs with
 | []=>(1,[0])
 | p::ps=>extend (Z.of_nat p) (combine ps)
 end.
Definition paidFor (xs:list nat) :=
  forallb (fun p=>isPrime p && (16 <? p)%nat && (p <=? 82)%nat) xs.

Lemma kept n p (h:bank n) (pr:D.prime p) (cap:(16<p<=82)%nat) :
    In (Z.of_nat n mod Z.of_nat p) (residues (Z.of_nat p)).
Proof.
  unfold residues. rewrite Nat2Z.id,<-Nat2Z.inj_mod.
  apply in_map;apply filter_In;split;[apply in_seq;pose proof (Nat.mod_upper_bound n p ltac:(lia));lia|].
  apply Z.eqb_eq. rewrite get by lia. unfold val. rewrite <-Nat2Z.inj_mod.
  rewrite <- (row_digit _ _ _ pr (proj1 cap)),(h _ pr (proj1 cap) (proj2 cap)).
  rewrite Nat2Z.inj_mod,Nat2Z.inj_pow;easy.
Qed.
Theorem assembled n ps (g:bank n) (ok:paidFor ps=true) :
   0<fst (combine ps) /\ In (Z.of_nat n mod fst (combine ps)) (snd (combine ps)).
Proof.
  induction ps as [|p ps IH].
  - change (0<1 /\ In (Z.of_nat n mod 1) [0]). rewrite Z.mod_1_r;split;[lia|left;easy].
  - unfold paidFor in ok. cbn [forallb] in ok.
    rewrite !andb_true_iff,prime_test,Nat.ltb_lt,Nat.leb_le in ok.
    destruct ok as [[[pr lo] hi] tail].
    specialize (IH tail). cbn [combine];unfold extend.
    destruct (combine ps) as [m xs] eqn:E.
    cbn [fst snd] in IH |- *. destruct IH as [pos h].
    split;[nia|].
    set (x:=Z.of_nat n mod (m*Z.of_nat p)).
    assert (r:x mod m=Z.of_nat n mod m) by
      (unfold x;apply Z.mod_mod_divide,Z.divide_factor_l).
    assert (a:0<=x<m*Z.of_nat p) by (unfold x;apply Z.mod_pos_bound;nia).
    assert (l:0<=x/m<Z.of_nat p) by (split;[apply Z.div_pos|apply Z.div_lt_upper_bound];lia).
    apply in_flat_map. exists (x mod m);split;[now rewrite r|].
    apply filter_In;split.
    + apply in_map_iff;exists (Z.to_nat (x/m));split.
      * rewrite Z2Nat.id by lia;pose proof (Z.div_mod x m ltac:(lia));lia.
      * apply in_seq;lia.
    + apply existsb_exists;exists (Z.of_nat n mod Z.of_nat p);split.
      * apply kept;easy.
      * apply Z.eqb_eq. unfold x;apply Z.mod_mod_divide,Z.divide_factor_r.
Qed.

Definition X:=combine leftPrimes.
Definition Y:=combine rightPrimes.
Lemma both n (h:bank n) :
    In (Z.of_nat n mod fst X) (snd X) /\ In (Z.of_nat n mod fst Y) (snd Y).
Proof. exact (conj (proj2 (assembled n leftPrimes h ltac:(vm_compute;reflexivity)))
   (proj2 (assembled n rightPrimes h ltac:(vm_compute;reflexivity)))). Qed.
Lemma size : fst X=6628593847892771 /\ fst Y=16164465701 /\
    length (snd X)=15%nat /\ length (snd Y)=288%nat.
Proof. vm_compute;repeat split. Qed.
