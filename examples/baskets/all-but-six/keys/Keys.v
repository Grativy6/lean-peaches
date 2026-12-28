From Stdlib Require Import Arith Bool Lia.
Require Import RunNames LineItems EveryQuote DecisionTime SlotRepair WarningFile Invoice.

Definition Enough : bool -> Mark -> Prop :=
fun mode ask => allN (fun k => allN (fun n => allMap (fun w =>
   implies (allN (fun z => implies (Wanted z)
      (implies (eqB (ask z) lit) (Reach k n w mode z)))) (EveryCode k n w mode))))
.

Definition MustAsk : bool -> Mark -> Prop :=
fun mode ask => both (eqB (ask Seven) lit) (both (eqB (ask Nine) lit)
   (implies (eqB mode lit) (eqB (ask two) lit)))
.

Definition KeyLaw : Prop :=
allB (fun mode => eachMark (fun ask => iffP (Enough mode ask) (MustAsk mode ask)))
.

Lemma cannot_skip k n w mode hit z (t:SoundList k n w mode hit)
    (v:Wanted z) (gap:hit z=false)
    (others:allTests 16 (fun i => sameN i six || sameN i z || hit i)=true)
    (ask:Mark) (policy:Enough mode ask) : ask z=true.
Proof.
  destruct (ask z) eqn:e;[reflexivity|].
  assert (all:EveryCode k n w mode).
  { apply policy. intros i [l g] y. apply (proj2 (t i l)).
    assert (ne:i<>z).
    { intro h. subst i. exact (Bool.diff_false_true (eq_trans (eq_sym e) y)). }
    pose proof (proj1 (allTests_iff _ _) others i l) as a.
    cbv beta in a. unfold sameN in a. rewrite (proj2 (Nat.eqb_neq _ _) g),
      (proj2 (Nat.eqb_neq _ _) ne) in a. exact a. }
  assert (bad:hit z=true) by exact (proj1 (t z (proj1 v)) (proj2 (all z) v)).
  congruence.
Qed.

Theorem key_law : KeyLaw.
Proof.
  intros mode ask.
  assert (a:Wanted two) by (change (2<16 /\ 2<>6);lia).
  assert (b:Wanted Seven) by (change (7<16 /\ 7<>6);lia).
  assert (c:Wanted Nine) by (change (9<16 /\ 9<>6);lia).
  split.
  - intro h. destruct mode.
    + split;[exact (cannot_skip _ _ _ _ _ _ closure_1 b eq_refl eq_refl ask h)|].
      split;[exact (cannot_skip _ _ _ _ _ _ closure_2 c eq_refl eq_refl ask h)|].
      intro ok. exact (cannot_skip _ _ _ _ _ _ closure_0 a eq_refl eq_refl ask h).
    + split;[exact (cannot_skip _ _ _ _ _ _ closure_3 b eq_refl eq_refl ask h)|].
      split;[exact (cannot_skip _ _ _ _ _ _ closure_4 c eq_refl eq_refl ask h)|].
      intro ok. discriminate.
  - intros [x [y z]] k n w haveAll. destruct mode.
    + apply gate_law. split;[exact (haveAll _ a (z eq_refl))|].
      split;[exact (haveAll _ b x)|exact (haveAll _ c y)].
    + apply WarningFile.pair_law. split;[exact (haveAll _ b x)|exact (haveAll _ c y)].
Qed.
