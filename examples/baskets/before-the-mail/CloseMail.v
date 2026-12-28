From Stdlib Require Import Arith Lia Bool List Sorting.Permutation.
Import ListNotations.
Require Import RunNames LineItems BlindTables SecondPeak Overlap Ends PeelBack OddGap Postage TallyBook Labels WhereFrom Twice Shadow Levels OneScale.

Definition Paired : Row -> Prop :=
fun u => allN (fun x => Doubled (hits u x))
.

Definition ThreeLaw : Prop :=
allRows (fun r => implies (eqN (total r) three)
  (someN (fun x => deny (Doubled (hits r x)))))
.

Definition DiscardLaw : Prop :=
allRows (fun u => allRows (fun v => implies (Paired u) (implies (Paired v)
  (implies (Near three u v) (Near two u v)))))
.

Definition Locked : Row -> Row -> Row -> Row -> nat -> nat -> Prop :=
fun r s i1 i2 a b => both (Valid r s) (both (Valid i1 i2)
  (both (leN (addN a b) three)
    (both (Near a (Side off r s) (Side off i1 i2))
          (Near b (Side lit r s) (Side lit i1 i2)))))
.

Definition ScaleFixedLaw : Prop :=
allRows (fun r => allRows (fun s => allRows (fun i1 => allRows (fun i2 => allN (fun a => allN (fun b => implies (Locked r s i1 i2 a b) (eqN (timesAll r) (timesAll i1))))))))
.

Definition UnchangedLaw : Prop :=
allRows (fun r => allRows (fun s => allRows (fun i1 => allRows (fun i2 => allN (fun a => allN (fun b => implies (Locked r s i1 i2 a b) (both (sameBag r i1)
  (sameBag (Side off r s) (Side off i1 i2)))))))))
.

Theorem three_law : ThreeLaw.
Proof.
  intros r h. change (length r=3) in h.
  destruct r as [|x [|y [|z [|s t]]]];cbn [length] in h;try lia.
  destruct (Nat.eq_dec x y)as [a|a].
  - subst y. exists z. intros [k e]. unfold hits,eqN,addN in e. cbn [count_occ] in e.
    destruct (Nat.eq_dec x z),(Nat.eq_dec z z);lia.
  - destruct (Nat.eq_dec x z)as [b|b].
    + subst z. exists y. intros [k e]. unfold hits,eqN,addN in e. cbn [count_occ] in e.
      destruct (Nat.eq_dec x y),(Nat.eq_dec y y);lia.
    + exists x. intros [k e]. unfold hits,eqN,addN in e. cbn [count_occ] in e.
      destruct (Nat.eq_dec x x),(Nat.eq_dec y x),(Nat.eq_dec z x);lia.
Qed.

Lemma trim u v p q (a:Paired u) (b:Paired v)
  (l:length p=3) (r:length q<=3) (h:sameBag (u++p) (v++q)) : Near 2 u v.
Proof.
  destruct (three_law p l)as [x odd].
  assert (mem:In x p).
  { destruct (in_dec Nat.eq_dec x p)as [f|f];[exact f|].
    exfalso. apply odd. exists 0. exact (hit_none p x f). }
  assert (other:In x q).
  { destruct (in_dec Nat.eq_dec x q)as [s|s];[exact s|].
    destruct (a x)as [i e]. destruct (b x)as [j f].
    pose proof (offset u v p q h x)as eq. pose proof (hit_none q x s).
    exfalso. apply odd. exists (j-i). unfold eqN,addN in *. lia. }
  pose proof (cut_step _ _ mem)as g. pose proof (cut_step _ _ other)as k.
  pose proof (Permutation_length g)as c. pose proof (Permutation_length k)as d.
  cbn [length] in c,d.
  exists (eraseOne x p),(eraseOne x q). unfold leN,total. split;[lia|]. split;[lia|].
  apply (proj2 (Permutation_count_occ Nat.eq_dec _ _)). intro y.
  pose proof (proj1 (Permutation_count_occ Nat.eq_dec _ _) h y)as e.
  rewrite !count_occ_app,(proj1 (Permutation_count_occ Nat.eq_dec _ _) g y),
    (proj1 (Permutation_count_occ Nat.eq_dec _ _) k y)in e.
  cbn [count_occ] in e. unfold unite. rewrite !count_occ_app. destruct (Nat.eq_dec x y);lia.
Qed.

Theorem discard_law : DiscardLaw.
Proof.
  intros u v a b [p [q [l [r h]]]]. change (length p<=3) in l. change (length q<=3) in r.
  destruct (Nat.eq_dec (length p) 3)as [c|c].
  - exact (trim u v p q a b c r h).
  - destruct (Nat.eq_dec (length q) 3)as [d|d].
    + exact (reverse_law _ _ _ (trim v u q p b a d l (Permutation_sym h))).
    + exists p,q. unfold leN,total,two. split;[lia|]. split;[lia|exact h].
Qed.

Theorem scale_fixed_law : ScaleFixedLaw.
Proof.
  intros r s i j a b [h [d [e [f g]]]].
  change (a+b<=3)in e.
  destruct (width_law _ _ h)as [hr hs]. destruct (width_law _ _ d)as [hi hj].
  assert (a<=1 \/ b<=1)by lia. destruct H as [p|p].
  - exact (near_scale_law r i hr hi (higher_law _ _ _ _ p f)).
  - apply (one_scale_law _ s _ j). split;[split;[exact hs|exact (proj1 (proj2 (proj2 h)))]|].
    split;[split;[exact hj|exact (proj1 (proj2 (proj2 d)))]|].
    exact (higher_law _ _ _ _ p g).
Qed.

Theorem unchanged_law : UnchangedLaw.
Proof.
  intros r s i j a b ok.
  pose proof (scale_fixed_law _ _ _ _ _ _ ok)as same.
  destruct ok as [h [d [e [f _]]]]. change (a+b<=3) in e.
  pose proof (proj1 (width_law _ _ h)) as hr. pose proof (proj1 (width_law _ _ d)) as hi.
  change (Near a (Sheet off (timesAll r) r) (Sheet off (timesAll i) i)) in f.
  unfold eqN in same. rewrite <-same in hi,f.
  assert (l:Paired (Sheet off (timesAll r) r)) by (intro x;exact (pair_price_law _ _ x hr)).
  assert (k:Paired (Sheet off (timesAll r) i)) by (intro x;exact (pair_price_law _ _ x hi)).
  assert (p:sameBag r i).
  { apply (first_law _ _ _ hr hi same).
    apply (discard_law _ _ l k). exact (higher_law a 3 _ _ ltac:(unfold leN;lia) f). }
  split;[exact p|].
  change (sameBag (Sheet off (timesAll r) r) (Sheet off (timesAll i) i)).
  rewrite same. now apply sheet_perm.
Qed.
