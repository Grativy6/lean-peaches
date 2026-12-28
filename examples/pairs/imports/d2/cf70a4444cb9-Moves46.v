(* Two certificates on ordinary binary row trees. The first test allows
   the depth and width to advance together. The second advances only the
   width, doubling the count at every later step. *)
From Stdlib Require Import Arith Lia List.
Require Import AffineRows PlanTree46 Suffixes WidthCounts.
Import ListNotations.
Open Scope nat_scope.

Fixpoint sliding (t:tree) l d :=
  match t with
  | flat e => e <? d
  | live e => e <=? d
  | fork a b =>
      match l with
      | 0 => false
      | S w => (sliding a w d && sliding b w d)%bool
      end
  end.

Fixpoint doubling (t:tree) l d :=
  match t with
  | flat _ => true
  | live e => d-e <=? l
  | fork a b =>
      match l with
      | 0 => false
      | S w => (doubling a w d && doubling b w d)%bool
      end
  end.

Theorem slide t : forall l d, sliding t l d=true -> forall L D,
  l<=L -> d<=D -> at_width (S L) (S D) t = at_width L D t.
Proof.
  induction t as [e|e|a A b B];intros l d h L D x y;cbn [sliding at_width] in *.
  - apply Nat.ltb_lt in h.
    assert (U : e < S D) by lia. assert (V : e < D) by lia.
    rewrite (proj2 (Nat.leb_gt _ _) U),(proj2 (Nat.leb_gt _ _) V). reflexivity.
  - apply Nat.leb_le in h. f_equal. lia.
  - destruct l as [|l],L as [|L];try discriminate;try lia.
    apply Bool.andb_true_iff in h. destruct h as [u v].
    cbn [merge Nat.pred]. rewrite (A l d u L D), (B l d v L D);lia.
Qed.

Theorem double t : forall l d, doubling t l d=true -> forall L,
  l<=L -> at_width (S L) d t = 2*at_width L d t.
Proof.
  induction t as [e|e|a A b B];intros l d h L x;cbn [doubling at_width] in *.
  - destruct (d<=?e); [rewrite Nat.pow_succ_r | ];lia.
  - apply Nat.leb_le in h. replace (S L-(d-e)) with (S (L-(d-e))) by lia.
    rewrite Nat.pow_succ_r;lia.
  - destruct l as [|l],L as [|L];try discriminate;try lia.
    apply Bool.andb_true_iff in h. destruct h as [u v].
    cbn [merge Nat.pred]. rewrite (A l d u L), (B l d v L);lia.
Qed.

Definition rows d w := at_width w d plan46.
Theorem meaning d w n c : positions 46 w d n c <-> rows d w=c.
Proof. apply row46. Qed.

Definition mass d :=
  if d=?8 then 8 else if d=?9 then 11 else if d=?10 then 13
  else if d=?11 then 11 else 15.
Definition later t :=
  8*2^(t-2) + 10*2^(t-3) + 11*2^(t-4) + 4*2^(t-5) + 4*2^(t-6).
Definition sweep d t := mass d * 2^t + later t.

Lemma settled d : 12<=d -> mass d=15.
Proof.
  intro h. unfold mass.
  repeat match goal with |- context[d =? ?i] =>
    rewrite (proj2 (Nat.eqb_neq d i) ltac:(lia)) end.
  reflexivity.
Qed.

Lemma twice d t : 6<=t -> sweep d (S t) = 2*sweep d t.
Proof.
  intro h. unfold sweep,later.
  replace (S t-2) with (S (t-2)) by lia.
  replace (S t-3) with (S (t-3)) by lia.
  replace (S t-4) with (S (t-4)) by lia.
  replace (S t-5) with (S (t-5)) by lia.
  replace (S t-6) with (S (t-6)) by lia.
  rewrite !Nat.pow_succ_r by lia. ring.
Qed.

Definition sample d := (doubling plan46 (d+5) d &&
   forallb (fun t => rows d (d-1+t)=?sweep d t) (seq 0 7))%bool.

Lemma samples : forallb sample (seq 8 5)=true.
Proof. vm_compute; reflexivity. Qed.
Lemma settles : sliding plan46 11 12=true.
Proof. vm_compute; reflexivity. Qed.

Lemma short d : 8<=d -> d<=12 -> forall t, rows d (d-1+t)=sweep d t.
Proof.
  intros h k.
  pose proof (proj1 (forallb_forall _ _) samples d (proj2 (in_seq _ _ _) (conj h (le_n_S _ _ k)))) as a.
  unfold sample in a. apply Bool.andb_true_iff in a. destruct a as [b v].
  assert (first : forall t, t<7 -> rows d (d-1+t)=sweep d t).
  { intros t g. apply Nat.eqb_eq. apply (proj1 (forallb_forall _ _) v).
    apply in_seq. lia. }
  induction t as [|t ih];[apply first;lia|].
  destruct (le_dec 6 t) as [u|u];[|apply first;lia].
  rewrite twice by lia. rewrite <-ih. rewrite Nat.add_succ_r. apply (double _ _ _ b);lia.
Qed.

Theorem all_widths d : 8<=d -> forall t, rows d (d-1+t)=sweep d t.
Proof.
  intro h. induction d as [|d ih];[lia|]. intro t.
  destruct (le_dec 12 d) as [k|k];[|apply short;lia].
  replace (S d-1+t) with (S (d-1+t)) by lia.
  transitivity (rows d (d-1+t)).
  - apply (slide _ _ _ settles);lia.
  - rewrite ih by lia. unfold sweep. rewrite !settled by lia. reflexivity.
Qed.
