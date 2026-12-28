From Stdlib Require Import NArith List Bool Lia PeanoNat Sorting.Permutation.
Require Import Candidates Inspect SmallMessages LocalTalk ColorCover.
Import ListNotations.
Open Scope N_scope.


Definition item (xs:list N) (i:N) := nth (N.to_nat i) xs 0.
Definition fiveIds:list N := [0;1;2;3;4].
Definition ten:list N := [0;1;2;3;4;5;6;7;8;9].
Definition four:list N := [0;1;2;3].
Definition star (i:N) := nth (N.to_nat i) [[0;1;2;3];[0;4;5;6];[1;4;7;8];[2;5;7;9];[3;6;8;9]] [].
Fixpoint fresh (xs:list N) := match xs with []=>true | a::ys=>negb (existsb (N.eqb a) ys) && fresh ys end.
Definition has (xs:list N) (x:N) := existsb (N.eqb x) xs.
Definition rearr (xs ys:list N) :=
  (fresh xs && fresh ys) && (forallb (has ys) xs && forallb (has xs) ys).

Theorem has_law (xs:list N) (i:N) : has xs i=true <-> In i xs.
Proof.
  unfold has. rewrite existsb_exists. split.
  - intros [j [m e]]. apply N.eqb_eq in e. now subst j.
  - intros i0. exists i. split. exact i0. apply N.eqb_refl.
Qed.
Theorem fresh_law (xs:list N) (h:fresh xs=true) : NoDup xs.
Proof.
  induction xs as [|a xs ih]. constructor.
  cbn [fresh] in h. apply andb_true_iff in h. destruct h as [h q].
  constructor. intros m. apply has_law in m. unfold has in m. rewrite m in h. discriminate. exact (ih q).
Qed.
Theorem rearr_law (xs ys:list N) (h:rearr xs ys=true) : Permutation xs ys.
Proof.
  unfold rearr in h. repeat rewrite andb_true_iff in h.
  destruct h as [[a b] [c d]]. apply NoDup_Permutation.
  - exact (fresh_law _ a).
  - exact (fresh_law _ b).
  - intros i. split;intro m;apply has_law.
    + exact (proj1 (forallb_forall _ _) c i m).
    + exact (proj1 (forallb_forall _ _) d i m).
Qed.

Definition Fan (u:N) (g:N->Code) (r:N->N) :=
  forall i,In i fiveIds -> In (g i) (choices u None) /\ Permutation (map r (star i)) (rows (g i)) /\
    forall j,In j fiveIds -> g i=g j -> i=j.
Definition name (u i:N) := nth (N.to_nat i) (choices u None) (0,0).
Definition edge (u k:N) :=
  let vs:=nth (N.to_nat k) [(0,1);(0,2);(0,3);(0,4);(1,2);(1,3);(1,4);(2,3);(2,4);(3,4)] (0,0) in
  N.lor (snd (name u (fst vs))) (snd (name u (snd vs))).
Definition chart (u:N) := forallb (fun i =>
  (existsb (sameCode (name u i)) (choices u None) && rearr (map (edge u) (star i)) (rows (name u i))) &&
  forallb (fun j => negb (sameCode (name u i) (name u j)) || N.eqb i j) fiveIds) fiveIds.

Theorem chart_table_law : forallb (fun t => negb (Nat.eqb (multiplicity (fst t)) 5) || chart (fst t)) quartets=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque rows quartets choices name edge multiplicity star fiveIds.
Theorem same_law (t s:Code) : sameCode t s=true <-> t=s.
Proof.
  destruct t as [a b],s as [c d]. unfold sameCode. cbn [fst snd].
  rewrite andb_true_iff,!N.eqb_eq. split;intros e;[destruct e|inversion e];now subst.
Qed.
Theorem chart_law (u:N) (h:multiplicity u=5%nat) : Fan u (name u) (edge u).
Proof.
  pose proof (eq_trans (bare_law u) h) as k.
  assert (ex:exists t, In t (choices u None)).
  { destruct (choices u None);try discriminate. eexists. left. reflexivity. }
  destruct ex as [t it]. apply choices_law in it. destruct it as [m [e _]].
  pose proof (proj1 (forallb_forall _ _) chart_table_law t m) as v.
  cbv beta in v. rewrite e,h in v. cbn [Nat.eqb negb orb] in v.
  intros i hi. unfold chart in v. pose proof (proj1 (forallb_forall _ _) v i hi) as a.
  cbv beta in a. repeat rewrite andb_true_iff in a. destruct a as [[b p] z].
  split.
  - apply existsb_exists in b. destruct b as [s [i0 eq]]. apply same_law in eq. now rewrite eq.
  - split. exact (rearr_law _ _ p).
    intros j hj eq. pose proof (proj1 (forallb_forall _ _) z j hj) as f.
    cbv beta in f. apply same_law in eq. rewrite eq in f. cbn [negb orb] in f. now apply N.eqb_eq.
Qed.

Definition relabel (v e:list N) := forallb (fun i =>
  (has fiveIds (item v i) && rearr (map (item e) (star i)) (star (item v i))) &&
    forallb (fun j=>negb (N.eqb (item v i) (item v j)) || N.eqb i j) fiveIds) fiveIds.

Theorem relabel_law {u:N} {g:N->Code} {r:N->N} (F:Fan u g r)
    (v e:list N) (h:relabel v e=true) :
    Fan u (fun i=>g (item v i)) (fun i=>r (item e i)).
Proof.
  unfold relabel in h. intros i a.
  pose proof (proj1 (forallb_forall _ _) h i a) as z.
  cbv beta in z. repeat rewrite andb_true_iff in z. destruct z as [[k l] j]. apply has_law in k.
  destruct (F _ k) as [m [p b]]. split. exact m. split.
  - pose proof (Permutation_trans (Permutation_map r (rearr_law _ _ l)) p) as q.
    now rewrite map_map in q.
  - intros t ht eq. pose proof (proj1 (forallb_forall _ _) h t ht) as s.
    cbv beta in s. repeat rewrite andb_true_iff in s. destruct s as [[i0 _] _]. apply has_law in i0.
    pose proof (b _ i0 eq) as e0. apply N.eqb_eq in e0.
    pose proof (proj1 (forallb_forall _ _) j t ht) as f. cbv beta in f. rewrite e0 in f.
    cbn [negb orb] in f. now apply N.eqb_eq.
Qed.

Definition Scene := (N*list N)%type.
Definition deck : list Scene := [
  (0,[0;1;2;3]);
  (0,[0;1;3;2]);
  (0,[0;2;1;3]);
  (0,[0;2;3;1]);
  (0,[0;3;1;2]);
  (0,[0;3;2;1]);
  (0,[1;0;2;3]);
  (0,[1;0;3;2]);
  (0,[1;2;0;3]);
  (0,[1;2;3;0]);
  (0,[1;3;0;2]);
  (0,[1;3;2;0]);
  (0,[2;0;1;3]);
  (0,[2;0;3;1]);
  (0,[2;1;0;3]);
  (0,[2;1;3;0]);
  (0,[2;3;0;1]);
  (0,[2;3;1;0]);
  (0,[3;0;1;2]);
  (0,[3;0;2;1]);
  (0,[3;1;0;2]);
  (0,[3;1;2;0]);
  (0,[3;2;0;1]);
  (0,[3;2;1;0]);
  (1,[0;4;5;6]);
  (1,[0;4;6;5]);
  (1,[0;5;4;6]);
  (1,[0;5;6;4]);
  (1,[0;6;4;5]);
  (1,[0;6;5;4]);
  (1,[4;0;5;6]);
  (1,[4;0;6;5]);
  (1,[4;5;0;6]);
  (1,[4;5;6;0]);
  (1,[4;6;0;5]);
  (1,[4;6;5;0]);
  (1,[5;0;4;6]);
  (1,[5;0;6;4]);
  (1,[5;4;0;6]);
  (1,[5;4;6;0]);
  (1,[5;6;0;4]);
  (1,[5;6;4;0]);
  (1,[6;0;4;5]);
  (1,[6;0;5;4]);
  (1,[6;4;0;5]);
  (1,[6;4;5;0]);
  (1,[6;5;0;4]);
  (1,[6;5;4;0]);
  (2,[1;4;7;8]);
  (2,[1;4;8;7]);
  (2,[1;7;4;8]);
  (2,[1;7;8;4]);
  (2,[1;8;4;7]);
  (2,[1;8;7;4]);
  (2,[4;1;7;8]);
  (2,[4;1;8;7]);
  (2,[4;7;1;8]);
  (2,[4;7;8;1]);
  (2,[4;8;1;7]);
  (2,[4;8;7;1]);
  (2,[7;1;4;8]);
  (2,[7;1;8;4]);
  (2,[7;4;1;8]);
  (2,[7;4;8;1]);
  (2,[7;8;1;4]);
  (2,[7;8;4;1]);
  (2,[8;1;4;7]);
  (2,[8;1;7;4]);
  (2,[8;4;1;7]);
  (2,[8;4;7;1]);
  (2,[8;7;1;4]);
  (2,[8;7;4;1]);
  (3,[2;5;7;9]);
  (3,[2;5;9;7]);
  (3,[2;7;5;9]);
  (3,[2;7;9;5]);
  (3,[2;9;5;7]);
  (3,[2;9;7;5]);
  (3,[5;2;7;9]);
  (3,[5;2;9;7]);
  (3,[5;7;2;9]);
  (3,[5;7;9;2]);
  (3,[5;9;2;7]);
  (3,[5;9;7;2]);
  (3,[7;2;5;9]);
  (3,[7;2;9;5]);
  (3,[7;5;2;9]);
  (3,[7;5;9;2]);
  (3,[7;9;2;5]);
  (3,[7;9;5;2]);
  (3,[9;2;5;7]);
  (3,[9;2;7;5]);
  (3,[9;5;2;7]);
  (3,[9;5;7;2]);
  (3,[9;7;2;5]);
  (3,[9;7;5;2]);
  (4,[3;6;8;9]);
  (4,[3;6;9;8]);
  (4,[3;8;6;9]);
  (4,[3;8;9;6]);
  (4,[3;9;6;8]);
  (4,[3;9;8;6]);
  (4,[6;3;8;9]);
  (4,[6;3;9;8]);
  (4,[6;8;3;9]);
  (4,[6;8;9;3]);
  (4,[6;9;3;8]);
  (4,[6;9;8;3]);
  (4,[8;3;6;9]);
  (4,[8;3;9;6]);
  (4,[8;6;3;9]);
  (4,[8;6;9;3]);
  (4,[8;9;3;6]);
  (4,[8;9;6;3]);
  (4,[9;3;6;8]);
  (4,[9;3;8;6]);
  (4,[9;6;3;8]);
  (4,[9;6;8;3]);
  (4,[9;8;3;6]);
  (4,[9;8;6;3])].
Definition world (i:N) := nth (N.to_nat i) deck (5,[]).
Definition head (i:N) := fst (world i).
Definition see (i j:N) := item (snd (world i)) j.
Definition legal (i:N) := has fiveIds (head i) && rearr (snd (world i)) (star (head i)).
Local Transparent star fiveIds.
Theorem deck_law : forallb (fun n=>legal (N.of_nat n)) (seq 0 120)=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque world star head fiveIds.
Theorem world_law (i:N) (k:i<120) :
    In (head i) fiveIds /\ Permutation (snd (world i)) (star (head i)).
Proof.
  assert (j:In (N.to_nat i) (seq 0 120)) by (apply in_seq;lia).
  pose proof (proj1 (forallb_forall _ _) deck_law _ j) as z.
  cbv beta in z. rewrite N2Nat.id in z. unfold legal in z. apply andb_true_iff in z.
  split. apply has_law. exact (proj1 z). exact (rearr_law _ _ (proj2 z)).
Qed.

Definition place (r:N->N) (w slots:list N) := map (fun j=>r (item w j)) slots.
Theorem place_law (r:N->N) (w slots:list N) (p:length w=4%nat) (s:Permutation slots four) :
    Permutation (place r w slots) (map r w).
Proof.
  pose proof (Permutation_map (fun j=>r (item w j)) s) as a.
  destruct w as [|a1 [|a2 [|a3 [|a4 [|b bs]]]]];try discriminate. exact a.
Qed.
Theorem seat_law (r:N->N) (w slots:list N) (s:Permutation slots four) (j:Seat) :
    atSeat j (place r w slots)=r (item w (atSeat j slots)).
Proof.
  pose proof (Permutation_length s) as p. unfold four in p.
  destruct slots as [|a [|b [|c [|d [|x xs]]]]];try discriminate. destruct j;reflexivity.
Qed.
