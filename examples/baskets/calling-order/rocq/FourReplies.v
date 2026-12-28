From Stdlib Require Import NArith List Bool Lia PeanoNat Sorting.Permutation.
Require Import Layouts Candidates Inspect SmallMessages LocalTalk.
Import ListNotations.
Open Scope N_scope.


(* A local row belongs to two teams in a five-way pool. Encode that pair by
   summing the flags for its two possible teams in roster order. *)
Fixpoint mask (ts:list Code) (x:N) : N :=
  match ts with
  | []=>0
  | t::rest=>(if Layouts.subset (snd t) x then 1 else 0) + 2*mask rest x
  end.

Definition test (ts:list Code) (yes:list N) (x:N) := existsb (N.eqb (mask ts x)) yes.
Definition select (ts:list Code) (i:nat) := guess (nth i ts (0,0)).
Definition tree (ts:list Code) : Plan :=
  let q:=test ts in
  let g:=select ts in
  let fork:=q [3;5;9;17;6] in
  let low:=q [3;5;6] in
  let side:=q [10;18] in
  let left:=ask A side (g 1%nat) (g 2%nat) in
  ask A fork
    (ask B fork
      (ask C (q [3;5;9;17]) (g 0%nat) (ask C side (g 1%nat) (g 2%nat)))
      (ask A (q [9;17]) (ask A (q [9]) (g 3%nat) (g 4%nat)) (ask B side (g 1%nat) (g 2%nat))))
    (ask B (q [9;10;18;12;20])
      (ask C low left (ask B (q [9;10;12]) (g 3%nat) (g 4%nat)))
      (ask B low left (ask A (q [10;12]) (g 3%nat) (g 4%nat)))).

Definition interview (u:N) : Plan :=
  let ts:=choices u None in
  if Nat.eqb (length ts) 1 then select ts 0%nat else tree ts.
Local Opaque choices.
Theorem depth_law (u:N) : (depth (interview u)<=4)%nat.
Proof. unfold interview. destruct (Nat.eqb (length (choices u None)) 1).
  - cbn [select depth]. lia.
  - reflexivity.
Qed.

Theorem fourth_law (u a b c d:N) :
  run [a;b;c;d] (interview u)=run [a;b;c;0] (interview u).
Proof. unfold interview. destruct (Nat.eqb (length (choices u None)) 1);reflexivity. Qed.

Definition trial (t:Code) :=
  let rs:=rows t in
  let p:=interview (fst t) in
  forallb (fun a=>forallb (fun b=>forallb (fun c=>
    if N.eqb a b || N.eqb a c || N.eqb b c then true else sameCode (run [a;b;c;0] p) t) rs) rs) rs.

Local Transparent choices.
Theorem trials_law : forallb trial quartets=true.
Proof. vm_compute. reflexivity. Qed.

Local Opaque quartets choices interview rows.
Theorem hit_law (t:Code) (i:In t quartets) (a b c:N)
    (ia:In a (rows t)) (ib:In b (rows t)) (ic:In c (rows t))
    (ab:a<>b) (ac:a<>c) (bc:b<>c) :
    run [a;b;c;0] (interview (fst t))=t.
Proof.
  pose proof (proj1 (forallb_forall _ _) trials_law t i) as v.
  unfold trial in v. cbv zeta in v.
  pose proof (proj1 (forallb_forall _ _) v a ia) as va.
  pose proof (proj1 (forallb_forall _ _) va b ib) as vb.
  pose proof (proj1 (forallb_forall _ _) vb c ic) as h.
  apply N.eqb_neq in ab,ac,bc. rewrite ab,ac,bc in h. cbn [orb] in h.
  unfold sameCode in h. apply andb_true_iff in h. destruct h as [l r].
  apply N.eqb_eq in l,r.
  destruct (run [a;b;c;0] (interview (fst t))) as [x y]. destruct t.
  cbn [fst snd] in l,r. congruence.
Qed.
Local Transparent rows.
Theorem succeeds_law (u:N) : LocalExact u (interview u).
Proof.
  intros t i xs p. apply choices_law in i. destruct i as [k [e _]].
  pose proof (eq_trans (Permutation_length p) (lengths_law t k)) as sz.
  assert (nd:NoDup xs).
  { apply (Permutation_NoDup (Permutation_sym p)).
    unfold rows. apply NoDup_filter. exact Layouts.distinct_law. }
  destruct xs as [|a [|b [|c [|d [|x r]]]]];try discriminate.
  inversion nd as [|? ? na nd1];subst.
  inversion nd1 as [|? ? nb nd2];subst.
  rewrite fourth_law. apply hit_law. exact k.
  - apply (Permutation_in _ p). left. reflexivity.
  - apply (Permutation_in _ p). right. left. reflexivity.
  - apply (Permutation_in _ p). right. right. left. reflexivity.
  - intros ->. apply na. left. reflexivity.
  - intros ->. apply na. right. left. reflexivity.
  - intros ->. apply nb. left. reflexivity.
Qed.

Theorem price_law (u:N) (d:nat) (h:multiplicity u=5%nat) :
  (exists p,LocalExact u p /\ (depth p<=d)%nat) <-> (4<=d)%nat.
Proof.
  split.
  - intros [p [w k]]. exact (Nat.le_trans _ _ _ (lower_law u h p w) k).
  - intros e. exists (interview u). exact (conj (succeeds_law u) (Nat.le_trans _ _ _ (depth_law u) e)).
Qed.
Local Transparent interview.
Theorem free_law (u:N) (h:multiplicity u=1%nat) : depth (interview u)=0%nat.
Proof. unfold interview. cbv zeta. rewrite bare_law,h. reflexivity. Qed.
