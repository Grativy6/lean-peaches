From Stdlib Require Import NArith List Bool Lia PeanoNat Sorting.Permutation.
Require Import Candidates Inspect SmallMessages LocalTalk ColorCover Panel.
Import ListNotations.
Open Scope N_scope.


Definition schedule := [A;A;A;A;B].
Definition answer (ts:list Code) : Plan :=
  let first:=nth 0 ts (0,0) in let second:=nth 1 ts (0,0) in
  ask B (Layouts.subset (snd first)) (guess first) (guess second).

(* Ask A about the first four cores and append the fifth as a fallback. *)
Fixpoint poll (last:Code) (ls seen:list Code) {struct ls} : Plan :=
  match ls with
  | []=>answer (seen++[last])
  | t::ts=>ask A (Layouts.subset (snd t)) (poll last ts (seen++[t])) (poll last ts seen)
  end.
Definition calls (u:N) :=
  let t:=Panel.name u in
  if Nat.eqb (multiplicity u) 1 then guess (t 0) else
    ask A (Layouts.subset (snd (t 0))) (poll (t 4) [t 1;t 2;t 3] [t 0]) (poll (t 4) [t 1;t 2;t 3] []).

Local Opaque multiplicity name.
Theorem follows_law (u:N) : Follows schedule (calls u).
Proof.
  unfold calls. destruct (Nat.eqb (multiplicity u) 1);repeat split.
Qed.
Theorem two_law (u a b c d:N) : run [a;b;c;d] (calls u)=run [a;b;0;0] (calls u).
Proof. unfold calls. destruct (Nat.eqb (multiplicity u) 1);reflexivity. Qed.

Definition trial (t:Code) :=
  let rs:=rows t in
  forallb (fun a=>forallb (fun b=>
    if N.eqb a b then true else sameCode (run [a;b;0;0] (calls (fst t))) t) rs) rs.
Local Transparent multiplicity name.
Theorem trials_law : forallb trial quartets=true.
Proof. vm_compute. reflexivity. Qed.

Local Opaque quartets choices calls rows.
Theorem hit_law (t:Code) (i:In t quartets) (a b:N)
    (ia:In a (rows t)) (ib:In b (rows t)) (ab:a<>b) :
    run [a;b;0;0] (calls (fst t))=t.
Proof.
  pose proof (proj1 (forallb_forall _ _) trials_law t i) as v.
  unfold trial in v. cbv zeta in v.
  pose proof (proj1 (forallb_forall _ _) v a ia) as va.
  pose proof (proj1 (forallb_forall _ _) va b ib) as h.
  cbv beta in h. apply N.eqb_neq in ab. rewrite ab in h. apply Panel.same_law. exact h.
Qed.
Local Transparent rows.
Theorem succeeds_law (u:N) : LocalExact u (calls u).
Proof.
  intros t i xs p. apply choices_law in i. destruct i as [k [e _]].
  pose proof (eq_trans (Permutation_length p) (lengths_law t k)) as sz.
  assert (nd:NoDup xs).
  { apply (Permutation_NoDup (Permutation_sym p)).
    unfold rows. apply NoDup_filter. exact Layouts.distinct_law. }
  destruct xs as [|a [|b [|c [|d [|x r]]]]];try discriminate.
  inversion nd as [|? ? na nd1];subst.
  rewrite two_law. apply hit_law. exact k.
  - apply (Permutation_in _ p). left. reflexivity.
  - apply (Permutation_in _ p). right. left. reflexivity.
  - intros ->. apply na. left. reflexivity.
Qed.
Local Transparent calls.
Theorem free_law (u:N) (h:multiplicity u=1%nat) : Follows [] (calls u).
Proof. unfold calls. rewrite h. exact I. Qed.
