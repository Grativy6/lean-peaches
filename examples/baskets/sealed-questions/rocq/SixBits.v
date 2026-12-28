From Stdlib Require Import NArith List Bool Lia PeanoNat Sorting.Permutation.
Require Import Candidates Inspect LocalTalk SmallMessages QuestionSheets Panel FourReplies.
Import ListNotations.
Open Scope N_scope.


(* One table per pool. All six answers can be sent at once. *)
Definition first (u:N) := FourReplies.test (choices u None) [17;10;12;20;24].
Definition second (u:N) := FourReplies.test (choices u None) [5;9;10;12;24].
Definition form (u:N) : list Query :=
  if Nat.eqb (multiplicity u) 1 then [] else
  [(A,first u);(B,first u);(C,first u);(D,first u);(C,second u);(D,second u)].

Definition bit (b:bool) := if b then 1%nat else 0%nat.
Definition index (bs:list bool) : nat :=
  match bs with
  | [a;b;c;d;x;y] =>
    match (bit a+bit b+bit c+bit d)%nat with
    | 1%nat => if Bool.eqb c x && Bool.eqb d y then 1%nat else 0%nat
    | 2%nat => 2%nat
    | _ => if x && y then 3%nat else 4%nat
    end
  | _ => 0%nat
  end.
Definition decode (u:N) (bits:list bool) := nth (index bits) (choices u None) (0,0).

Local Opaque multiplicity.
Theorem length_law (u:N) : (length (form u)<=6)%nat.
Proof. unfold form. destruct (Nat.eqb (multiplicity u) 1);simpl;lia. Qed.
Theorem free_law (u:N) (h:multiplicity u=1%nat) : form u=[].
Proof. unfold form. rewrite h. reflexivity. Qed.
Local Transparent multiplicity.

Definition trial (t:Code) :=
  let rs:=rows t in
  forallb (fun a=>forallb (fun b=>forallb (fun c=>forallb (fun d=>
    if N.eqb a b || N.eqb a c || N.eqb a d || N.eqb b c || N.eqb b d || N.eqb c d
    then true else sameCode (decode (fst t) (replies (form (fst t)) [a;b;c;d])) t) rs) rs) rs) rs.
Theorem trials_law : forallb trial quartets=true.
Proof. vm_compute. reflexivity. Qed.

Local Opaque quartets choices rows decode form.
Theorem hit_law (t:Code) (i:In t quartets) (a b c d:N)
    (ia:In a (rows t)) (ib:In b (rows t)) (ic:In c (rows t)) (id:In d (rows t))
    (nd:NoDup [a;b;c;d]) :
    decode (fst t) (replies (form (fst t)) [a;b;c;d])=t.
Proof.
  pose proof (proj1 (forallb_forall _ _) trials_law _ i) as v.
  unfold trial in v. cbv zeta in v.
  pose proof (proj1 (forallb_forall _ _) v _ ia) as va.
  pose proof (proj1 (forallb_forall _ _) va _ ib) as vb.
  pose proof (proj1 (forallb_forall _ _) vb _ ic) as vc.
  pose proof (proj1 (forallb_forall _ _) vc _ id) as h. cbv beta in h.
  inversion nd as [|? ? na nd1];subst.
  inversion nd1 as [|? ? nb nd2];subst.
  inversion nd2 as [|? ? nc nd3];subst.
  simpl in na,nb,nc.
  assert (ok:(N.eqb a b || N.eqb a c || N.eqb a d || N.eqb b c || N.eqb b d || N.eqb c d)=false).
  { repeat rewrite orb_false_iff. repeat rewrite N.eqb_neq. intuition congruence. }
  rewrite ok in h. apply Panel.same_law. exact h.
Qed.
Local Transparent rows.
Theorem succeeds_law (u:N) (t:Code) (i:In t (choices u None))
    (xs:list N) (p:Permutation xs (rows t)) :
    decode u (replies (form u) xs)=t.
Proof.
  apply choices_law in i. destruct i as [k [e _]]. subst u.
  pose proof (eq_trans (Permutation_length p) (lengths_law t k)) as sz.
  assert (nd:NoDup xs).
  { apply (Permutation_NoDup (Permutation_sym p)).
    unfold rows. apply NoDup_filter. exact Layouts.distinct_law. }
  destruct xs as [|a [|b [|c [|d [|x r]]]]];try discriminate.
  apply hit_law. exact k.
  - apply (Permutation_in _ p). left. reflexivity.
  - apply (Permutation_in _ p). right. left. reflexivity.
  - apply (Permutation_in _ p). right. right. left. reflexivity.
  - apply (Permutation_in _ p). right. right. right. left. reflexivity.
  - exact nd.
Qed.
