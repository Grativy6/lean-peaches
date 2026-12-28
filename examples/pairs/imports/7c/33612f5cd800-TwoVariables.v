(* Compile an integer-valued parameter polynomial to its numerator.
   The coefficient indexed by 3 multiplies (u^3-u)/3. *)
From Stdlib Require Import ZArith List Bool Lia.
Require Import WordRows LocalSamples MoveSamples Denominators IntegerForms Canonical53
  Partners ClearFactors.
Import ListNotations.
Open Scope Z_scope.

Definition book := list pol.
Fixpoint load (s:book) (u:Z) : pol :=
  match s with
  | []=>[]
  | a::q=>add a (times u (load q u))
  end.
Definition entry s u z := val (load s u) z.
Lemma next a q u z : entry (a::q) u z=val a z+u*entry q u z.
Proof. unfold entry. cbn [load]. now rewrite ev_add,at_times. Qed.
Lemma empty u z : entry [] u z=0.
Proof. reflexivity. Qed.

Definition blocks (s:book) := (nth 0 s [],nth 1 s [],nth 2 s [],nth 3 s [],skipn 4 s).
Definition form (s:book) u :=
  let '(a,b,c,d,q):=blocks s in
    add (add a (times u b)) (add (times (u^2) c) (add (times (delta u) d) (times (u^4) (load q u)))).
Definition clear3 (s:book) :=
  let '(a,b,c,d,q):=blocks s in
    times 3 a ::minus (times 3 b) d::times 3 c::d::map (times 3) q.

Fixpoint sumB (p q:book) : book :=
  match p,q with
  | [],_=>q
  | _,[]=>p
  | a::s,b::t=>add a b::sumB s t
  end.

Fixpoint mulB (p q:book) : book :=
  match p with
  | []=>[]
  | a::s=>sumB (map (mulp a) q) ([]::mulB s q)
  end.

Lemma eval_scale q k u z : entry (map (times k) q) u z=k*entry q u z.
Proof.
  induction q as [|a q ih];cbn [map];[rewrite empty;ring|].
  rewrite !next,at_times,ih;ring.
Qed.
Lemma eval_clear q u z : entry (clear3 q) u z=3*val (form q u) z.
Proof.
  unfold clear3,form. destruct (blocks q) as [[[[a b] c] d] s].
  rewrite !next,ev_minus,!ev_add,!at_times,eval_scale.
  change (val (load s u) z) with (entry s u z).
  replace (3*(val a z+u*val b z+(u^2*val c z+(delta u*val d z+u^4*entry s u z)))) with
   (3*(val a z+u*val b z+u^2*val c z+u^4*entry s u z)+(3*delta u)*val d z) by ring.
  rewrite delta_eq. ring.
Qed.
Lemma eval_sum p q u z : entry (sumB p q) u z=entry p u z+entry q u z.
Proof.
  revert q. induction p as [|a p ih];intros [|b q];cbn [sumB];try (rewrite !empty;ring).
  rewrite !next,ev_add,ih;ring.
Qed.
Lemma eval_one a q u z : entry (map (mulp a) q) u z=val a z*entry q u z.
Proof.
  induction q as [|b q ih];cbn [map];[rewrite empty;ring|].
  rewrite !next,ev_mul,ih;ring.
Qed.
Lemma eval_product p q u z : entry (mulB p q) u z=entry p u z*entry q u z.
Proof.
  induction p as [|a p ih];cbn [mulB];[rewrite empty;ring|].
  rewrite eval_sum,eval_one,!next,ev_nil,ih;ring.
Qed.

Definition plain (f:pol) : book := map (fun a=>[a]) f.
Lemma eval_plain f u z : entry (plain f) u z=val f u.
Proof.
  induction f as [|a f ih];[reflexivity|].
  change (entry ([a]::plain f) u z=val (a::f) u).
  now rewrite next,ev_const,ev_cons,ih.
Qed.

Fixpoint substP (f p:pol) : pol :=
  match f with
  | []=>[1]
  | a::s=>add [a] (mulp p (substP s p))
  end.
Lemma eval_subst f p u : val (substP f p) u=val (mon f) (val p u).
Proof.
  induction f as [|a f ih];[cbn [substP];unfold mon;cbn [app];rewrite !ev_const;reflexivity|].
  cbn [substP]. change (mon (a::f)) with (a::mon f).
  now rewrite ev_add,ev_mul,ev_const,ev_cons,ih.
Qed.

Fixpoint sameB (f:pol) (s:book) (t:book) : bool :=
  match s,t with
  | [],[]=>true
  | a::q,b::p=>equal (red f a) (red f b) && sameB f q p
  | _,_=>false
  end.

Lemma certificate f s t (pos:(0<length f)%nat) (test:sameB f s t=true) u z :
    rel (val (mon f) z) (entry s u z) (entry t u z).
Proof.
  revert t test. induction s as [|a s ih];intros [|b t] h;cbn [sameB] in h;try discriminate.
  - apply identity.
  - apply Bool.andb_true_iff in h. rewrite !next. apply addition.
    + apply checked;[assumption|apply same_list;tauto].
    + apply product;[apply identity|apply ih;tauto].
Qed.
