(* Small witnesses to the lower bounds. Each pair agrees off the given list. *)
From Stdlib Require Import List Arith Lia.
Require Import CutMenus Covers16.

Ltac bound_by i b j c f :=
  let ok := fresh "ok" in let h := fresh "h" in
  intro ok;
  match type of ok with wins ?xs =>
    pose proof (pay xs i b j c f ok ltac:(discriminate) ltac:(lia)
        ltac:(lia) ltac:(vm_compute;reflexivity)) as h;
    refine (Nat.le_trans _ _ _ h _); clear ok h;
    unfold qty; induction xs; cbn [bill]; lia
  end.

Lemma leftEnd xs : wins xs -> 4<=qty 1 xs+qty 32 xs+bill H xs.
Proof. bound_by A 32 C 46 (fun x=>on 1 x+on 32 x+H x). Qed.
Lemma rightEnd xs : wins xs -> 4<=qty 64 xs+qty 33 xs+bill L xs.
Proof. bound_by A 15 C 1 (fun x=>on 64 x+on 33 x+L x). Qed.
Lemma middleA xs : wins xs -> 4<=qty 16 xs+qty 48 xs.
Proof. bound_by B 30 C 31 (fun x=>on 16 x+on 48 x). Qed.
Lemma middleB xs : wins xs -> 4<=qty 49 xs+qty 17 xs.
Proof. bound_by B 17 C 16 (fun x=>on 49 x+on 17 x). Qed.
Lemma earlier xs : wins xs -> 4<=qty 1 xs+qty 32 xs+qty 33 xs+qty 65 xs.
Proof. bound_by A 47 C 46 (fun x=>on 1 x+on 32 x+on 33 x+on 65 x). Qed.
Lemma later xs : wins xs -> 4<=qty 64 xs+qty 32 xs+qty 33 xs+qty 0 xs.
Proof. bound_by A 0 C 1 (fun x=>on 64 x+on 32 x+on 33 x+on 0 x). Qed.
Lemma edgeA xs : wins xs -> 4<=qty 16 xs+qty 31 xs.
Proof. bound_by B 31 C 31 (fun x=>on 16 x+on 31 x). Qed.
Lemma spareA xs : wins xs -> 4<=qty 16 xs+qty 50 xs.
Proof. bound_by B 31 C 32 (fun x=>on 16 x+on 50 x). Qed.
Lemma edgeB xs : wins xs -> 4<=qty 49 xs+qty 15 xs.
Proof. bound_by B 16 C 15 (fun x=>on 49 x+on 15 x). Qed.
Lemma spareB xs : wins xs -> 4<=qty 49 xs+qty 34 xs.
Proof. bound_by B 16 C 16 (fun x=>on 49 x+on 34 x). Qed.
Lemma ends18 xs : wins xs -> 4<=qty 1 xs+qty 64 xs+qty 18 xs+qty 19 xs.
Proof. bound_by A 19 C 18 (fun x=>on 1 x+on 64 x+on 18 x+on 19 x). Qed.
Lemma ends20 xs : wins xs -> 4<=qty 1 xs+qty 64 xs+qty 20 xs+qty 21 xs.
Proof. bound_by A 21 C 20 (fun x=>on 1 x+on 64 x+on 20 x+on 21 x). Qed.
Lemma ends22 xs : wins xs -> 4<=qty 1 xs+qty 64 xs+qty 22 xs+qty 23 xs.
Proof. bound_by A 23 C 22 (fun x=>on 1 x+on 64 x+on 22 x+on 23 x). Qed.
Lemma ends24 xs : wins xs -> 4<=qty 1 xs+qty 64 xs+qty 24 xs+qty 25 xs.
Proof. bound_by A 25 C 24 (fun x=>on 1 x+on 64 x+on 24 x+on 25 x). Qed.
Lemma ends26 xs : wins xs -> 4<=qty 1 xs+qty 64 xs+qty 26 xs+qty 27 xs.
Proof. bound_by A 27 C 26 (fun x=>on 1 x+on 64 x+on 26 x+on 27 x). Qed.

Definition headCounts xs :=
   qty 1 xs+qty 16 xs+qty 49 xs+qty 64 xs+qty 32 xs+qty 33 xs+
   qty 48 xs+qty 17 xs+bill L xs+bill H xs.
Lemma accounts xs : bill used xs=headCounts xs.
Proof. unfold headCounts,qty. induction xs;cbn [bill];[reflexivity|]. unfold used in *. lia. Qed.

Theorem floor xs : wins xs -> 16<=length xs.
Proof.
  intro h. pose proof (budget xs) as p. rewrite accounts in p. unfold headCounts in p.
  pose proof (leftEnd xs h). pose proof (rightEnd xs h).
  pose proof (middleA xs h). pose proof (middleB xs h). lia.
Qed.

Lemma exhaust xs : wins xs -> length xs=16 -> forall x,In x xs -> used x=1.
Proof.
  intros h len. pose proof (budget xs) as p.
  assert (E:bill used xs=length xs).
  { rewrite accounts in p |- *. unfold headCounts in p |- *. pose proof (leftEnd xs h). pose proof (rightEnd xs h).
    pose proof (middleA xs h). pose proof (middleB xs h). lia. }
  clear h len p. induction xs as [|a s I];intros x M;[contradiction|].
  pose proof (budget s). pose proof (bounded a). cbn [bill length] in E.
  destruct M as [<-|M];[lia|now apply I;try lia].
Qed.

Lemma none_at xs : wins xs -> length xs=16 -> qty 0 xs=0 /\ qty 65 xs=0.
Proof.
  intros h n. pose proof (exhaust _ h n) as a. clear n h.
  unfold qty. induction xs as [|x s I];[now split|].
  destruct (I (fun i r=>a i (or_intror r))) as [u v].
  cbn [bill]. rewrite u,v. specialize (a x (or_introl eq_refl)).
  assert (x<>0) by (intro E;subst;discriminate).
  assert (x<>65) by (intro E;subst;discriminate).
  unfold on. destruct (Nat.eqb_spec 0 x),(Nat.eqb_spec 65 x);lia.
Qed.

(* Five disjoint middle pairs make at least four endpoint questions necessary. *)

Lemma rails_bound xs : wins xs -> 16>=length xs -> 4<=qty 1 xs+qty 64 xs.
Proof.
  intros h l.
  pose proof (ends18 xs h). pose proof (ends20 xs h). pose proof (ends22 xs h).
  pose proof (ends24 xs h). pose proof (ends26 xs h).
  assert (s:qty 18 xs+qty 19 xs+qty 20 xs+qty 21 xs+qty 22 xs+qty 23 xs+
       qty 24 xs+qty 25 xs+qty 26 xs+qty 27 xs<=bill L xs).
  { clear -xs. unfold qty. induction xs as [|x s I];cbn [bill];[lia|].
    assert (a:on 18 x+on 19 x+on 20 x+on 21 x+on 22 x+on 23 x+on 24 x+
         on 25 x+on 26 x+on 27 x<=L x).
    { destruct (lt_dec x 28).
      - assert (b:forallb (fun x=>on 18 x+on 19 x+on 20 x+on 21 x+on 22 x+on 23 x+on 24 x+
           on 25 x+on 26 x+on 27 x<=?L x) (seq 0 28)=true) by (vm_compute;reflexivity).
        apply Nat.leb_le,(proj1 (forallb_forall _ _) b). apply in_seq;lia.
      - unfold on. repeat match goal with |-context[?v=?x] =>
          rewrite (proj2 (Nat.eqb_neq v x) ltac:(lia)) end. lia. }
    lia. }
  pose proof (budget xs) as p. rewrite accounts in p. unfold headCounts in p.
  pose proof (leftEnd xs h). pose proof (middleA xs h). pose proof (middleB xs h). lia.
Qed.
