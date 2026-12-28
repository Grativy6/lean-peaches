(* A 2-adic monic model in ordinary integer representatives.
   Form d c retains the coefficient at degree d, even when c=0.
   The additional coefficients in Room B's grade are unnecessary here. *)
From Stdlib Require Import Arith ZArith Lia List Sorting.Permutation.
Require Import PolynomialRows SplitRows.
Import ListNotations.
Local Open Scope Z_scope.

Fixpoint form (d:nat) (c:Z) (f:Z->Z) :=
  match d with
  | O=>forall x,f x=c
  | S j=>forall t,exists g,form j c g /\ forall x,f x-f t=(x-t)*g x
  end.

Lemma of_grade d c b e f (h:grade d c b e f) : form d c f.
Proof.
  revert b e f h. induction d as [|d ih];intros b e f h;[exact h|].
  intro t. destruct (proj2 (proj2 h) t) as [g [hg eq]].
  exists g;split;[eapply ih;exact hg|exact eq].
Qed.
Lemma zero d : form d 0 (fun _=>0).
Proof.
  induction d;[easy|]. intro t;exists (fun _=>0);split;[assumption|intro;ring].
Qed.
Lemma pad_zero d a f (h:form d a f) : form (S d) 0 f.
Proof.
  revert f h;induction d as [|d ih];intros f h t.
  - exists (fun _=>0);split;[easy|intro;rewrite !h;ring].
  - destruct (h t) as [g [hg eq]];exists g;split;[now apply ih|exact eq].
Qed.

Lemma combine d a f b g u v (left:form d a f) (right:form d b g) :
    form d (u*a+v*b) (fun x=>u*f x+v*g x).
Proof.
  revert f g left right;induction d as [|d ih];intros f g left right.
  - intro x;now rewrite left,right.
  - intro t. destruct (left t) as [h [p ph]],(right t) as [j [q qj]].
    exists (fun x=>u*h x+v*j x);split;[now apply ih|].
    intro x;replace (u*f x+v*g x-(u*f t+v*g t)) with (u*(f x-f t)+v*(g x-g t)) by ring.
    rewrite ph,qj;ring.
Qed.
Lemma times d a f s (h:form d a f) : form (S d) a (fun x=>(x-s)*f x).
Proof.
  intro t;destruct d as [|d].
  - exists f;split;[exact h|intro x;rewrite !h;ring].
  - destruct (h t) as [g [q e]]. exists (fun x=>1*f x+(t-s)*g x).
    split.
    + pose proof (combine _ _ _ _ _ 1 (t-s) h (pad_zero _ _ _ q)) as v.
      now rewrite Z.mul_1_l,Z.mul_0_r,Z.add_0_r in v.
    + intro x;replace ((x-s)*f x-(t-s)*f t) with
        ((x-t)*f x+(t-s)*(f x-f t)) by ring. rewrite e;ring.
Qed.

Fixpoint product x (xs:list Z) :=
  match xs with []=>1 | i::ys=>(x-i)*product x ys end.
Lemma prod_form xs : form (length xs) 1 (fun x=>product x xs).
Proof. induction xs as [|i xs ih];[easy|exact (times _ _ _ i ih)]. Qed.
Lemma prod_zero x xs (h:In x xs) : product x xs=0.
Proof.
  induction xs as [|j ys ih];[inversion h|].
  cbn [product];destruct h as [-> | h];[ring|rewrite ih by exact h;ring].
Qed.
Lemma prod_turn x xs ys (p:Permutation xs ys) : product x xs=product x ys.
Proof. induction p;cbn [product];try rewrite IHp;try ring;congruence. Qed.
Lemma prod_exact x xs (miss:~In x xs) :
    exists u, product x xs=bits (cost x xs)*(2*u+1).
Proof.
  induction xs as [|i xs ih];[exists 0;reflexivity|].
  cbn [In] in miss;destruct (ih ltac:(tauto)) as [u h].
  destruct (extract (x-i) ltac:(lia)) as [j e].
  exists (2*j*u+j+u);cbn [product cost];rewrite concat,h;rewrite e at 1;ring.
Qed.

(* At each precision the leading coefficient is 1. The successive
   constant terms at t=0 give coherent 2-adic coefficients. *)
Fixpoint family (d:nat) (P:nat->Z->Z) :=
  match d with
  | O => forall b x,P b x=1
  | S j =>
    (forall b x,(bits b|P (S b) x-P b x)) /\
    (forall t,exists Q, family j Q /\ forall b x,P b x-P b t=(x-t)*Q b x)
  end.
Lemma constant_family d P (f:form d 1 P) : family d (fun _=>P).
Proof.
  revert P f;induction d as [|d ih];intros P f.
  - intros b x;exact (f x).
  - split;[intros;rewrite Z.sub_diag;apply Z.divide_0_r|].
    intro t;destruct (f t) as [Q [q e]];exists (fun _=>Q);split;[apply ih;exact q|intros;apply e].
Qed.
Lemma layer d P (f:family d P) b : form d 1 (P b).
Proof.
  revert P f;induction d as [|d ih];intros P f.
  - intro x;exact (f b x).
  - intro t;destruct (proj2 f t) as [Q [q e]];exists (Q b);split;[apply ih;exact q|apply e].
Qed.
