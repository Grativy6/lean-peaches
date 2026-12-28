(* Match two full lists by asking the same polynomial at a
   sufficiently high precision. No enumeration of alternative lists. *)
From Stdlib Require Import Arith ZArith Lia List Sorting.Permutation.
Require Import PolynomialRows SplitRows MeterForm LastNode CellLaw DeepCells.
Import ListNotations.
Local Open Scope Z_scope.

Lemma apart xs i j x y (a:In i xs) (b:In j xs) (ne:i<>j)
    (u:near i x (radius i xs)) (v:near j y (radius j xs)) :
   x<>y /\ depth (x-y)=depth (i-j).
Proof.
  destruct (keep _ _ _ _ ne (reach _ _ _ b ne) u) as [nx e].
  pose proof (reach j i xs a ltac:(congruence)).
  rewrite (reverse j i) in H.
  assert (lt:(depth (j-x)<radius j xs)%nat) by (rewrite reverse,e;lia).
  destruct (keep j x y _ ltac:(congruence) lt v) as [ny eq].
  split;[congruence|]. rewrite reverse,eq,reverse,e;reflexivity.
Qed.

Lemma assign (P:Z->Z->Prop) xs (h:forall i,In i xs -> exists j,P i j) :
  exists g,forall i,In i xs -> P i (g i).
Proof.
  induction xs as [|x xs ih].
  - exists (fun _=>0);intros i m;inversion m.
  - destruct (ih (fun j m=>h j (or_intror m))) as [f rest].
    destruct (h x (or_introl eq_refl)) as [y ok].
    exists (fun i=>if i=?x then y else f i). intros j mem.
    destruct (Z.eqb_spec j x) as [-> | bad];[assumption|].
    destruct mem as [eq|m];[congruence|now apply rest].
Qed.
Lemma relabel xs ys (g:Z->Z) (X:NoDup xs) (Y:NoDup ys)
    (size:length xs=length ys)
    (into:forall i,In i xs -> In (g i) ys)
    (inj:forall i j,In i xs -> In j xs -> g i=g j -> i=j) : Permutation (map g xs) ys.
Proof.
  assert (nd:NoDup (map g xs)).
  { clear size into. induction X as [|x xs fresh nd ih];[constructor|].
    cbn;constructor.
    - intro h;apply in_map_iff in h;destruct h as [i [e m]].
      apply fresh;replace x with i;[exact m|apply inj;simpl;auto].
    - apply ih;intros;apply inj;simpl;auto. }
  assert (inc:incl (map g xs) ys).
  { intros i h;apply in_map_iff in h;destruct h as [j [<- mem]];auto. }
  pose proof (NoDup_length_incl (l':=ys) nd ltac:(rewrite length_map,size;lia) inc) as other.
  exact (NoDup_Permutation nd Y (fun i=>conj (inc i) (other i))).
Qed.

Definition same xs ys (g:Z->Z) :=
   Permutation (map g xs) ys /\
   forall i j,In i xs -> In j xs -> i<>j -> g i<>g j /\ depth (g i-g j)=depth (i-j).

Theorem match_all f xs ys (xok:good f xs) (yok:good f ys) (size:length xs=length ys)
   (pos:forall i,In i xs -> 0<=i) : exists g,same xs ys g.
Proof.
  set (D:=S (buffer xs+buffer ys)).
  assert (link:forall i,In i xs -> exists j,In j ys /\
    exists x, near i x (radius i xs) /\ near j x (radius j ys) /\ deep D (f x)).
  { intros i h. destruct (beyond _ _ i D xok h (pos i h)) as [x [_ [a b]]].
    destruct (covered _ _ _ _ yok b ltac:(unfold D;lia)) as [j [m v]].
    exists j;split;[assumption|exists x;auto]. }
  destruct (assign _ xs link) as [g slots].
  assert (sep:forall i j,In i xs -> In j xs -> i<>j -> g i<>g j /\ depth (g i-g j)=depth (i-j)).
  { intros i j a b ne.
    destruct (slots i a) as [u [x [px [qx hx]]]],(slots j b) as [v [y [py [qy hy]]]].
    destruct (apart xs _ _ x y a b ne px py) as [diff e].
    assert (drop:g i<>g j).
    { intro tie;rewrite <-tie in qy.
      pose proof (within xs i a);pose proof (within ys (g i) u);pose proof (reach _ _ _ b ne).
      assert (room:(cost (g i) ys+S (depth (x-y))<=D)%nat) by (unfold D;lia).
      pose proof (alone _ _ _ _ _ _ yok u qx qy (falls _ _ _ room hx) (falls _ _ _ room hy)) as k.
      apply (test_depth (y-x) _ ltac:(lia)) in k;rewrite reverse in k;lia. }
    split;[exact drop|]. rewrite <-e;exact (eq_sym (proj2 (apart _ _ _ _ _ u v drop qx qy))). }
  exists g;split;[|assumption].
  apply relabel;[exact (proj1 xok)|exact (proj1 yok)|exact size| |].
  - intros i h;exact (proj1 (slots i h)).
  - intros i j a b tie;destruct (Z.eq_dec i j);[assumption|exfalso].
    exact (proj1 (sep i j a b n) tie).
Qed.

Lemma same_node xs ys g (sameList:same xs ys g) i (h:In i xs) :
   cost i xs=cost (g i) ys /\ radius i xs=radius (g i) ys.
Proof.
  destruct sameList as [p compare].
  rewrite <-(perm_cost _ _ _ p),<-(perm_rad _ _ _ p).
  assert (aux:forall zs,incl zs xs ->
      cost i zs=cost (g i) (map g zs) /\ radius i zs=radius (g i) (map g zs)).
  { induction zs as [|x zs ih];intros inc;[split;easy|].
    destruct (ih ltac:(intros j m;apply inc;now right)) as [a b].
    cbn [cost radius map];rewrite a,b. unfold extra.
    destruct (Z.eq_dec i x) as [<-|ne].
    - now rewrite !Z.eqb_refl,!self.
    - destruct (compare i x h (inc _ (or_introl eq_refl)) ne) as [other eq].
      now rewrite eq,(proj2 (Z.eqb_neq _ _) ne),(proj2 (Z.eqb_neq _ _) other). }
  apply aux,incl_refl.
Qed.

Lemma same_total xs ys g (iso:same xs ys g) (f:nat->nat->nat) :
    sumOn (fun i=>f (cost i xs) (radius i xs)) xs =
    sumOn (fun i=>f (cost i ys) (radius i ys)) ys.
Proof.
  rewrite <- (sum_perm _ _ _ (proj1 iso)). apply sum_map;intros i h.
  destruct (same_node _ _ _ iso i h) as [a b];now rewrite a,b.
Qed.
Lemma same_upper xs ys g (iso:same xs ys g) (f:nat->nat->nat) m
   (h:forall i,In i ys -> (f (cost i ys) (radius i ys)<=m)%nat) :
   forall i,In i xs -> (f (cost i xs) (radius i xs)<=m)%nat.
Proof.
  intros i mem;destruct (same_node _ _ _ iso i mem) as [a b].
  rewrite a,b;apply h. exact (Permutation_in _ (proj1 iso) (in_map g _ _ mem)).
Qed.
