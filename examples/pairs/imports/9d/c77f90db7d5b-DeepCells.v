From Stdlib Require Import Arith ZArith Lia List Sorting.Permutation.
Require Import PolynomialRows SplitRows LastNode CellLaw.
Import ListNotations.
Local Open Scope Z_scope.

Lemma pull (xs:list Z) i (mem:In i xs) : exists ys,Permutation xs (i::ys).
Proof.
  apply in_split in mem as [a [b ->]]. exists (a++b);apply Permutation_sym,Permutation_middle.
Qed.
Lemma plus x n : depth (x+bits n-x)=n.
Proof. exact (exact_depth (x+bits n-x) n 0 ltac:(ring)). Qed.
Lemma plus_in x n : near x (x+bits n) n.
Proof. exists 1;ring. Qed.
Lemma plus_ne x n : x<>x+bits n.
Proof. pose proof (positive n);lia. Qed.

Lemma full_class f xs i x (ok:good f xs) (mem:In i xs) (on:near i x (radius i xs)) :
    deep (price xs i) (f x).
Proof.
  destruct (pull _ _ mem) as [ys p]. rewrite (same_price _ _ i p).
  rewrite (perm_rad _ _ _ p) in on. exact (inside _ _ _ _ (change_order _ _ _ p ok) on).
Qed.

Lemma alone f xs i x y d (ok:good f xs) (mem:In i xs)
    (u:near i x (radius i xs)) (v:near i y (radius i xs))
    (hx:deep (cost i xs+d) (f x)) (hy:deep (cost i xs+d) (f y)) : near x y d.
Proof.
  destruct (Z.eq_dec x y) as [->|ne];[apply here|].
  destruct (le_lt_dec d (depth (y-x))) as [l|l].
  - exact (falls _ _ _ l (native _)).
  -
  destruct (pull _ _ mem) as [ys p].
  rewrite (perm_rad _ _ _ p) in u,v.
  rewrite (perm_cost _ _ _ p),charges in hx,hy.
  assert (lt:(S (cost i ys+depth (y-x))<=cost i ys+d)%nat) by lia.
  pose proof (split_step _ _ _ _ _ (change_order _ _ _ p ok) ne u v _ eq_refl
    (falls (cost i ys+depth (y-x)) (cost i ys+d) (f x) ltac:(lia) hx)) as e.
  exfalso;exact ((proj1 e (falls _ _ _ lt hy)) (falls _ _ _ lt hx)).
Qed.

Lemma footing f xs i w (ok:good f xs) (mem:In i xs)
   (pos:0<=i) (base:forall x,0<=x -> deep w (f x)) : (w<=price xs i)%nat.
Proof.
  destruct (le_lt_dec w (price xs i));[assumption|].
  pose proof (positive (radius i xs)).
  assert (fund:(cost i xs+S (radius i xs)<=w)%nat) by (unfold price in *;lia).
  pose proof (alone f xs i i (i+bits (radius i xs)) (S (radius i xs)) ok mem
    (here _ _) (plus_in _ _) (falls _ _ _ fund (base i pos))
    (falls _ _ _ fund (base (i+bits (radius i xs)) ltac:(lia)))) as h.
  apply (test_depth (i+bits (radius i xs)-i) _ ltac:(pose proof (positive (radius i xs));lia)) in h.
  rewrite plus in h;lia.
Qed.

Lemma beyond f xs i n (ok:good f xs) (mem:In i xs) (pos:0<=i) :
  exists x, i<=x /\ near i x (radius i xs) /\ deep n (f x).
Proof.
  destruct (pull _ _ mem) as [ys p].
  pose proof (change_order _ _ _ p ok) as plan.
  rewrite (perm_rad _ _ _ p). set (d:=radius i (i::ys)).
  assert (lift:forall k,exists x,i<=x /\ near i x d /\ deep (cost i ys+(d+k)) (f x)).
  { induction k as [|k [x [ge [hit h]]]].
    - exists i;split;[lia|split;[apply here|]].
      pose proof (proj2 (proj2 plan) i (or_introl eq_refl)) as start.
      unfold price in start;rewrite charges in start;now rewrite Nat.add_0_r.
    - rewrite !Nat.add_succ_r.
      destruct (Z.eq_dec (f x mod bits (S (cost i ys+(d+k)))) 0) as [zero|bad].
      + exists x;split;[exact ge|split;[exact hit|]].
        apply Z.mod_divide;[apply nonzero|exact zero].
      + set (a:=(d+k)%nat). pose proof (positive a).
        assert (next:near i (x+bits a) d) by
          (apply (transit _ x);[exact hit|apply (down _ _ a);[unfold a;lia|apply plus_in]]).
        exists (x+bits a);split;[lia|split;[exact next|]].
        apply (proj2 (split_step _ _ _ _ _ plan (plus_ne x a) hit next a (plus x a) h)).
        intro div;apply bad,Z.mod_divide;[apply nonzero|exact div]. }
  destruct (lift n) as [x [p1 [p2 p3]]]. exists x;split;[exact p1|split;[exact p2|]].
  exact (falls n (cost i ys+(d+n)) _ ltac:(lia) p3).
Qed.

Lemma outside f xs y (ok:good f xs) (off:forall i,In i xs -> ~near i y (radius i xs)) :
   report (cost y xs) (f y) 1.
Proof.
  destruct ok as [nd [shape funds]]. apply forced;[constructor;[intro e;exact (off _ e (here _ _))|exact nd]|
    exact shape|].
  intros i mem. destruct (far _ _ (off i mem)) as [_ lt].
  eapply falls;[|exact (funds _ mem)]. unfold price. cbn [cost];rewrite reverse;lia.
Qed.

Local Open Scope nat_scope.

Fixpoint sumOn (f:Z->nat) xs :=
  match xs with []=>O | x::ys=>f x+sumOn f ys end.
Lemma monotone_sum f g xs (h:forall x,In x xs -> f x<=g x) :
  sumOn f xs<=sumOn g xs.
Proof.
  induction xs as [|x xs ih];[easy|].
  cbn [sumOn];apply Nat.add_le_mono;[apply h;left;reflexivity|apply ih;intros;apply h;right;assumption].
Qed.
Lemma below_sum f xs i (h:In i xs) : f i<=sumOn f xs.
Proof. induction xs as [|x xs ih];[inversion h|]. cbn [sumOn];destruct h as [<-|h];[lia|specialize (ih h);lia]. Qed.
Lemma sum_perm f xs ys (p:Permutation xs ys) : sumOn f xs=sumOn f ys.
Proof. induction p;cbn [sumOn];lia. Qed.
Lemma sum_map xs f g h (eq:forall i,In i xs -> f i=g (h i)) :
    sumOn f xs=sumOn g (map h xs).
Proof.
  induction xs as [|x xs ih];[reflexivity|].
  cbn [sumOn map]. rewrite (eq x (or_introl eq_refl)),ih;[reflexivity|intros;apply eq;right;assumption].
Qed.

Definition buffer xs := sumOn (price xs) xs.
Lemma within xs i (mem:In i xs) : cost i xs+radius i xs<=buffer xs.
Proof. exact (below_sum (price xs) xs i mem). Qed.
Lemma low_digits y xs (off:forall i, In i xs -> ~near i y (radius i xs)) :
    cost y xs<=buffer xs.
Proof.
  assert (q:forall ys, incl ys xs -> cost y ys<=sumOn (price xs) ys).
  { induction ys as [|j ys ih];[easy|];intro inc;cbn [cost sumOn].
    apply Nat.add_le_mono.
    - destruct (far _ _ (off _ (inc _ (or_introl eq_refl)))) as [_ h];unfold price;lia.
    - apply ih;intros i hi;apply inc;right;exact hi. }
  exact (q xs (incl_refl _)).
Qed.
Lemma find_cell xs y :
  (exists i,In i xs /\ near i y (radius i xs)) \/
  (forall i,In i xs -> ~near i y (radius i xs)).
Proof.
  assert (q:forall ys,(exists i,In i ys /\ near i y (radius i xs)) \/
      (forall i,In i ys -> ~near i y (radius i xs))).
  { induction ys as [|j ys ih].
    - right;intros i h;inversion h.
    - destruct (Z.eq_dec ((y-j) mod bits (radius j xs))%Z 0%Z) as [yes|no].
      + left;exists j;split;[now left|apply Z.mod_divide;[apply nonzero|assumption]].
      + destruct ih as [[i [h near0]]|all].
        * left;exists i;cbn;tauto.
        * right;intros i [<-|mem] h;[apply no,Z.mod_divide;[apply nonzero|exact h]|exact (all i mem h)]. }
  apply q.
Qed.
Lemma covered f xs y k (ok:good f xs) (hit:deep k (f y)) (b:buffer xs<k) :
    exists i,In i xs /\ near i y (radius i xs).
Proof.
  destruct (find_cell xs y) as [yes|off];[exact yes|exfalso].
  apply (odd _ _ (outside _ _ _ ok off)).
  eapply falls;[|exact hit]. pose proof (low_digits y xs off);lia.
Qed.
