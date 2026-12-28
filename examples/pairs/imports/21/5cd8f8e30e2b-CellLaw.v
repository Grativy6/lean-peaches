(* A witness owns the residue class ending at its last shared bit.
   Every use of distance below excludes equality first. *)
From Stdlib Require Import Arith ZArith Lia List Sorting.Permutation.
Require Import PolynomialRows SplitRows MeterForm LastNode.
Import ListNotations.
Local Open Scope Z_scope.

Definition extra i j := if i =? j then O else S (depth (i-j)).
Fixpoint radius i (xs:list Z) := match xs with
 | []=>O | j::ys=>Nat.max (extra i j) (radius i ys) end.
Definition rent xs i := cost i xs.
Definition price xs i := (cost i xs + radius i xs)%nat.
Definition near i x q := deep q (x-i).
Definition funded (f:Z->Z) xs := forall i,In i xs -> deep (price xs i) (f i).
Definition good (f:Z->Z) xs := NoDup xs /\ form (length xs) 1 f /\ funded f xs.

Lemma reach i j xs (mem:In j xs) (ne:i<>j) : (depth (i-j)<radius i xs)%nat.
Proof.
  induction xs as [|k xs ih];[inversion mem|].
  cbn [radius]. destruct mem as [<- | h].
  - unfold extra;rewrite (proj2 (Z.eqb_neq _ _) ne);lia.
  - specialize (ih h);lia.
Qed.
Lemma max_rad i xs d : (radius i xs<=d)%nat <->
   forall j,In j xs -> (extra i j<=d)%nat.
Proof.
  induction xs as [|j xs ih].
  - cbn [radius];split;[intros _ k h;inversion h|lia].
  - cbn [radius]. rewrite Nat.max_lub_iff,ih. split.
    + intros [one rest] k [<- | inx];auto.
    + intro all;split;[apply all;left;reflexivity|intros;apply all;right;assumption].
Qed.
Lemma perm_rad i xs ys (p:Permutation xs ys) : radius i xs=radius i ys.
Proof. induction p;cbn [radius];lia. Qed.
Lemma same_price xs ys i (p:Permutation xs ys) : price xs i=price ys i.
Proof. unfold price;now rewrite (perm_cost xs ys i p),(perm_rad i xs ys p). Qed.
Lemma change_order xs ys f (p:Permutation xs ys) (ok:good f xs) : good f ys.
Proof.
  destruct ok as [nd [h pay]].
  split;[now apply (Permutation_NoDup p)|split].
  - now rewrite <- (Permutation_length p).
  - intros i mem;rewrite <- (same_price xs ys i p);apply pay.
    exact (Permutation_in i (Permutation_sym p) mem).
Qed.

Lemma back i x d : near i x d -> near x i d.
Proof.
  intros [q e];exists (-q);nia.
Qed.
Lemma down i x d p (h:(p<=d)%nat) : near i x d -> near i x p.
Proof. exact (falls p d (x-i) h). Qed.
Lemma transit i j x d (a:near i j d) (b:near j x d) : near i x d.
Proof.
  unfold near,deep in *;replace (x-i) with ((j-i)+(x-j)) by ring.
  now apply Z.divide_add_r.
Qed.
Lemma together i x y d (a:near i x d) (b:near i y d) : near x y d.
Proof. exact (transit x i y d (back _ _ _ a) b). Qed.
Lemma here i d : near i i d.
Proof. unfold near;rewrite Z.sub_diag;apply Z.divide_0_r. Qed.

Lemma keep i j x d (ne:i<>j) (big:(depth (i-j)<d)%nat) (on:near i x d) :
  x<>j /\ depth (x-j)=depth (i-j).
Proof.
  set (r:=depth (i-j)).
  assert (z:near j i r) by apply native.
  assert (lo:near j x r) by (eapply transit;[exact z|eapply down;[|exact on];lia]).
  assert (hi:~near j x (S r)).
  { intro e. 
    pose proof (transit j x i (S r) e (back i x _ (down i x d (S r) ltac:(lia) on))) as v.
    apply (test_depth (i-j) (S r) ltac:(lia)) in v. unfold r in v;lia. }
  destruct (far _ _ hi) as [diff th].
  apply (test_depth _ _ diff) in lo;lia.
Qed.

Lemma constant_cost xs i x d (on:near i x d)
    (h:forall j,In j xs -> i<>j /\ (depth (i-j)<d)%nat) :
    ~In x xs /\ cost x xs=cost i xs.
Proof.
  induction xs as [|j xs ih];[cbn;tauto|].
  destruct (h _ (or_introl eq_refl)) as [a b].
  destruct (keep _ _ _ _ a b on) as [ne eq].
  destruct (ih (fun z f=>h z (or_intror f))) as [off count].
  cbn [cost In];rewrite eq,count;intuition congruence.
Qed.
Lemma side i xs x (nd:NoDup (i::xs)) (on:near i x (radius i (i::xs))) :
    ~In x xs /\ cost x xs=cost i xs.
Proof.
  inversion nd as [|? ? fresh _];subst.
  apply (constant_cost xs _ _ _ on);intros j m.
  assert (ne:i<>j) by (intro;subst;contradiction).
  split;[exact ne|apply reach;[right;exact m|exact ne]].
Qed.

Lemma limbs f i xs x y (ok:good f (i::xs))
   (u:near i x (radius i (i::xs))) (v:near i y (radius i (i::xs))) :
   forall j,In j xs -> deep (S (cost j (y::x::xs))) (f j).
Proof.
  intros j h. destruct ok as [nd [_ pay]].
  inversion nd as [|? ? fresh _];subst.
  assert (m:In j (i::xs)) by (right;exact h).
  assert (ne:i<>j) by (intro;subst;contradiction).
  pose proof (reach i j _ m ne) as large.
  pose proof (reach j i (i::xs) (or_introl eq_refl) ltac:(congruence)) as fee.
  destruct (keep i j _ _ ne large u) as [_ a],(keep i j _ _ ne large v) as [_ b].
  eapply falls;[|exact (pay j m)].
  unfold price;cbn [cost].
  rewrite (reverse j y),(reverse j x),a,b. rewrite (reverse j i) in *;lia.
Qed.

Lemma charges i xs : cost i (i::xs)=cost i xs.
Proof. cbn [cost];rewrite self;reflexivity. Qed.
Lemma handle f i xs x y (ok:good f (i::xs)) (neq:x<>y)
   (u:near i x (radius i (i::xs))) (v:near i y (radius i (i::xs))) a b
   (p:a*f x=bits (cost i xs+depth (y-x))*b) :
    report (cost i xs+depth (y-x)) (a*f y) (a-b).
Proof.
  destruct (side _ _ _ (proj1 ok) u) as [nx ex], (side _ _ _ (proj1 ok) v) as [ny ey].
  assert (nd:NoDup (y::x::xs)).
  { pose proof (proj1 ok) as h;inversion h;subst.
    constructor;[cbn;intuition congruence|constructor;auto]. }
  pose proof (scale _ _ _ a (proj1 (proj2 ok))) as lead.
  rewrite Z.mul_1_r in lead.
  assert (sample:a*f x=bits (cost x (y::xs))*b).
  { cbn [cost];rewrite ex,reverse,Nat.add_comm;exact p. }
  assert (all:forall j,In j xs -> deep (S (cost j (y::x::xs))) (a*f j)).
  { intros j h;apply Z.divide_mul_r;exact (limbs _ _ _ _ _ ok u v _ h). }
  pose proof (swivel xs x y _ _ _ nd lead sample all) as e.
  cbn [cost] in e;rewrite ey,Nat.add_comm in e;exact e.
Qed.
Lemma carry f i xs x y (ok:good f (i::xs)) (neq:x<>y)
   (u:near i x (radius i (i::xs))) (v:near i y (radius i (i::xs))) b
   (p:f x=bits (cost i xs+depth (y-x))*b) :
    report (cost i xs+depth (y-x)) (f y) (1-b).
Proof.
  pose proof (handle _ _ _ _ _ ok neq u v 1 b ltac:(now rewrite Z.mul_1_l)) as a.
  now rewrite Z.mul_1_l in a.
Qed.

Lemma inside f i xs x (ok:good f (i::xs)) (on:near i x (radius i (i::xs))) :
    deep (price (i::xs) i) (f x).
Proof.
  pose proof (proj2 (proj2 ok) i (or_introl eq_refl)) as hi.
  destruct (Z.eq_dec i x) as [<-|neq];[assumption|].
  assert (le:(radius i (i::xs)<=depth (x-i))%nat) by (apply test_depth;[lia|exact on]).
  set (r:=(depth (x-i)-radius i (i::xs))%nat).
  pose proof (add_scale _ r _ hi) as high.
  assert (eq:(r+price (i::xs) i=cost i xs+depth (x-i))%nat)
    by (unfold r,price;rewrite charges;lia).
  apply (down_scale _ r). rewrite eq in *.
  destruct high as [b sample]. rewrite (Z.mul_comm b) in sample.
  exact (pay _ _ _ (handle _ _ _ _ _ ok neq (here _ _) on _ b sample)).
Qed.
Lemma split_step f i xs x y (ok:good f (i::xs)) (neq:x<>y)
   (u:near i x (radius i (i::xs))) (v:near i y (radius i (i::xs))) t
   (gap:depth (y-x)=t) (hx:deep (cost i xs+t) (f x)) :
    deep (S (cost i xs+t)) (f y) <-> ~deep (S (cost i xs+t)) (f x).
Proof.
  subst t. destruct hx as [b h]. rewrite Z.mul_comm in h.
  destruct (carry _ _ _ _ _ ok neq u v b h) as [q eq].
  set (a:=bits (cost i xs+depth (y-x))) in *.
  assert (nz:a<>0) by apply nonzero.
  unfold deep;rewrite twice. fold a.
  split.
  - intros [r z] [w v0].
    assert (p:1-b+2*q=2*r) by (apply (proj1 (Z.mul_cancel_l _ _ a nz));nia).
    assert (b=2*w) by (apply (proj1 (Z.mul_cancel_l _ _ a nz));nia).
    lia.
  - intros miss.
    pose proof (Z.mod_pos_bound b 2 ltac:(lia)).
    pose proof (Z.div_mod b 2 ltac:(lia)).
    destruct (Z.eq_dec (b mod 2) 0) as [even|odd].
    + exfalso;apply miss;exists (b/2). rewrite h;replace b with (2*(b/2)) at 1 by lia;ring.
    + exists (q-b/2). rewrite eq;replace b with (2*(b/2)+1) at 1 by lia;ring.
Qed.
