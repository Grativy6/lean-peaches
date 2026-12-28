From Stdlib Require Import Arith Lia Bool List Sorting.Permutation.
Import ListNotations.
Require Import RunNames LineItems BlindTables SecondPeak Overlap Ends.

Definition Keep : bool -> Row -> nat :=
fun q r => choose q (minus (total r) (times two (ratio (total r) two))) (timesAll r)
.

Definition Contest : bool -> nat -> Row -> Row -> Prop :=
fun q m r t => both (RangeOK q m r) (both (RangeOK q m t)
  (both (eqN (Keep q r) (Keep q t)) (Near two (Sheet q m r) (Sheet q m t))))
.

Definition Ahead : bool -> nat -> Prop :=
fun q m => allRows (fun r => allRows (fun t =>
  implies (Contest q m r t) (deny (ltN (high t) (high r)))))
.

Definition ExchangeLaw : Prop :=
allB (fun q => allN (fun m => allRows (fun r => allRows (fun t => implies (Contest q m r t) (Contest q m t r)))))
.

Definition SmallerLaw : Prop :=
allB (fun q => allN (fun m => allRows (fun r => allRows (fun t => allRows (fun s => allRows (fun w => allN (fun a => implies (Contest q m r t)
  (implies (sameBag r (push a s)) (implies (sameBag t (push a w))
    (Contest q m s w))))))))))
.

Definition TieLaw : Prop :=
allB (fun q => allN (fun m => allRows (fun r => allRows (fun t => implies (Ahead q m)
  (implies (Contest q m r t) (sameBag r t))))))
.

Definition LeftLaw : Prop :=
allN (fun m => Ahead off m)
.

Definition FirstLaw : Prop :=
allN (fun m => allRows (fun r => allRows (fun t => implies (RangeOK off m r) (implies (RangeOK off m t)
  (implies (eqN (timesAll r) (timesAll t))
    (implies (Near two (Sheet off m r) (Sheet off m t)) (sameBag r t)))))))
.

Theorem exchange_law : ExchangeLaw.
Proof.
  intros q m r t [f [g [e h]]]. split;[exact g|]. split;[exact f|].
  split;[symmetry;exact e|]. now apply reverse_law.
Qed.

Lemma mod2 (n:nat) : 2*(n/2)<=n /\ n<2*(n/2)+2.
Proof. pose proof (Nat.div_mod n 2 ltac:(lia)).
 pose proof (Nat.mod_upper_bound n 2 ltac:(lia)). lia. Qed.

Theorem smaller_law : SmallerLaw.
Proof.
  intros q m r t s w a [hr [ht [e h]]] f g.
  pose proof (Permutation_in a (Permutation_sym f) (in_eq _ _)) as ain.
  assert (lo:2<=a) by exact (proj1 (proj2 hr a ain)).
  split;[exact (stable _ _ _ _ _ hr f)|]. split;[exact (stable _ _ _ _ _ ht g)|].
  split.
  - destruct q.
    + change (length r-2*(length r/2)=length t-2*(length t/2)) in e.
      rewrite (Permutation_length f),(Permutation_length g) in e. cbn [push length] in e.
      change (length s-2*(length s/2)=length w-2*(length w/2)).
      pose proof (mod2 (length s)). pose proof (mod2 (S (length s))).
      pose proof (mod2 (length w)). pose proof (mod2 (S (length w))). lia.
    + change (timesAll r=timesAll t) in e. rewrite (same_product _ _ f),(same_product _ _ g) in e.
      cbn [push timesAll] in e. change (timesAll s=timesAll w). nia.
  - exact (drop_law _ _ _ (Strip q m a) _ _ (sheet_perm q m _ _ f) (sheet_perm q m _ _ g) h).
Qed.

Lemma tied q m (h:Ahead q m) n : forall r t, length r<=n -> Contest q m r t -> sameBag r t.
Proof.
  induction n as [|n ih];intros r t bound ok;
    pose proof (exchange_law _ _ _ _ ok) as rev;
    assert (ht:high r=high t) by (specialize (h r t ok) as l;specialize (h t r rev) as g;
      unfold deny,ltN in *;lia).
  - destruct r;cbn in bound;[|lia]. destruct t as [|x xs];[reflexivity|].
    assert (p:2<=x) by exact (proj1 (proj2 (proj1 rev) x (in_eq _ _))).
    pose proof (upper (x::xs) x (in_eq _ _)). change (0=high (x::xs)) in ht. lia.
  - destruct (Nat.eq_dec (length r) 0) as [r0|r0];[apply ih;[lia|assumption]|].
    pose proof (high_in r ltac:(lia)) as ar.
    assert (p:2<=high r) by exact (proj1 (proj2 (proj1 ok) _ ar)).
    assert (at':In (high r) t).
    { rewrite ht. apply high_in. destruct t;[change (high r=0) in ht|cbn];lia. }
    pose proof (cut_step _ _ ar) as f. pose proof (cut_step _ _ at') as g.
    pose proof (Permutation_length f) as e. cbn [length] in e.
    eapply Permutation_trans;[exact f|]. eapply Permutation_trans;[|exact (Permutation_sym g)].
    apply perm_skip. apply ih;[lia|]. exact (smaller_law _ _ _ _ _ _ _ ok f g).
Qed.

Theorem tie_law : TieLaw.
Proof. intros q m r t h. exact (tied q m h (length r) r t (Nat.le_refl _)). Qed.

Lemma inside m a t (ok:RangeOK false m t) (p:SoundPart false m a)
  (gt:high t<a) x (mem:In x (Sheet false m t)) : m/a<x /\ x<m-m/a.
Proof.
  unfold Sheet,useAll in mem. apply in_flat_map in mem. destruct mem as [b [g v]].
  pose proof (proj2 ok b g) as u. pose proof (upper t b g).
  assert (ma:a*(m/a)=m) by exact (proj2 p eq_refl).
  assert (mb:b*(m/b)=m) by exact (proj2 u eq_refl).
  assert (hm:0<m) by exact (proj1 ok).
  assert (z:m/b<=x) by exact (least_law _ _ _ _ u v).
  assert (opp:m/b<=m-x) by exact (least_law _ _ _ _ u (proj2 (pair_law _ _ _ u v))).
  assert (bp:2<=b) by exact (proj1 u).
  assert (pos:0<m/a) by nia.
  assert (sm:m/a<m/b).
  { apply Nat.mul_lt_mono_pos_l with b;[lia|].
    assert (bg:b*(m/a)<a*(m/a)) by (apply Nat.mul_lt_mono_pos_r;lia). lia. }
  lia.
Qed.

Theorem left_law : LeftLaw.
Proof.
  intros m r t ok gt. change (high t<high r) in gt.
  assert (hr:0<length r) by (destruct r;[change (high t<0) in gt|cbn];lia).
  pose proof (high_in r hr) as h.
  destruct ok as [f [g [pay b]]].
  pose proof (proj2 f _ h) as p. assert (lo:2<=high r) by exact (proj1 p).
  destruct (Nat.eq_dec (high r) 2) as [e|e].
  - assert (shape:t=[]).
    { destruct t as [|a t];[reflexivity|].
      assert (l:2<=a) by exact (proj1 (proj2 g _ (in_eq _ _))).
      pose proof (upper (a::t) a (in_eq _ _)). lia. }
    change (timesAll r=timesAll t) in pay.
    rewrite shape,(same_product _ _ (cut_step _ _ h)) in pay. cbn [timesAll] in pay. nia.
  - assert (hm:0<m) by exact (proj1 f).
    assert (sc:high r*(m/high r)=m) by exact (proj2 p eq_refl).
    assert (ne:m/high r<>m-m/high r) by nia.
    assert (low:hits (Sheet false m t) (m/high r)=0).
    { apply hit_none. intro k. pose proof (inside _ _ _ g p gt _ k). lia. }
    assert (hi:hits (Sheet false m t) (m-m/high r)=0).
    { apply hit_none. intro k. pose proof (inside _ _ _ g p gt _ k). lia. }
    pose proof (Overlap.double_law _ _ _ _ _ ne b) as d.
    destruct (ends_law _ _ f h) as [x [y _]].
    unfold off,leN,addN,ratio,two,minus in *. lia.
Qed.

Theorem first_law : FirstLaw.
Proof.
  intros m r t l g e h. apply (tie_law false m r t (left_law _)).
  split;[exact l|]. split;[exact g|]. now split.
Qed.
