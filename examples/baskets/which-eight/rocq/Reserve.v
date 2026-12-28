From Stdlib Require Import Reals ZArith Lia Lra List.
Import ListNotations.
Open Scope R_scope.
Section Space.
Variable U : Type.



Definition Linear (blend:U->U->R->U) (f:U->R) :=
  forall x y a,f (blend x y a)=f x+a*f y.
Definition Dual (tag:nat->U->R) (ids:list nat) (bank:nat->U) :=
  forall i,In i ids -> tag i (bank i)=1 /\ forall j, In j ids -> j<>i -> tag j (bank i)=0.
Definition Null (tests:list (U->R)) (z:U) := forall f,In f tests -> f z=0.

Local Lemma find_pivot (s:list nat) (p:nat->R) :
    (exists j,In j s /\ p j<>0) \/ (forall j,In j s -> p j=0).
Proof.
  induction s as [|i t ih].
  - right. intros j h. inversion h.
  - destruct (Req_dec (p i) 0) as [e|ne].
    + destruct ih as [[j [w h]]|zero].
      * left. exists j. split. right. exact w. exact h.
      * right. intros j [eq|k]. rewrite <-eq. exact e. exact (zero j k).
    + left. exists i. split. left. reflexivity. exact ne.
Qed.

Theorem reduce_law (blend:U->U->R->U) (tag:nat->U->R)
    (linear:forall j,Linear blend (tag j)) (ids:list nat) (clean:NoDup ids)
    (bank:nat->U) (basis:Dual tag ids bank) (tests:list (U->R))
    (valid:forall f,In f tests -> Linear blend f) :
    exists (kept:list nat) (items:nat->U),NoDup kept /\ incl kept ids /\
      (length ids<=length kept+length tests)%nat /\ Dual tag kept items /\
      forall i,In i kept -> Null tests (items i).
Proof.
  induction tests as [|g tail ih].
  - exists ids,bank. split. exact clean. split. apply incl_refl.
    split. cbn. lia. split. exact basis. intros i hi f hf. contradiction.
  - assert (lg:Linear blend g) by (apply valid;left;reflexivity).
    assert (rest:forall f,In f tail->Linear blend f) by (intros f h;apply valid;right;assumption).
    destruct (ih rest) as [s [w [h1 [h2 [h3 [h4 h5]]]]]].
    destruct (find_pivot s (fun i=>g (w i))) as [[j [hj nz]]|zero].
    + destruct (in_split _ _ hj) as [r [t eq]]. subst s.
      destruct (NoDup_remove _ _ _ h1) as [ok miss].
      set (adjust:=fun i=>blend (w i) (w j) (-g (w i)/g (w j))).
      assert (sub:incl (r++t) (r++j::t)).
      { intros i h. rewrite in_app_iff in h |- *. destruct h;[left|right;right];auto. }
      exists (r++t),adjust. split. exact ok. split. exact (incl_tran sub h2).
      split. rewrite length_app in h3 |- *. cbn in *. lia.
      split.
      * intros i hi. pose proof (sub i hi) as mem.
        assert (ne:i<>j) by (intros ->;contradiction). split.
        -- unfold adjust. rewrite (linear i _ _ _),(proj1 (h4 i mem)),(proj2 (h4 j hj) i mem ne). ring.
        -- intros k hk ki. pose proof (sub k hk) as km.
           assert (kj:k<>j) by (intros ->;contradiction).
           unfold adjust. rewrite (linear k _ _ _),(proj2 (h4 i mem) k km ki),(proj2 (h4 j hj) k km kj). ring.
      * intros i hi f [eq|tail0]. unfold adjust. subst f. rewrite (lg _ _ _). field. exact nz.
        unfold adjust. rewrite (rest f tail0 _ _ _),(h5 i (sub i hi) _ tail0),(h5 j hj _ tail0). ring.
    + exists s,w. split. exact h1. split. exact h2.
      split. cbn. lia. split. exact h4. intros i hi f [eq|tail0].
      * subst f. exact (zero i hi).
      * exact (h5 i hi f tail0).
Qed.

Theorem free_law (blend:U->U->R->U) (tag:nat->U->R)
    (linear:forall j,Linear blend (tag j)) (ids:list nat) (clean:NoDup ids)
    (bank:nat->U) (basis:Dual tag ids bank) (tests:list (U->R))
    (valid:forall f, In f tests -> Linear blend f) (short:(length tests<length ids)%nat) :
    exists z:U, Null tests z /\ exists i,In i ids /\ tag i z=1.
Proof.
  destruct (reduce_law blend tag linear ids clean bank basis tests valid) as [kept [items [_ [sub [qty [b n]]]]]].
  destruct kept as [|i tl]. cbn in qty. lia.
  assert (hi:In i (i::tl)) by (left;reflexivity).
  exists (items i). split. exact (n i hi).
  exists i. split. exact (sub i hi). exact (proj1 (b _ hi)).
Qed.
End Space.
