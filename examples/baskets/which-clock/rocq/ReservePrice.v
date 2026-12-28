From Stdlib Require Import ZArith Reals Lra Lia Classical_Prop List PeanoNat.
Require Import ClockAlgebra ClockRank Crossings ImageForm FourSigns ConicClock WallTimes TimeBoxes ClockFaces ThreeKnots FourY ThreeX Secants Parabola FewValues PickEvents BowForm Cap BandTable SwapY FourRivals TileChoice AllFour Bump FineWindows OneAway Survival FineRates NewClock FourKnots FourByThree OneFaded SpareWall.
Import ListNotations.
Open Scope R_scope.
Local Abbreviation K := R.
Local Abbreviation Q := (Quad R).
Local Abbreviation val := (ClockAlgebra.val R Rplus Rmult).

Inductive Sub {A:Type} : list A->list A->Prop :=
  | start0 : Sub [] []
  | skip0 : forall a l r, Sub l r -> Sub l (a::r)
  | keep0 : forall a l r, Sub l r -> Sub (a::l) (a::r).

Lemma unchanged {A} (s:list A) : Sub s s.
Proof. induction s;constructor;assumption. Qed.
Lemma carried {A} {l r:list A} (h:Sub l r) : incl l r.
Proof.
 induction h.
 - exact (incl_refl _).
 - intros x p. right. auto.
 - intros x [p|p];[left|right];auto.
Qed.
Lemma counts {A} {l r:list A} (h:Sub l r) : (length l<=length r)%nat.
Proof. induction h;simpl;lia. Qed.
Lemma original {A} {l r:list A} (h:Sub l r) (len:(length r<=length l)%nat) : l=r.
Proof. induction h. reflexivity. pose proof (counts h). simpl in len;lia. f_equal. apply IHh. simpl in len;lia. Qed.
Lemma joined {A} {t l r:list A} (b:Sub l r) (a:Sub t l) : Sub t r.
Proof.
  revert t a. induction b;intros t h.
  - inversion h;constructor.
  - constructor. apply IHb;assumption.
  - inversion h;subst;constructor;apply IHb;assumption.
Qed.
Lemma drop_many {A} (m:nat) (s:list A) : Sub (skipn m s) s.
Proof. revert s. induction m;intro s. exact (unchanged _). destruct s;constructor. apply IHm. Qed.
Lemma distinct {A} {l r:list A} (h:Sub l r) : NoDup r -> NoDup l.
Proof.
  induction h;intro d;try assumption;inversion d;subst.
  - auto.
  - constructor;[|auto]. intro mem. apply (carried h) in mem. tauto.
Qed.

Definition Holds (n budget:nat) (x y:list K) :=
  forall u v, Sub u x -> Sub v y ->
    (length x+length y<=length u+length v+budget)%nat -> Decides n (owns u) (owns v).
Fixpoint copies (z:K) (s:list K):nat :=
  match s with
  | [] => O
  | a::l => ((if Req_EM_T a z then 1 else 0)+copies z l)%nat
  end.
Definition remove (z:K) (s:list K) := filter (fun t=> if Req_EM_T t z then false else true) s.

Theorem cost_law (z:K) (s:list K) :
  Sub (remove z s) s /\ ~owns (remove z s) z /\ (length (remove z s)+copies z s=length s)%nat.
Proof.
 unfold remove,owns. induction s as [|a s [A [B C]]]. simpl. repeat split;auto;constructor.
 simpl. destruct (Req_EM_T a z) as [e|e].
 - split. apply skip0. exact A. split;[assumption|lia].
 - split. apply keep0. exact A. simpl. split;[tauto|lia].
Qed.
Theorem less_law (a b:K) (s:list K):
  (copies b (remove a s)<=copies b s)%nat /\ (~owns s b-> ~owns (remove a s) b).
Proof.
 split.
 - unfold remove. induction s as [|x s h];simpl. lia.
   destruct (Req_EM_T x a);simpl;lia.
 - intros k g. apply k. apply (carried (proj1 (cost_law a s))). exact g.
Qed.
Theorem bill_law (s:list K):
  (copies 9 s+copies 11 s+copies 13 s+copies 15 s<=length s)%nat.
Proof.
 induction s;simpl. lia.
 destruct (Req_EM_T a 9),(Req_EM_T a 11),(Req_EM_T a 13),(Req_EM_T a 15);try lra;lia.
Qed.

Theorem wide_law {n b:nat} {x y:list K} (h:Holds n b x y) :
  (8<=n /\ b+3<=length x)%nat.
Proof.
 assert (hh:(length x+length y<=length (skipn b x)+length y+b)%nat) by (rewrite length_skipn;lia).
 pose proof (h _ _ (drop_many b x) (unchanged _) hh) as t.
 pose proof (width_law _ (AllFour.horizontal_law _ _ _ t)) as m.
 rewrite length_skipn in m. split. exact (AllFour.places_law _ _ _ t). lia.
Qed.

Theorem omitted_law {n b:nat} {x y:list K} (h:Holds n b x y)
    (z:K) (tag:YWall z) (cheap:(copies z y<=b)%nat):
  (12<=n /\ 5 + (b-copies z y)<=length x)%nat.
Proof.
 destruct (cost_law z y) as [s [g e]].
 pose proof (h _ _ (drop_many (b-copies z y) x) s (ltac:(rewrite length_skipn;lia))) as t.
 assert (lack:~EveryY (owns (remove z y))).
 { intro w. unfold EveryY in w. apply g. destruct tag as [o|[o|[o|o]]];rewrite o in *;tauto. }
 pose proof (extend_law _ (AllFour.horizontal_law _ _ _ t) (missing_law _ _ _ t lack)) as m.
 rewrite length_skipn in m.
 destruct (le_dec n 11) as [k|k]. elim (lack (AllFour.vertical_law _ k _ _ t)). lia.
Qed.

Theorem double_law {n b:nat} {x y:list K} (h:Holds n b x y)
    (i j k l:K) (kl:k<l) (hk:HasY n k) (hl:HasY n l)
    (cover:forall z, YWall z -> z=i \/ z=j \/ z=k \/ z=l) :
    (b < copies i y + copies j y)%nat.
Proof.
 destruct (cost_law i y) as [a [m g]].
 destruct (cost_law j (remove i y)) as [d [t w]].
 pose proof (proj1 (less_law i j y)) as lower.
 destruct (lt_dec b (copies i y+copies j y));[assumption|].
 pose proof (h _ _ (unchanged _) (joined a d) (ltac:(lia))) as e.
 exfalso. refine (OneFaded.miss_law _ _ _ k l kl hk hl _ e).
 intros z ok u. destruct (cover z ok) as [o|[o|p]].
 - rewrite o in u. elim (proj2 (less_law j i (remove i y)) m u).
 - rewrite o in u. tauto.
 - exact p.
Qed.

Theorem bounds_law {n b:nat} {x y:list K} (h:Holds n b x y):
    ((n<=11 -> 5*b+7<=length x+length y) /\
    (b=0 -> 7<=length x+length y) /\ (b=1 -> 9<=length x+length y) /\
    (b=2 -> 13<=length x+length y))%nat.
Proof.
  destruct (original_law n) as [r9 [r11 [r13 r15]]].
  pose proof (bill_law y) as bill.
  pose proof (proj2 (wide_law h)) as width.
  pose proof (omitted_law h 9 (ltac:(unfold YWall;tauto))) as o9.
  pose proof (omitted_law h 11 (ltac:(unfold YWall;tauto))) as o11.
  pose proof (omitted_law h 13 (ltac:(unfold YWall;tauto))) as o13.
  pose proof (omitted_law h 15 (ltac:(unfold YWall;tauto))) as o15.
  pose proof (double_law h 9 11 13 15 (ltac:(lra)) r13 r15 (ltac:(unfold YWall;intros;tauto))) as c9_11.
  pose proof (double_law h 9 13 11 15 (ltac:(lra)) r11 r15 (ltac:(unfold YWall;intros;tauto))) as c9_13.
  pose proof (double_law h 9 15 11 13 (ltac:(lra)) r11 r13 (ltac:(unfold YWall;intros;tauto))) as c9_15.
  pose proof (double_law h 11 13 9 15 (ltac:(lra)) r9 r15 (ltac:(unfold YWall;intros;tauto))) as c11_13.
  pose proof (double_law h 11 15 9 13 (ltac:(lra)) r9 r13 (ltac:(unfold YWall;intros;tauto))) as c11_15.
  pose proof (double_law h 13 15 9 11 (ltac:(lra)) r9 r11 (ltac:(unfold YWall;intros;tauto))) as c13_15.
  repeat split;intro z;lia.
Qed.
