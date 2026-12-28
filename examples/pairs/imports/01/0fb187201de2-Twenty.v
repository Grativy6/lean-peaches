From Stdlib Require Import Arith List ZArith Bool PeanoNat Lia.
Require Import PolynomialRows FitWord Cells20 Witness20 Panels20 Stair20 DeepPairs.
Require VoteOverlap.
Import ListNotations.
Open Scope Z_scope.
Local Opaque P pass word.

Fixpoint all_words b : list (list bool) :=
 match b with O=>[[]] | S j=>map (cons false) (all_words j)++map (cons true) (all_words j) end.
Lemma supplies b : length (all_words b)=(2^b)%nat.
Proof. induction b;[easy|]. cbn [all_words]. rewrite length_app,!length_map,IHb. cbn;lia. Qed.
Lemma received l x : In (view l x) (all_words (length l)).
Proof.
  unfold view. induction l;[cbn;auto|].
  cbn [length all_words map]. rewrite in_app_iff.
  destruct (digit x a);[right|left];apply in_map;easy.
Qed.
Lemma compare l x y : view l x=view l y -> equal l x y.
Proof.
  unfold equal,view. induction l;intros E i I;[easy|].
  cbn in E. injection E as A B. destruct I as [<- |K];auto.
Qed.

(* Finite choice by induction on the twenty representatives. *)
Lemma select xs d N : incl xs addresses ->
  exists get:Z->Z,forall a,In a xs -> N<=get a /\ pass d (get a) /\ close 8 (get a) a.
Proof.
  induction xs as [|x xs ih];intro S.
  - exists (fun x=>x). intros a I;easy.
  - destruct (ih ltac:(intros a I;apply S;right;easy)) as [g G].
    destruct (recurring x (S _ (or_introl eq_refl)) d N) as [n H].
    exists (fun a=>if a=?x then n else g a). intros a I.
    destruct (Z.eqb_spec a x);[subst;easy|]. apply G. destruct I;congruence.
Qed.
Lemma compact : NoDup addresses /\ forall a,In a addresses -> a mod bits 8=a.
Proof.
  split.
  - unfold addresses;repeat (constructor;[cbn;intuition discriminate|]);constructor.
  - intro a. unfold addresses. cbn [In]. intro I. apply Z.mod_small. change (0<=a<256). lia.
Qed.
Theorem enough d N b : sufficient d N b -> (5<=b)%nat.
Proof.
  intros [l [L G]].
  destruct (select addresses d N ltac:(intros i I;easy)) as [f F].
  destruct compact as [D A]. set (g:=fun a=>view l (word (f a))).
  assert (U : NoDup (map g addresses)).
  { apply VoteOverlap.coded;[exact D|].
    intros a c X Y E. pose proof (F _ X) as [I [P T]]. pose proof (F _ Y) as [J [Q R]].
    pose proof (G _ _ I J P Q (compare _ _ _ E)) as K.
    pose proof (chain _ _ _ _ (turn _ _ _ T)
      (chain _ _ _ _ (reduce 8 _ _ _ (Nat.le_max_l _ _) K) R)) as V.
    apply mod_eq in V. now rewrite (A a X),(A c Y) in V. }
  assert (B : incl (map g addresses) (all_words (length l))).
  { intros y H. apply in_map_iff in H as [a [<- _]]. apply received. }
  pose proof (NoDup_incl_length U B) as H. rewrite length_map,supplies in H.
  change (20<=2^length l)%nat in H.
  destruct (le_dec 5 b);[easy|].
  pose proof (Nat.pow_le_mono_r 2 (length l) 4 ltac:(lia) ltac:(lia)) as P.
  change (2^length l<=16)%nat in P;lia.
Qed.

Definition price d := if Nat.ltb d 7 then 7%nat else if Nat.ltb d 17 then 6%nat else 5%nat.
Theorem exact_cost d N b : (6<=d)%nat ->
   (sufficient d N b <-> (price d<=b)%nat).
Proof.
  intro H. unfold price.
  destruct (Nat.ltb_spec d 7) as [L|L].
  - split;[apply low;lia|intro B;exists first;split;[exact B|apply all_seven;easy]].
  - destruct (Nat.ltb_spec d 17).
    + split;[apply intermediate;lia|intro B;exists middle;split;[exact B|apply all_six;easy]].
    + split;[apply enough|intro B;exists five;split;[exact B|apply all_five;easy]].
Qed.
