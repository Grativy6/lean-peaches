From Stdlib Require Import NArith List Bool Lia PeanoNat Sorting.Permutation.
Require Import Candidates Inspect LocalTalk SmallMessages PairsTable PrivateRow.
Import ListNotations.
Open Scope N_scope.


Definition Query := (Seat*(N->bool))%type.
Definition ask (xs:list N) (q:Query) := snd q (atSeat (fst q) xs).
Definition replies (qs:list Query) (xs:list N) := map (ask xs) qs.
Definition outside (w:Seat) (qs:list Query) :=
  filter (fun q=>negb (N.eqb (idOf w) (idOf (fst q)))) qs.
Definition spare (w:Seat) : Query := (match w with A=>B | _=>A end,fun _=>false).

Theorem count_law (qs:list Query) :
   (length (outside A qs)+length (outside B qs)+
    length (outside C qs)+length (outside D qs)=3*length qs)%nat.
Proof.
  induction qs as [|[j f] ts ih]. reflexivity.
  unfold outside in *. destruct j;cbn [filter fst idOf atSeat Panel.four nth N.eqb Pos.eqb negb length] in *;lia.
Qed.
Theorem short_law (qs:list Query) (n:(length qs<=5)%nat) :
    exists w,(length (outside w qs)<=3)%nat.
Proof.
  pose proof (count_law qs) as t.
  destruct (Nat.leb_spec0 (length (outside A qs)) 3). exists A. assumption.
  destruct (Nat.leb_spec0 (length (outside B qs)) 3). exists B. assumption.
  destruct (Nat.leb_spec0 (length (outside C qs)) 3). exists C. assumption.
  exists D. lia.
Qed.

Theorem drop_law (w:Seat) (qs:list Query) (xs ys:list N)
    (h:atSeat w xs=atSeat w ys)
    (e:replies (outside w qs) xs=replies (outside w qs) ys) :
    replies qs xs=replies qs ys.
Proof.
  unfold replies,outside in *. induction qs as [|[j f] ts ih]. reflexivity.
  cbn [map filter fst] in *. destruct (negb (N.eqb (idOf w) (idOf j))) eqn:k.
  - cbn [map] in e. injection e as a b. f_equal. exact a. exact (ih b).
  - assert (q:j=w) by (destruct w,j;try reflexivity;discriminate).
    subst j. cbn [ask fst snd]. rewrite h,(ih e). reflexivity.
Qed.
Definition Distinct (u:N) (qs:list Query) :=
  forall t s, In t (choices u None) -> In s (choices u None) -> forall xs ys,
    Permutation xs (rows t) -> Permutation ys (rows s) -> replies qs xs=replies qs ys -> t=s.

Local Opaque rows choices multiplicity.
Theorem lower_law (u:N) (h5:multiplicity u=5%nat) (qs:list Query)
    (exactly:Distinct u qs) : (6<=length qs)%nat.
Proof.
  destruct (Nat.leb_spec0 6 (length qs)) as [done|n]. exact done.
  destruct (short_law qs (ltac:(lia))) as [w i].
  set (extra:=repeat (spare w) (3-length (outside w qs))).
  set (rest:=(outside w qs++extra)%list).
  assert (len:length rest=3%nat) by (unfold rest,extra;rewrite length_app,repeat_length;lia).
  assert (away:forall q,In q rest -> negb (N.eqb (idOf w) (idOf (fst q)))=true).
  { intros q m. apply in_app_or in m. destruct m as [y|y].
    - apply filter_In in y. exact (proj2 y).
    - apply repeat_spec in y. subst q. destruct w;reflexivity. }
  assert (reconstruct:forall xs ys,atSeat w xs=atSeat w ys ->
      replies rest xs=replies rest ys -> replies qs xs=replies qs ys).
  { intros xs ys e a. apply (drop_law w _ _ _ e).
    assert (pad:map (ask xs) extra=map (ask ys) extra).
    { apply map_ext_in. intros t m. apply repeat_spec in m. subst t. reflexivity. }
    unfold rest,replies in a. rewrite !map_app in a.
    exact (app_inv_tail _ _ _ (eq_trans a (f_equal (fun l=>replies (outside w qs) ys ++ l)%list (eq_sym pad)))). }
  clearbody rest.
  destruct rest as [|a [|b [|c [|x others]]]];try discriminate.
  assert (active3:active w (fst a) (fst b) (fst c)=true).
  { unfold active. rewrite (away a (ltac:(now left))), (away b (ltac:(right;now left))),
       (away c (ltac:(right;right;now left))). reflexivity. }
  exfalso. apply (PrivateRow.obstruction_law u h5 _ _ _ _ active3 (snd a) (snd b) (snd c)).
  intros t s m j xs ys p r eq fa gb hc.
  apply (exactly _ _ m j xs ys p r). apply reconstruct. exact eq.
  exact (f_equal2 (@cons bool) fa
    (f_equal2 (@cons bool) gb (f_equal2 (@cons bool) hc (eq_refl (@nil bool))))).
Qed.
