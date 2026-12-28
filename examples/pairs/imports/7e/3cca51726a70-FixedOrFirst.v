(* Fixed probes. At most one empty word and at most one singleton per
   position can be used. There are at most two positive answers per tap. *)
From Stdlib Require Import PeanoNat Arith Lia List Bool.
Require Import LiveStart BeforeAfter TwoPlans NameTheCut.
Import ListNotations.
Open Scope nat_scope.
Local Opaque warning.

Definition word (ps:list nat) i := map (pulse i) ps.
Definition fixed d := exists ps,length ps=d /\ last (word ps).
Definition consecutive d := last (word (seq 0 d)).
Lemma regular ps i j (a:phase i=phase j) : word ps i=word ps j.
Proof. apply map_ext;apply line;assumption. Qed.
Fixpoint weight (w:list bool) :=
  match w with []=>0|x::xs=>(if x then 1 else 0)+weight xs end.
Fixpoint light (d:nat) :=
  match d with
  | 0=>[[]]
  | S k=>(true::repeat false k)::map (cons false) (light k) end.
Lemma short d : length (light d)=S d.
Proof. induction d;[reflexivity|cbn [light length];now rewrite length_map,IHd]. Qed.
Lemma none w (h:weight w=0) : w=repeat false (length w).
Proof.
  induction w as [|x w ih];[reflexivity|];destruct x;cbn in *;[lia|now rewrite <- (ih h)].
Qed.
Lemma cheap w (h:weight w<2) : In w (light (length w)).
Proof.
  induction w as [|x w ih];[simpl;auto|]. destruct x;cbn [weight] in h;cbn [light length].
  - left;f_equal;symmetry;apply none;lia.
  - right;apply in_map,ih;lia.
Qed.
Fixpoint bill (ws:list (list bool)) :=
  match ws with []=>0|w::ts=>weight w + bill ts end.
Definition thin w := weight w <? 2.
(* Pay twice only for the empty word. *)
Definition empty w := weight w =? 0.
Lemma charge ws :
  2*length ws<=bill ws+length (filter thin ws)+length (filter empty ws).
Proof.
  induction ws as [|w ws ih];[simpl;lia|]. cbn [length bill filter].
  destruct (thin w) eqn:a, (empty w) eqn:b;
    cbn [length];unfold thin in a;unfold empty in b;
    try apply Nat.ltb_ge in a;try apply Nat.eqb_neq in b;lia.
Qed.
Lemma column t ps xs :
    bill (map (word (t::ps)) xs) = length (filter (bright t) xs)+bill (map (word ps) xs).
Proof.
  induction xs as [|i xs ih];[reflexivity|].
  cbn [map bill filter]. change (word (t::ps) i) with (pulse i t::word ps i).
  cbn [weight]. rewrite ih. unfold bright;destruct (pulse i t);cbn [length];lia.
Qed.
Lemma total ps : bill (map (word ps) group)<=2*length ps.
Proof.
  induction ps as [|t ps ih];[vm_compute;lia|].
  rewrite column. pose proof (low t group whole). cbn [length];lia.
Qed.
Theorem fixed_min d (ok:fixed d) : single /\ 10<=d.
Proof.
  destruct ok as [ps [<- good]].
  destruct (proj1 (test _ (regular ps)) good) as [only inj]. split;[exact only|].
  set (ws:=map (word ps) group).
  assert (nd:NoDup ws) by (apply nodup_images;[apply seq_NoDup|exact inj]).
  assert (width:forall w,In w ws -> length w=length ps).
  { intros w h;apply in_map_iff in h;destruct h as [i [<- _]];apply length_map. }
  assert (a:incl (filter thin ws) (light (length ps))).
  { intros w h;apply filter_In in h;rewrite <- (width _ (proj1 h));apply cheap,Nat.ltb_lt;
    exact (proj2 h). }
  assert (b:incl (filter empty ws) [repeat false (length ps)]).
  { intros w h;apply filter_In in h;left;rewrite <- (width _ (proj1 h));symmetry.
    apply none,Nat.eqb_eq;exact (proj2 h). }
  pose proof (NoDup_incl_length (NoDup_filter thin nd) a) as x.
  pose proof (NoDup_incl_length (NoDup_filter empty nd) b) as y.
  rewrite short in x;cbn [length] in y.
  pose proof (total ps) as bound;fold ws in bound. pose proof (charge ws).
  assert (length ws=15) by (unfold ws;rewrite length_map;reflexivity). lia.
Qed.

Definition tests ps :=
  forallb (fun i=>forallb (fun j=>implb (equal (word ps i) (word ps j))
    (i =? j)) group) group.
Lemma good ps (ok:tests ps=true) : splits (word ps) group.
Proof.
  intros i j a b e. unfold tests in ok.
  rewrite forallb_forall in ok;specialize (ok i a).
  rewrite forallb_forall in ok;specialize (ok j b).
  rewrite e,refl in ok. apply Nat.eqb_eq;exact ok.
Qed.
Definition ten := [0;1;3;4;6;7;9;10;12;13].
Theorem fixed_win (only:single) : fixed 10.
Proof.
  exists ten;split;[reflexivity|]. apply (proj2 (test _ (regular ten))).
  split;[exact only|apply good;vm_compute;reflexivity].
Qed.
Theorem prefix d : consecutive d <-> single /\ 14<=d.
Proof.
  unfold consecutive;rewrite (test _ (regular _)).
  assert (part:forall a b, a<=b -> forall i j,word (seq 0 b) i=word (seq 0 b) j ->
      word (seq 0 a) i=word (seq 0 a) j).
  { intros a b le. induction le;[auto|]. intros i j e. apply IHle.
    unfold word in *. rewrite seq_S,!map_app in e.
    apply app_inj_tail in e;tauto. }
  split.
  - intros [only sep];split;[exact only|]. destruct (Nat.lt_ge_cases d 14);[|lia].
    assert (x:2=3) by (apply sep;[apply member;unfold live;lia|apply member;unfold live;lia|
       exact (part d 13 ltac:(lia) 2 3 eq_refl)]);lia.
  - intros [only enough];split;[exact only|].
    pose proof (good (seq 0 14) ltac:(vm_compute;reflexivity)) as sep.
    intros i j x y e. exact (sep _ _ x y (part 14 d enough i j e)).
Qed.
