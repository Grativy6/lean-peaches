From Stdlib Require Import NArith List Bool Lia PeanoNat Sorting.Permutation.
Require Import Candidates Inspect SmallMessages LocalTalk ColorCover Panel Barriers Atlas.
Import ListNotations.
Open Scope N_scope.


Local Opaque routes choices rows quartets seatings ten four shapes name edge star Panel.head world.
Theorem seats_law (a b c d:Seat) :
   exists slots r,Permutation slots four /\ In r routes /\ atSeat a slots=0 /\
     atSeat b slots=fst r /\ atSeat c slots=fst (snd r) /\ atSeat d slots=fst (snd (snd r)).
Proof.
  assert (mem:forall j,In j seats) by (intros [];unfold seats;simpl;auto).
  pose proof (proj1 (forallb_forall _ _) seat_table_law _ (mem a)) as x.
  pose proof (proj1 (forallb_forall _ _) x _ (mem b)) as y.
  pose proof (proj1 (forallb_forall _ _) y _ (mem c)) as z.
  pose proof (proj1 (forallb_forall _ _) z _ (mem d)) as f.
  apply existsb_exists in f. destruct f as [s [_ g]].
  apply andb_true_iff in g. destruct g as [ok i].
  apply existsb_exists in i. destruct i as [r [j h]].
  unfold align in h. repeat rewrite andb_true_iff in h. repeat rewrite N.eqb_eq in h.
  exists s,r. split. exact (rearr_law _ _ ok). tauto.
Qed.

Local Transparent ten.
Theorem mapped_law (a b:N) (v e:list N) (h:carries (b,(a,(v,e)))=true)
    (f:N->bool) (s:bool) (m:Mono f b s) :
    relabel v e=true /\ Mono (fun i=>f (item e i)) a s.
Proof.
  unfold carries in h. cbn [fst snd] in h. repeat rewrite andb_true_iff in h.
  destruct h as [[eq g] t]. split. exact g.
  intros i x. apply m.
  assert (p:i<10).
  { apply (proj1 (N.ones_spec_iff 10 i)).
    change (N.testbit 1023 i=true).
    apply N.eqb_eq in eq.
    pose proof (f_equal (fun n=>N.testbit n i) eq) as y. cbv beta in y.
    rewrite N.land_spec,x in y. exact y. }
  assert (z:In i ten).
  { assert (r:In (N.to_nat i) (seq 0 10)) by (apply in_seq;lia).
    change (In i (map N.of_nat (seq 0 10))). rewrite <- (N2Nat.id i). apply in_map. exact r. }
  pose proof (proj1 (forallb_forall _ _) t _ z) as l. cbv beta in l. rewrite x in l. exact l.
Qed.

Local Transparent star four.
Theorem lift_law {u:N} {g:N->Code} {r:N->N} (G:Fan u g r)
    (p:Plan) (ok:LocalExact u p) (a b c d:Seat) (q:Follows [a;b;c;d] p)
    (slots:list N) (s:Permutation slots four) (i:N) (hi:i<120) :
    play p (r (see i (atSeat a slots))) (r (see i (atSeat b slots)))
      (r (see i (atSeat c slots))) (r (see i (atSeat d slots)))=g (Panel.head i).
Proof.
  destruct (world_law _ hi) as [m z].
  destruct (G _ m) as [t [j _]].
  pose proof (Permutation_trans (Permutation_map r z) j) as l.
  pose proof (eq_trans (Permutation_length l) (lengths_law _ (proj1 (proj1 (choices_law _ _ _) t)))) as sz.
  rewrite length_map in sz.
  pose proof (Permutation_trans (Panel.place_law r _ _ sz s) l) as perm.
  pose proof (eq_trans (play_law p _ _ _ _ _ q) (ok _ t _ perm)) as v.
  repeat rewrite (seat_law r _ slots s) in v. exact v.
Qed.

Local Transparent shapes.
Local Opaque twice distinct.
Theorem impossible_law (u:N) (h:multiplicity u=5%nat)
    (p:Plan) (a b c d:Seat) (q:Follows [a;b;c;d] p) (ok:LocalExact u p) : False.
Proof.
  destruct (seats_law a b c d) as [slots [[j [k [l ws]]] [s [t [ea [eb [ec ed]]]]]]].
  cbn [fst snd] in eb,ec,ed.
  assert (start:begins (shapes j)=true).
  { unfold shapes. destruct (N.eqb j 0). exact (proj1 starts_law). exact (proj2 starts_law). }
  unfold begins in start. apply andb_true_iff in start. destruct start as [painted checked].
  destruct (paints_law _ (fun x=>probe p (edge u x)) painted) as [m [i [z one]]].
  apply in_map_iff in i. destruct i as [[m' [n [v e]]] [eq ii]]. cbn [fst] in eq. subst m'.
  destruct (mapped_law n m v e (proj1 (forallb_forall _ _) checked _ ii) _ _ one) as [ren mono].
  pose proof (relabel_law (chart_law u h) v e ren) as F.
  pose proof (proj1 (forallb_forall _ _) joined_law _ t) as h0.
  unfold joined in h0. cbn [fst snd] in h0.
  pose proof (proj1 (forallb_forall _ _) h0 _ ii) as j0.
  apply existsb_exists in j0. destruct j0 as [[n' fs] [kk e0]].
  cbn [fst snd] in e0. apply N.eqb_eq in e0. subst n'.
  pose proof (proj1 (forallb_forall _ _) ends_law _ t) as h1.
  unfold checkRoute in h1. cbn [fst snd] in h1.
  pose proof (proj1 (forallb_forall _ _) h1 _ kk) as w.
  refine (obstruction_law F p j k l _ n fs w z mono).
  intros x hx. pose proof (lift_law F p ok a b c d q slots s x hx) as y.
  now rewrite ea,eb,ec,ed in y.
Qed.

Theorem lower_law (u:N) (h:multiplicity u=5%nat) (p:Plan) (js:list Seat)
    (q:Follows js p) (ok:LocalExact u p) : (5<=length js)%nat.
Proof.
  destruct (Nat.leb_spec0 5 (length js)) as [v|v]. exact v.
  set (extra:=repeat A (4-length js)).
  pose proof (pad_law p js extra q) as g.
  assert (n:length (js++extra)=4%nat) by (unfold extra;rewrite length_app,repeat_length;lia).
  remember (js++extra)%list as ss in g,n.
  destruct ss as [|a [|b [|c [|d [|x xs]]]]];try discriminate.
  exfalso. exact (impossible_law u h p a b c d g ok).
Qed.
