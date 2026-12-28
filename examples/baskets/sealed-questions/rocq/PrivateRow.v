From Stdlib Require Import NArith List Bool Lia PeanoNat Sorting.Permutation.
Require Import Candidates Inspect LocalTalk SmallMessages ColorCover Panel Barriers ThreeAnswers Atlas Stops PairsTable.
Import ListNotations.
Open Scope N_scope.


(* Reveal one whole row, in addition to three preassigned bits. *)
Definition Enough (u:N) (w a b c:Seat) (f g h:N->bool) :=
  forall t s,In t (choices u None) -> In s (choices u None) -> forall xs ys,
    Permutation xs (rows t) -> Permutation ys (rows s) ->
    atSeat w xs=atSeat w ys ->
    f (atSeat a xs)=f (atSeat a ys) -> g (atSeat b xs)=g (atSeat b ys) ->
    h (atSeat c xs)=h (atSeat c ys) -> t=s.

Local Opaque quartets rows choices star Panel.head world starts patterns tables seatings.
Theorem slots_law (w a b c:Seat) (ok:active w a b c=true) :
    exists slots,Permutation slots four /\ atSeat w slots=0 /\ atSeat a slots=1 /\
    In (atSeat b slots,atSeat c slots) patterns.
Proof.
  assert (mem:forall j,In j seats) by (intros [];unfold seats;simpl;auto).
  pose proof (proj1 (forallb_forall _ _) PairsTable.seat_law _ (mem w)) as x.
  pose proof (proj1 (forallb_forall _ _) x _ (mem a)) as y.
  pose proof (proj1 (forallb_forall _ _) y _ (mem b)) as z.
  pose proof (proj1 (forallb_forall _ _) z _ (mem c)) as v.
  cbv beta in v. unfold seatTest in v. rewrite ok in v. cbn [negb orb] in v.
  apply existsb_exists in v. destruct v as [slots [_ t]].
  cbv beta in t. repeat rewrite andb_true_iff in t. destruct t as [[p e] [q r]].
  apply N.eqb_eq in e,q. apply existsb_exists in r. destruct r as [i [j k]].
  apply Panel.same_law in k. subst i. exists slots. exact (conj (rearr_law _ _ p) (conj e (conj q j))).
Qed.

Theorem lift_law {u:N} {t:N->Code} {r:N->N} (G:Fan u t r)
    (w a b c:Seat) (f g h:N->bool) (ok:Enough u w a b c f g h)
    (slots:list N) (p:Permutation slots four) (z:atSeat w slots=0) (e:atSeat a slots=1) :
    Separates (atSeat b slots) (atSeat c slots) (fun x=>f (r x)) (fun x=>g (r x)) (fun x=>h (r x)).
Proof.
  set (recs:=fun i=>Panel.place r (snd (world i)) slots).
  assert (real:forall i,i<120 ->
      In (t (Panel.head i)) (choices u None) /\ Permutation (recs i) (rows (t (Panel.head i)))).
  { intros i hi. destruct (world_law _ hi) as [m l]. destruct (G _ m) as [i0 [j _]].
    pose proof (Permutation_trans (Permutation_map r l) j) as perm.
    pose proof (eq_trans (Permutation_length perm) (lengths_law _ (proj1 (proj1 (choices_law _ _ _) i0)))) as len.
    rewrite length_map in len. split. exact i0.
    exact (Permutation_trans (Panel.place_law r _ _ len p) perm). }
  intros i j hi hj first fa gb hc.
  destruct (real i hi) as [m1 xs]. destruct (real j hj) as [m2 ys].
  apply (proj2 (proj2 (G _ (proj1 (world_law _ hi)))) _ (proj1 (world_law _ hj))).
  apply (ok _ _ m1 m2 _ _ xs ys);unfold recs;repeat rewrite (Panel.seat_law r _ slots p).
  - rewrite z. exact (f_equal r first).
  - rewrite e. exact fa.
  - exact gb.
  - exact hc.
Qed.

Local Opaque relabel edge covers.
Theorem obstruction_law (u:N) (h5:multiplicity u=5%nat)
    (w a b c:Seat) (ac:active w a b c=true) (f g h:N->bool) :
    ~Enough u w a b c f g h.
Proof.
  intros ok. destruct (slots_law w a b c ac) as [slots [s [z [e ab]]]].
  pose proof start_law as ss. unfold begins in ss. apply andb_true_iff in ss.
  destruct ss as [painted checked].
  destruct (paints_law _ (fun x=>f (edge u x)) painted) as [m [i [d F]]].
  apply in_map_iff in i. destruct i as [[m' [n [v r]]] [eq ii]]. cbn [fst] in eq. subst m'.
  destruct (Stops.mapped_law n m v r (proj1 (forallb_forall _ _) checked _ ii) _ _ F) as [ren mono].
  pose proof (relabel_law (chart_law u h5) v r ren) as fan.
  pose proof (PrivateRow.lift_law fan w a b c f g h ok slots s z e) as good.
  pose proof (proj1 (forallb_forall _ _) join_law _ ii) as i0.
  apply existsb_exists in i0. destruct i0 as [[n' rs] [ir ih]]. apply N.eqb_eq in ih.
  cbn [fst snd] in ih. subst n'.
  pose proof (proj1 (forallb_forall _ _) table_law _ ir) as all.
  unfold checkBlock in all. cbn [fst snd] in all. apply andb_true_iff in all.
  pose proof (proj1 (forallb_forall _ _) (proj2 all) _ ab) as f0.
  apply existsb_exists in f0. destruct f0 as [[k [l ts]] [it pp]].
  unfold pairOK in pp. cbn [fst snd] in pp. apply andb_true_iff in pp.
  destruct pp as [x y]. apply N.eqb_eq in x,y. subst k. subst l.
  pose proof (proj1 (forallb_forall _ _) (proj1 all) _ it) as tq.
  unfold passes in tq. apply andb_true_iff in tq.
  exact (triangle_law n _ _ ts _ _ _ d mono (proj1 tq) (proj2 tq) good).
Qed.
