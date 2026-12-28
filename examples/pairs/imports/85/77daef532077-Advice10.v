From Stdlib Require Import Arith Bool List Lia.
Require Import CutMenus Score10 Twenty10 Scale10 Prize10.
Import ListNotations.
Open Scope bool_scope.

Definition Maker := nat->nat->nat.
Definition Hint := nat->nat.
Definition silent : Hint := fun _=>0.
Definition flag (h:nat) := if (h=?2)||(h=?8) then 1 else 0.
Definition reveal : Hint := fun n=>n.

Definition fits m i (x:option nat) :=
   match x with None=>True | Some a=>present m i a end.
Definition read w m i (x:option nat) :=
   match x with None=>total w m i | Some a=>after w m i a end.
Definition robust q w m := forall i j x y,fits m i x -> fits m j y ->
   read w m i x mod q=read w m j y mod q -> i=j.
Definition plan q (t:Hint) (g:Maker) :=
   forall k,1<=k -> robust q (g (t (2^k mod 10))) (2^k).
Definition budget t n := exists q,0<q /\ q<=n /\ exists g,plan q t g.

Lemma needed_phase q t g : plan q t g -> forall h,phase h -> passes q (g (t h)) h.
Proof.
  intros ok h e i j x y lx ly a. destruct (later _ e) as [k [p [<- b]]].
  pose proof (available _ i _ b lx) as u. pose proof (available _ j _ b ly) as v.
  apply (ok _ p i j (Some (20+x)) (Some (20+y)) u v).
  apply (proj2 (exchange _ _ _ _ _ _ _ (growing _ p) u v)).
  replace ((20+x) mod 10) with x by (pose proof (Nat.mod_unique (20+x) 10 2 x lx ltac:(lia));lia).
  replace ((20+y) mod 10) with y by (pose proof (Nat.mod_unique (20+y) 10 2 y ly ltac:(lia));lia).
  exact a.
Qed.

Lemma always w m i z : w 0=0 -> 2<=m -> fits m i z ->
    exists x,present m i x /\ read w m i z=after w m i x.
Proof.
  intros h l a. destruct z as [x|].
  - exists x;now split.
  - assert (N:present m i 0) by (apply member;destruct i;cbn [lo hi];lia).
    exists 0. split;[assumption|]. unfold read,after,total.
    pose proof (put_back w 0 _ (clean _ _ (clean _ _ (seq_NoDup _ _))) N) as eq.
    rewrite Nat.Div0.mod_0_l,h,Nat.add_0_r in eq. symmetry. exact eq.
Qed.

Lemma enough q t g :
   (forall h,phase h -> g (t h) 0=0 /\ passes q (g (t h)) h) -> plan q t g.
Proof.
  intros ok k p i j x y u v e. destruct (ok _ (cycle _ p)) as [a b].
  destruct (always _ _ _ _ a (growing _ p) u) as [s [m g1]].
  destruct (always _ _ _ _ a (growing _ p) v) as [z [n g2]].
  rewrite g1,g2 in e.
  exact (b i j _ _ (Nat.mod_upper_bound s 10 ltac:(lia)) (Nat.mod_upper_bound z 10 ltac:(lia))
    (proj1 (exchange _ _ _ _ _ _ _ (growing _ p) m n) e)).
Qed.

Definition fixed : Maker := fun _=>price.
Definition informed a x :=
  if a=?1 then match x with
  | 2|3=>1 |4|5=>12 |6|7=>3 |8|9=>14 | _=>0 end
  else match x with
  | 2|3=>3 |4|5=>1 |6|7=>14 |8|9=>12 | _=>0 end.

Definition precise h x :=
  if (x=?h)||(x=? (3*h+1) mod 10) then 2
  else if (x=? (2*h) mod 10) then 1 else if x=? (2*h+1) mod 10 then 7 else 0.

Definition check q (t:Hint) (g:Maker) :=
  forallb (fun h => let w:=g (t h) in
    (w 0=?0) && forallb (fun i=>forallb (fun j=>
       forallb (fun x=>forallb (fun y=>
         negb ((amount w h i+w x) mod q=?(amount w h j+w y) mod q) ||
         (encode i=?encode j)) (seq 0 10)) (seq 0 10)) models) models) phases.

Theorem correct q t g : check q t g=true -> plan q t g.
Proof.
  intro ok. apply enough. intros h p.
  pose proof (proj1 (forallb_forall _ _) ok _ (four h p)) as u. cbn beta zeta in u.
  apply Bool.andb_true_iff in u. destruct u as [a b].
  split;[now apply Nat.eqb_eq|]. intros i j x y lx ly e.
  pose proof (proj1 (forallb_forall _ _) b _ (all_rows i)) as r.
  pose proof (proj1 (forallb_forall _ _) r _ (all_rows j)) as c.
  pose proof (proj1 (forallb_forall _ _) c _ (proj2 (in_seq 10 0 x) ltac:(lia))) as d.
  pose proof (proj1 (forallb_forall _ _) d _ (proj2 (in_seq 10 0 y) ltac:(lia))) as z.
  cbn beta in z. rewrite e,Nat.eqb_refl in z. cbn [negb orb] in z.
  now apply same,Nat.eqb_eq.
Qed.

Theorem no_hint : plan 20 silent fixed.
Proof. apply correct. vm_compute;reflexivity. Qed.
Theorem one_hint : plan 15 flag informed.
Proof. apply correct. vm_compute;reflexivity. Qed.
Theorem full_hint : plan 12 reveal precise.
Proof. apply correct. vm_compute;reflexivity. Qed.

Theorem triple_price u : budget silent u <-> 20<=u.
Proof.
  split.
  - intros [q [p [l [g h]]]]. refine (Nat.le_trans _ q _ _ l).
    apply (minimal _ p (g 0)),reduction. exact (needed_phase _ _ _ h).
  - intro h. exists 20. split;[lia|]. split;[assumption|]. exists fixed. exact no_hint.
Qed.
