(* A pair of trees for a whole interval of cuts. Four pair tests and
   one overlapping test isolate nine consecutive phases at depth five. *)
From Stdlib Require Import PeanoNat Arith Lia List Bool.
Require Import LiveStart BeforeAfter.
Import ListNotations.
Open Scope nat_scope.
Local Opaque warning.

Fixpoint repeat_at t d : plan d :=
  match d with 0 => stop | S j => ask t (repeat_at t j) (repeat_at t j) end.
Fixpoint scan xs z : plan (S (length xs)) :=
  match xs with
  | [] => ask z stop stop
  | t::ts => ask t (repeat_at (S t) (S (length ts))) (scan ts z)
  end.
Definition five (c:bool) : plan 5 :=
  if c then scan [0;14;12;10] 9 else scan [3;5;7;9] 10.
Definition six (c:bool) : plan 6 :=
  if c then scan [0;14;12;10;8] 7 else scan [3;5;7;9;11] 12.
Definition seven (c:bool) : plan 7 :=
  if c then scan [0;14;12;10;8;6] 5 else scan [3;5;7;9;11;13] 14.
Definition eight (c:bool) : plan 8 :=
  if c then scan [0;14;12;10;8;6;4] 3 else scan [3;5;7;9;11;13;15] 16.

Definition rank (c:bool) i := if c then i else 14-i.
Definition ready {d} (p:bool->plan d) :=
  forall c i j,i<15 -> rank c i+1<2*d -> j<16 ->
     walk (p c) i=walk (p c) j -> i=j.
Fixpoint equal (x y:list bool) :=
  match x,y with
  | [],[]=>true
  | a::s,b::t=>Bool.eqb a b && equal s t
  | _,_=>false end.
Lemma refl xs : equal xs xs=true.
Proof. induction xs;[reflexivity|destruct a;cbn;assumption]. Qed.
Definition trial {d} (p:bool->plan d) :=
  forallb (fun c=>forallb (fun i=>forallb (fun j=>
    implb ((rank c i+1 <? 2*d) && equal (walk (p c) i) (walk (p c) j))
      (i =? j)) (seq 0 16)) group) [true;false].
Lemma tested d (p:bool->plan d) : trial p=true -> ready p.
Proof.
  intros h c i j a b z e. unfold trial in h.
  rewrite forallb_forall in h;specialize (h c ltac:(destruct c;simpl;auto)).
  rewrite forallb_forall in h;specialize (h i (proj2 (member i) a)).
  rewrite forallb_forall in h;specialize (h j ltac:(apply in_seq;lia)).
  rewrite e,refl,(proj2 (Nat.ltb_lt _ _) b) in h. apply Nat.eqb_eq;exact h.
Qed.
Lemma first : ready five. Proof. apply tested;vm_compute;reflexivity. Qed.
Lemma next : ready six. Proof. apply tested;vm_compute;reflexivity. Qed.
Lemma more : ready seven. Proof. apply tested;vm_compute;reflexivity. Qed.
Lemma full : ready eight. Proof. apply tested;vm_compute;reflexivity. Qed.

Lemma chosen k d (p:bool->plan d) (sound:ready p) (a:k<2*d) (b:15-k<2*d)
    i j (x:live i) (same:ticket k i=ticket k j)
    (record:walk (p (ticket k i)) i=walk (p (ticket k j)) j) : i=j.
Proof.
  rewrite <-same in record.
  assert (bound:rank (ticket k i) i+1<2*d).
  { rewrite live_note by assumption. unfold rank;destruct (Nat.ltb_spec i k);lia. }
  assert (ph:i=phase j).
  { apply (sound (ticket k i));[exact x|exact bound|unfold phase;apply Nat.mod_upper_bound;lia|].
    rewrite record;apply echo. unfold phase;now rewrite Nat.Div0.mod_mod. }
  unfold ticket,flag,route in same;unfold live in x.
  replace (phase i) with i in same by (unfold phase;symmetry;apply Nat.mod_small;lia).
  rewrite <- ph in same. destruct (Nat.ltb_spec i 15);[|lia].
  destruct (Nat.ltb_spec j 15).
  - unfold phase in ph;rewrite Nat.mod_small in ph by lia;assumption.
  - destruct (i <? k);discriminate.
Qed.

Lemma use_cut k d (p:bool->plan d) (sound:ready p) (a:k<2*d) (b:15-k<2*d)
    (only:single) : cut k d.
Proof.
  exists p. apply (proj2 (decides _ _)). intros i j u v.
  destruct (Nat.lt_ge_cases i 15) as [here|far].
  - rewrite (chosen k d p sound a b i j here u v);intro;reflexivity.
  - destruct (Nat.lt_ge_cases j 15) as [here|late].
    + rewrite (chosen k d p sound a b j i here (eq_sym u) (eq_sym v));intro;reflexivity.
    + exact (quiet only _ _ far late).
Qed.
Lemma pad note d e (de:d<=e) (win:keeps note d) : keeps note e.
Proof.
  induction de as [|e le ih];[assumption|].
  destruct ih as [p [read h]]. exists (fun c=>ask 0 (p c) (p c)).
  exists (fun c xs t=>read c (tl xs) t).
  intros i t;cbn [walk]. destruct (pulse i 0);apply h.
Qed.
Theorem all_cuts k d (valid:k<=15) :
    cut k d <-> single /\ k<2*d /\ 15-k<2*d.
Proof.
  split.
  - intro good;split;[exact (requires _ _ good)|exact (cut_min _ _ valid good)].
  - intros [only [a b]]. destruct (Nat.le_gt_cases 8 d).
    + apply (pad _ 8 _ H);exact (use_cut k 8 eight full ltac:(lia) ltac:(lia) only).
    + assert (d=5 \/ d=6 \/ d=7) as [-> | [-> | ->]] by lia.
      * exact (use_cut k 5 five first a b only).
      * exact (use_cut k 6 six next a b only).
      * exact (use_cut k 7 seven more a b only).
Qed.
Theorem early_price d : early d <-> single /\ 5<=d.
Proof.
  split.
  - intro h;split;[destruct h as [note h];exact (requires _ _ h)|exact (early_min _ h)].
  - intros [only high]. exists (ticket 8). apply (proj2 (all_cuts 8 d ltac:(lia)));split;[exact only|lia].
Qed.
Lemma plain8 (only:single) : reads (walk (eight true)) flag.
Proof.
  apply (proj2 (decides _ _));intros i j a b.
  unfold flag in a. destruct (Nat.ltb_spec i 15),(Nat.ltb_spec j 15);try discriminate.
  - assert (e:i=j) by (apply (full true i j);[assumption|unfold rank;lia|lia|exact b]).
    subst;intro;reflexivity.
  - apply quiet;assumption.
Qed.
Theorem flag_price d : clear d <-> single /\ 8<=d.
Proof.
  split.
  - intro good;split;[exact (requires _ _ good)|].
    pose proof (budget flag d good true group whole (fun i h => proj2 (Nat.ltb_lt _ _)
      (proj1 (member i) h))). change (length group) with 15 in *;lia.
  - intros [only high]. apply (pad flag 8 d high).
    exists (fun _=>eight true). exact (plain8 only).
Qed.
Theorem adaptive_min d (good:adaptive d) : single /\ 8<=d.
Proof.
  destruct good as [p good]. destruct (proj1 (test _ (echo p)) good) as [only inject].
  pose proof (capacity d p _ whole inject). change (length group) with 15 in *;split;auto;lia.
Qed.
Theorem adaptive_win (only:single) : adaptive 8.
Proof. exists (eight true),flag;exact (plain8 only). Qed.
