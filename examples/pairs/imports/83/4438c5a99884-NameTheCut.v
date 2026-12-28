(* One shared reader must know which convention its sender uses.
   The tag depends on the cut alone. Only the reader sees the tag. *)
From Stdlib Require Import PeanoNat Arith Lia List Bool.
Require Import LiveStart BeforeAfter TwoPlans.
Import ListNotations.
Open Scope nat_scope.
Local Opaque warning.

Definition shared l u d (tag:nat->nat) :=
  exists p:bool->plan d, exists read:nat->bool->list bool->nat->Prop,
    forall r,l<=r -> r<=u -> forall i t,
      read (tag r) (ticket r i) (walk (p (ticket r i)) i) t <-> bell i t.
Definition names l u (tag:nat->nat) :=
  forall r s,l<=r -> r<s -> s<=u -> tag r<>tag s.

Lemma unmask l u d tag (hi:u<=15) (yes:shared l u d tag) : names l u tag.
Proof.
  destruct yes as [p [read h]];intros r s a b c e.
  assert (msg:ticket r r=ticket s (r+16)).
  { rewrite live_note by (unfold live;lia).
    unfold ticket,flag,route,phase.
    rewrite period16,(Nat.mod_small r 16) by lia.
    rewrite (proj2 (Nat.ltb_ge (r+16) 15) ltac:(lia)),(proj2 (Nat.ltb_lt r s) b),
      Nat.ltb_irrefl;reflexivity. }
  apply (leave r (r+16) 29 ltac:(lia) ltac:(lia) middle).
  intro t. rewrite <- (h r a ltac:(lia) r t),<- (h s ltac:(lia) c (r+16) t),e,msg.
  rewrite (echo _ r (r+16) ltac:(unfold phase;now rewrite period16));reflexivity.
Qed.

Definition works r d (p:bool->plan d) :=
  reads (fun i=> walk (p (ticket r i)) i) (ticket r).
Lemma agree l u d tag (p:bool->plan d) (named:names l u tag)
   (h:forall r,l<=r -> r<=u -> works r d p) : shared l u d tag.
Proof.
  exists p. exists (fun a c w t=>exists r, l<=r /\ r<=u /\ tag r=a /\ exists x,
    ticket r x=c /\ walk (p (ticket r x)) x=w /\ bell x t).
  intros r rl ru i t;split.
  - intros [s [sl [su [e [x [j [g hit]]]]]]].
    assert (s=r).
    { destruct (Nat.lt_trichotomy s r) as [k|[k|k]];[|exact k|];exfalso.
      - exact (named s r sl k ru e).
      - exact (named r s rl k su (eq_sym e)). }
    subst s. exact (proj1 (proj1 (decides _ _) (h r rl ru) x i j g t) hit).
  - intro paid. exists r;split;[exact rl|split;[exact ru|split;[reflexivity|]]].
    exists i;exact (conj eq_refl (conj eq_refl paid)).
Qed.

Lemma ready_range l u d tag (p:bool->plan d) (named:names l u tag) (only:single)
   (good:ready p) (left:u<2*d) (right:15-l<2*d) : shared l u d tag.
Proof.
  apply (agree l u d tag p named);intros r a b.
  apply (proj2 (decides _ _)). intros i j x y.
  destruct (Nat.lt_ge_cases i 15) as [here|far].
  - rewrite (chosen r d p good ltac:(lia) ltac:(lia) i j here x y);intro;reflexivity.
  - destruct (Nat.lt_ge_cases j 15) as [here|late].
    + rewrite (chosen r d p good ltac:(lia) ltac:(lia) j i here (eq_sym x) (eq_sym y));intro;reflexivity.
    + exact (quiet only _ _ far late).
Qed.
Lemma share_more l u d e tag (le:d<=e) (yes:shared l u d tag) : shared l u e tag.
Proof.
  induction le;[assumption|]. destruct IHle as [p [read h]].
  exists (fun c=>ask 0 (p c) (p c)),(fun a c w=>read a c (tl w)).
  intros r x y i t;cbn [walk];destruct (pulse i 0);now apply h.
Qed.

Theorem together l u d tag (lo:l<=u) (hi:u<=15) :
   shared l u d tag <-> single /\ u<2*d /\ 15-l<2*d /\ names l u tag.
Proof.
  split.
  - intro ok. assert (client:forall r,l<=r -> r<=u -> cut r d).
    { destruct ok as [p [read h]]. intros r a b;exists p,(read (tag r));exact (h r a b). }
    pose proof (proj1 (all_cuts l d ltac:(lia)) (client l ltac:(lia) lo)).
    pose proof (proj1 (all_cuts u d hi) (client u lo ltac:(lia))).
    pose proof (unmask _ _ _ _ hi ok);tauto.
  - intros [only [a [b c]]]. destruct (Nat.le_gt_cases 8 d).
    + apply (share_more _ _ 8 d _ H).
      exact (ready_range l u 8 tag eight c only full ltac:(lia) ltac:(lia)).
    + assert (d=5 \/ d=6 \/ d=7) as [-> | [-> | ->]] by lia.
      * exact (ready_range l u 5 tag five c only first a b).
      * exact (ready_range l u 6 tag six c only next a b).
      * exact (ready_range l u 7 tag seven c only more a b).
Qed.

Lemma nodup_images {X Y:Type} (f:X->Y) (xs:list X) (clean:NoDup xs)
    (inj:forall i j,In i xs -> In j xs -> f i=f j -> i=j) : NoDup (map f xs).
Proof.
  induction clean as [|x xs fresh nd ih];[constructor|].
  simpl;constructor.
  - intro a. apply in_map_iff in a. destruct a as [y [e h]].
    assert (y=x) by (apply inj;simpl;auto). subst;contradiction.
  - apply ih. intros i j a b;apply inj;simpl;auto.
Qed.
Definition possible l u d m :=
  exists tag:nat->nat, (forall r,l<=r -> r<=u -> tag r<m) /\ shared l u d tag.
Theorem tag_price l u d m (lo:l<=u) (hi:u<=15) :
    possible l u d m <-> single /\ u<2*d /\ 15-l<2*d /\ u-l<m.
Proof.
  split.
  - intros [tag [size ok]].
    destruct (proj1 (together _ _ _ _ lo hi) ok) as [only [a [b named]]].
    assert (nd:NoDup (map tag (seq l (u-l+1)))).
    { apply nodup_images;[apply seq_NoDup|]. intros i j x y e;apply in_seq in x,y.
      destruct (Nat.lt_trichotomy i j) as [k|[k|k]];[|exact k|];exfalso.
      - exact (named i j ltac:(lia) k ltac:(lia) e).
      - exact (named j i ltac:(lia) k ltac:(lia) (eq_sym e)). }
    assert (inc:incl (map tag (seq l (u-l+1))) (seq 0 m)).
    { intros i h;apply in_map_iff in h;destruct h as [r [<- h]].
      apply in_seq in h;apply in_seq;split;[lia|];apply size;lia. }
    pose proof (NoDup_incl_length nd inc). rewrite length_map,!length_seq in H.
    split;[assumption|lia].
  - intros [only [a [b low]]]. exists (fun r=>r-l);split;[intros;lia|].
    apply (proj2 (together _ _ _ _ lo hi)). split;[assumption|].
    split;[assumption|split;[assumption|]]. unfold names;intros;lia.
Qed.
