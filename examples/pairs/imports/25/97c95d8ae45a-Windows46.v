(* Local evaluation property. No assumption of row separation. *)
From Stdlib Require Import ZArith Arith Lia List.
Require Import Tight46 Fare46 CountGate ClaimOnce ThreeWords.
Require Slots46 AllEndings RowScale.
Import ListNotations.

Open Scope Z_scope.

Definition samples := forall x y, (0<x<y)%nat -> (top<=Nat.log2 x)%nat ->
  forall t, 2<=t -> evaluation 46 x y (6*t) (184*t) (8280*t+52) t.

Theorem ordered (boxes:samples) x y (first:Tight46.qualifies x)
    (second:Tight46.qualifies y) (lt:(x<y)%nat) (eq:tag x=tag y) : False.
Proof.
  pose proof (amount_close _ _ first second lt eq) as dv.
  pose proof (jump _ _ _ lt dv) as le.
  pose proof (proj1 first) as lx. pose proof top_eq as base.
  pose proof (proj1 (amount_floor _ lx)).
  assert (a:0<=fee 3805 (level x)-3) by (rewrite <-fee_nat;lia).
  set (t:=level y/(5*level x)).
  assert (h:16982<=level x) by (unfold level;lia).
  pose proof (cover 3805 (level x) (level y) ltac:(lia) h ltac:(lia)) as fit.
  fold t in fit. destruct fit as [p [paid1 paid2]].
  assert (pos:(0<x)%nat) by (destruct x;[change (16982<=0) in h;lia|lia]).
  pose proof (boxes x y ltac:(lia) lx t p) as obs.
  assert (paidY:paid 46 y (fee 3805 (level y))).
  { rewrite <-fee_nat,payment. exact (proj2 second). }
  eapply ClaimOnce.impossible;[exact obs|exact a|exact dv|exact paidY| |].
  - rewrite expand. exact paid1.
  - rewrite expand,Z.max_r by lia. rewrite Z.max_r in paid2 by lia.
    replace (6*t-t) with (5*t) by lia. exact paid2.
Qed.

Open Scope nat_scope.
Definition live n := n=93 \/ Tight46.qualifies n.
Definition held n := CountGate.warning n 46.
Definition wide c := forall xs:list nat, NoDup xs -> (forall n, In n xs -> live n) -> length xs<=c.

Lemma one (boxes:samples) x y (a:Tight46.qualifies x) (b:Tight46.qualifies y)
    (e:tag x=tag y) : x=y.
Proof.
  destruct (Nat.lt_trichotomy x y) as [l|[h|r]];[|assumption|].
  - exact (False_ind _ (ordered boxes _ _ a b l e)).
  - exact (False_ind _ (ordered boxes _ _ b a r (eq_sym e))).
Qed.

Lemma register (input:sheet) n (h:held n) : live n.
Proof.
  apply power_rule in h. destruct (lt_dec (Nat.log2 n) top).
  - left. now apply (earlier input).
  - right. apply catches;[assumption|lia].
Qed.

Lemma sep (input:sheet) (boxes:samples) : Slots46.separate.
Proof.
  intros x y a b e f same.
  destruct (register input x (proj2 (power_rule x 46) a)) as [q|s];[contradiction|].
  destruct (register input y (proj2 (power_rule y 46) b)) as [q|r];[contradiction|].
  apply (one boxes _ _ s r same).
Qed.

Lemma live_tag n (h:Tight46.qualifies n) : In (tag n) AllEndings.roster.
Proof.
  apply (proj1 (AllEndings.exact46 11 (le_n 11) 0 (tag n))).
  exists n. split;[lia|split;[|reflexivity]].
  apply (Fork46.weaker _ (need n));[|exact (proj2 h)].
  pose proof (proj1 (amount_floor _ (proj1 h)));lia.
Qed.

Lemma nd (boxes:samples) xs : NoDup xs -> (forall n, In n xs -> live n) ->
    NoDup (map Slots46.name xs).
Proof.
  intro n. induction n as [|a xs fresh _ ih];intro h;cbn [map];[constructor|].
  constructor.
  - intro m. apply in_map_iff in m. destruct m as [x [e p]]. apply fresh.
    assert (E:x=a).
    { pose proof (Nat.mod_upper_bound x 512 ltac:(lia)).
      pose proof (Nat.mod_upper_bound a 512 ltac:(lia)).
      unfold Slots46.name in e. destruct (x=?93) eqn:X,(a=?93) eqn:A;
      try apply Nat.eqb_eq in X;try apply Nat.eqb_eq in A;try lia.
      apply Nat.eqb_neq in X,A.
      destruct (h x (or_intror p)) as [i|i];[contradiction|].
      destruct (h a (or_introl eq_refl)) as [j|j];[contradiction|].
      exact (one boxes _ _ i j e). }
    now rewrite <-E.
  - apply ih. intros x p. apply h;now right.
Qed.

Theorem reserve (boxes:samples) : wide 45.
Proof.
  intros xs nodup ok.
  pose proof (nd boxes xs nodup ok) as d.
  assert (m:incl (map Slots46.name xs) (512::AllEndings.roster)).
  { intros z p. apply in_map_iff in p. destruct p as [n [<- px]].
    unfold Slots46.name. destruct (n=?93) eqn:E;[now left|]. right.
    apply Nat.eqb_neq in E. destruct (ok n px) as [q|h];[contradiction|].
    exact (live_tag _ h). }
  pose proof (NoDup_incl_length d m) as B. rewrite length_map in B. exact B.
Qed.

Definition familyBound (P:nat->Prop) b :=
  forall xs:list nat,NoDup xs -> (forall n, In n xs -> P n) -> length xs<=b.
Definition account (P:nat->Prop) b :=
  exists xs:list nat, NoDup xs /\ length xs<=b /\ forall n, In n xs <-> P n.

Lemma hit_limit (input:sheet) (boxes:samples) : familyBound held 45.
Proof.
  intros xs ndx h. apply (Slots46.cap_with (sep input boxes)).
  split;[assumption|]. intros n p. apply power_rule. exact (h n p).
Qed.

Theorem known : held 93.
Proof. apply power_rule. exact (RowScale.halfway 46). Qed.

Theorem fewer (input:sheet) (boxes:samples) x (ok:Tight46.qualifies x) (bad:~held x) :
  familyBound held 44.
Proof.
  intros xs h sub. assert (fresh:~In x xs) by (intro m;apply bad,sub,m).
  assert (size:length (x::xs)<=45).
  { apply (reserve boxes);[now constructor|]. intros n [<-|m].
    - right;assumption.
    - apply (register input),sub,m. }
  cbn in size;lia.
Qed.

(* As in Room B's TwoKinds.complete, only the existence of a full list
   from a bound on arbitrary finite samples needs classical logic. *)
From Stdlib Require Import Classical_Prop.

Lemma complete (P:nat->Prop) b (s:familyBound P b) : account P b.
Proof.
  induction b as [|b ih].
  - exists [];split;[constructor|split;[cbn;lia|]].
    intro n;split;[intros []|]. intro hn.
    assert (u:length [n]<=0).
    { apply s. constructor;[auto|constructor]. intros t [<-|[]];assumption. }
    cbn in u;lia.
  - destruct (classic (exists xs,NoDup xs /\ length xs=S b /\ forall n,In n xs -> P n))
      as [[xs [ndx [eq ok]]]|none].
    + exists xs;split;[assumption|split;[lia|]].
      intro n;split;[auto|]. intro hn. destruct (in_dec Nat.eq_dec n xs);[assumption|].
      assert (u:length (n::xs)<=S b).
      { apply s. constructor;auto. intros t [<-|m];auto. }
      cbn in u;lia.
    + assert (bound:familyBound P b).
      { intros xs nx ok. pose proof (s _ nx ok).
        destruct (Nat.eq_dec (length xs) (S b));[exfalso;apply none;exists xs;auto|lia]. }
      destruct (ih bound) as [xs [nx [size h]]]. exists xs;split;[assumption|split;[lia|assumption]].
Qed.

Theorem census (input:sheet) (boxes:samples) : held 93 /\ account held 45.
Proof. split;[exact known|apply complete,hit_limit;assumption]. Qed.
