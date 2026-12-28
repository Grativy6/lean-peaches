From Stdlib Require Import List Bool Arith PeanoNat Lia Permutation.
Import ListNotations.

Definition eqN (a b : nat) := a = b.
Definition implies (a b : Prop) := a -> b.
Definition both (a b : Prop) := a /\ b.
Definition negP (a : Prop) := ~a.
Definition Clock := (nat*nat)%type.
Definition Clocks := list Clock.
Definition allClocks (p:Clocks->Prop) := forall cs,p cs.
Fixpoint factorial n := match n with O=>1 | S i=>S i*factorial i end.
Definition tick m c := 0<c /\ 2^c mod m=1 mod m /\
  forall i,i<c->2^i mod m=1 mod m -> i=0.
Definition valid (u:Clock) := tick (fst u) (snd u) /\
 Nat.gcd (fst u) 2=1 /\ Nat.gcd (fst u) (factorial 17)=1.
Definition checked (ls:Clocks) := forall c, In c ls -> valid c.
Definition size (ls:Clocks) := length ls.
Definition diff n (a b:Clock) :=
 let r:=n mod fst a in let s:=n mod fst b in let g:=Nat.gcd (snd a) (snd b) in
 (r<=?17) && (s<=?17) && negb (r mod g =? s mod g).
Definition failed (cs:Clocks) n :=
 exists a b,In a cs /\ In b cs /\ diff n a b=true.
Definition triple := [(19,18);(37,36);(67,66)].
Definition rightThree cs := Permutation cs triple.
Definition omit38 := [(19,18);(41,20);(67,66)].
Definition omit47 := [(19,18);(29,28);(67,66)].
Definition omit142 := [(19,18);(37,36);(23,11)].

Definition AllThree : Clocks -> Prop :=
fun cs => both (failed cs 38) (both (failed cs 47) (failed cs 142))
.

Definition ForcedLaw : Prop :=
allClocks (fun cs => implies (eqN (size cs) 3) (implies (checked cs)
 (implies (AllThree cs) (rightThree cs))))
.

Definition WorksLaw : Prop :=
both (checked triple) (AllThree triple)
.

Definition MissingLaw : Prop :=
both (both (checked omit38) (both (negP (failed omit38 38)) (both (failed omit38 47) (failed omit38 142))))
 (both (both (checked omit47) (both (failed omit47 38) (both (negP (failed omit47 47)) (failed omit47 142))))
       (both (checked omit142) (both (failed omit142 38) (both (failed omit142 47) (negP (failed omit142 142))))))
.

Lemma divisor k n : 0<k<=n -> Nat.divide k (factorial n).
Proof.
  intro l. induction n; [lia|].
  destruct (Nat.eq_dec k (S n)) as [->|ne]; cbn [factorial].
  - apply Nat.divide_factor_l.
  - apply Nat.divide_mul_r. apply IHn; lia.
Qed.

Lemma small_factor m d k : Nat.gcd m k=1 -> Nat.divide d m -> Nat.gcd d k=1.
Proof.
  intros cop sub. apply Nat.divide_1_r. rewrite <-cop.
  apply Nat.gcd_greatest;[eapply Nat.divide_trans;[apply Nat.gcd_divide_l|exact sub]|apply Nat.gcd_divide_r].
Qed.

Lemma tiny m n : (forall k,0<k<=n -> Nat.gcd m k=1) -> Nat.gcd m (factorial n)=1.
Proof.
  induction n;intro test.
  - apply Nat.divide_1_r. exact (Nat.gcd_divide_r m 1).
  - specialize (IHn ltac:(intros;apply test;lia)).
    apply Nat.divide_1_r. rewrite <- IHn at 1.
    apply Nat.gcd_greatest;[apply Nat.gcd_divide_l|].
    apply (Nat.gauss _ (S n)).
    + apply Nat.gcd_divide_r.
    + apply (small_factor m); [apply test;lia|apply Nat.gcd_divide_l].
Qed.

Definition small m := forallb (fun i => Nat.gcd m i=?1) (seq 1 17).
Lemma small_spec m : small m=true <-> Nat.gcd m (factorial 17)=1.
Proof.
  unfold small. rewrite forallb_forall. split.
  - intro test. apply tiny. intros k l. apply Nat.eqb_eq. apply test. apply in_seq. lia.
  - intros prime k atK. apply in_seq in atK. apply Nat.eqb_eq.
    apply Nat.divide_1_r.
    assert (sub:Nat.divide (Nat.gcd m k) (Nat.gcd m (factorial 17))).
    { apply Nat.gcd_greatest;[apply Nat.gcd_divide_l|].
      eapply Nat.divide_trans;[apply Nat.gcd_divide_r|apply divisor;lia]. }
    now rewrite prime in sub.
Qed.

Fixpoint phase m i :=
 match i with 0=>1 mod m | S j => let r:=phase m j in (r+r) mod m end.
Lemma phase_value m i : phase m i=2^i mod m.
Proof.
  induction i; [reflexivity|]. cbn [phase].
  rewrite IHi, <-Nat.Div0.add_mod. rewrite Nat.pow_succ_r'. f_equal. ring.
Qed.

Definition good c :=
 let m:=fst c in let t:=snd c in
 small m && (Nat.gcd m 2=?1) && (0<?t) &&
 (phase m t=?1 mod m) &&
 forallb (fun i=> negb (phase m i=?1 mod m) || (i=?0)) (seq 0 t).

Lemma checked_tick c : good c=true -> valid c.
Proof.
  destruct c as [m t]. unfold valid,good,tick;cbn [fst snd].
  rewrite !andb_true_iff,forallb_forall. intros [[[[ok cop] pos] end_] first].
  apply small_spec in ok. apply Nat.ltb_lt in pos. apply Nat.eqb_eq in cop,end_.
  rewrite phase_value in end_. split; [|auto].
  split; [assumption|]. split; [assumption|]. intros i l hit.
  specialize (first i ltac:(apply in_seq;lia)).
  rewrite phase_value,hit,Nat.eqb_refl in first. now apply Nat.eqb_eq.
Qed.

Definition menu:Clocks := [(1,1);(19,18);(23,11);(29,28);(31,5);(37,36);(41,20);(43,14);(47,23);(53,52);(59,58);(61,60);(67,66);(71,35);(73,9);(79,39);(83,82);(89,11);(97,48);(101,100);(103,51);(107,106);(109,36);(113,28);(127,7);(131,130);(137,68);(139,138)].
Lemma certified : forallb good menu=true.
Proof. vm_compute;reflexivity. Qed.
Lemma all_numbers :
  forallb (fun i => negb (small i) || existsb (fun c=>fst c=?i) menu) (seq 0 143)=true.
Proof. vm_compute;reflexivity. Qed.

Lemma unique_period m a b : tick m a -> tick m b -> a=b.
Proof.
  intros [pos [p fast]] [more [q slow]].
  destruct (Nat.lt_trichotomy a b) as [l|[e|g]];[specialize (slow a l p)| |specialize (fast b g q)]; lia.
Qed.

Lemma known c : valid c -> fst c <=142 -> In c menu.
Proof.
  intros [tick_ [_ prime]] low. apply small_spec in prime.
  pose proof all_numbers as all. rewrite forallb_forall in all.
  specialize (all (fst c) ltac:(apply in_seq;lia)). rewrite prime in all.
  cbn [negb orb] in all. apply existsb_exists in all as [u [listed equal]].
  apply Nat.eqb_eq in equal.
  pose proof certified as passes. apply forallb_forall with (x:=u) in passes;[|assumption].
  pose proof (proj1 (checked_tick u passes)) as oc.
  destruct c as [m a],u as [n b]. cbn [fst snd] in *. subst n.
  now rewrite (unique_period _ _ _ tick_ oc).
Qed.

Definition same (a b:Clock) := (fst a=?fst b) && (snd a=?snd b).
Lemma eq_test a b : same a b=true <-> a=b.
Proof. destruct a,b. unfold same;cbn. rewrite andb_true_iff,!Nat.eqb_eq. intuition congruence. Qed.
Definition rejects cs n := existsb (fun a=>existsb (diff n a) cs) cs.
Lemma rejects_iff cs n : rejects cs n=true <-> failed cs n.
Proof.
  unfold rejects,failed. rewrite existsb_exists. split.
  - intros [a [ma h]]. apply existsb_exists in h as [b [mb d]]. exists a,b. auto.
  - intros [a [b [ma [mb d]]]]. exists a. split;[exact ma|]. apply existsb_exists. now exists b.
Qed.

Definition has c cs := existsb (same c) cs.
Lemma has_yes c cs : has c cs=true -> In c cs.
Proof.
  intro e. apply existsb_exists in e as [x [inside same_]].
  apply eq_test in same_. congruence.
Qed.
Definition pass a b c :=
 let cs:=[a;b;c] in
 if rejects cs 38 && rejects cs 47 && rejects cs 142 then
   has (19,18) cs && has (37,36) cs && has (67,66) cs
 else true.
Definition early := filter (fun c=>fst c<=?38) menu.
Lemma check3 :
 forallb (fun a=>forallb (fun b=>forallb (pass a b) menu) early) early=true.
Proof. vm_compute;reflexivity. Qed.

Lemma useful n a b : 17<n -> diff n a b=true ->
 fst a<=n /\ fst b<=n /\ a<>b.
Proof.
  intros high yes. unfold diff in yes. rewrite !andb_true_iff in yes.
  destruct yes as [[l r] no]. apply Nat.leb_le in l,r.
  assert (cut:forall m,n mod m <=17 -> m<=n).
  { intros m le. destruct (Nat.le_gt_cases m n); [assumption|].
    rewrite Nat.mod_small in le by lia. lia. }
  split; [auto|]. split; [auto|].
  intros ->. rewrite Nat.eqb_refl in no. discriminate.
Qed.

Lemma arrange (cs:Clocks) a b : length cs=3 -> In a cs -> In b cs -> a<>b ->
 exists c, Permutation cs [a;b;c].
Proof.
  intros len_ ma mb ne. apply in_split in ma as [l [r ->]].
  pose proof (Permutation_sym (Permutation_middle l r a)) as first.
  pose proof (Permutation_in _ first mb) as second.
  destruct second as [e|seen]; [contradiction|].
  apply in_split in seen as [u [v e]]. rewrite e in first.
  pose proof (Permutation_trans first (perm_skip a (Permutation_sym (Permutation_middle u v b)))) as both.
  pose proof (Permutation_length both) as ll.
  destruct (u++v) as [|c [|x t]];cbn [length] in ll;try lia. now exists c.
Qed.

Definition trim c := if fst c<=?142 then c else (1,1).
Lemma keep c x y n : 17<n -> n<=142 -> failed [x;y;c] n -> failed [x;y;trim c] n.
Proof.
  intros big small_ [a [b [ma [mb diff_]]]].
  destruct (useful n a b big diff_) as [u [w ne]].
  assert (carry : forall i, In i [x;y;c] -> fst i<=n -> In i [x;y;trim c]).
  { intros i [<-|[<-|[<-|[]]]] l; cbn [In];auto.
    unfold trim. rewrite (proj2 (Nat.leb_le (fst c) 142) ltac:(lia)). auto. }
  exists a,b. auto.
Qed.

Lemma swap cs ts n : Permutation cs ts -> failed cs n -> failed ts n.
Proof.
  intros perm [a [b [ma [mb d]]]]. exists a,b.
  split;[eapply Permutation_in;eauto|]. split;[eapply Permutation_in;eauto|exact d].
Qed.

Theorem forced_law : ForcedLaw.
Proof.
  intros cs len_ ok [r38 [r47 r142]].
  destruct r38 as [a [b [ma [mb clash]]]].
  destruct (useful 38 a b ltac:(lia) clash) as [la [lb ne]].
  destruct (arrange cs a b len_ ma mb ne) as [c perm].
  assert (h1:In a early) by (apply filter_In; split; [apply known;[apply ok;assumption|lia]|now apply Nat.leb_le]).
  assert (h2:In b early) by (apply filter_In; split; [apply known;[apply ok;assumption|lia]|now apply Nat.leb_le]).
  assert (h3:In (trim c) menu).
  { unfold trim. destruct (Nat.leb_spec0 (fst c) 142);[|now left].
    apply known; [apply ok|assumption]. apply (Permutation_in c (Permutation_sym perm)). now right;right;left. }
  pose proof check3 as p. apply forallb_forall with (x:=a) in p; [|exact h1].
  apply forallb_forall with (x:=b) in p;[|exact h2].
  apply forallb_forall with (x:=trim c) in p;[|exact h3].
  assert (transfer:forall n, 17<n<=142 -> failed cs n -> rejects [a;b;trim c] n=true).
  { intros n bounds event. apply rejects_iff. apply keep; try lia. eapply swap;eauto. }
  assert (r:failed cs 38) by (exists a,b;auto).
  change ((if rejects [a;b;trim c] 38 && rejects [a;b;trim c] 47 && rejects [a;b;trim c] 142
           then has (19,18) [a;b;trim c] && has (37,36) [a;b;trim c] && has (67,66) [a;b;trim c]
           else true)=true) in p.
  pose proof (transfer 38 ltac:(lia) r) as r1.
  pose proof (transfer 47 ltac:(lia) r47) as r2.
  pose proof (transfer 142 ltac:(lia) r142) as r3.
  rewrite r1,r2,r3 in p. cbn [andb] in p.
  apply andb_true_iff in p as [both_ last_]. apply andb_true_iff in both_ as [first_ second_].
  apply has_yes in first_,second_,last_.
  assert (all:incl triple [a;b;trim c]).
  { intros x [<-|[<-|[<-|[]]]];assumption. }
  assert (eq:Permutation triple [a;b;trim c]).
  { apply NoDup_Permutation_bis; [|cbn;lia|exact all].
    unfold triple. repeat constructor; cbn [In];intuition congruence. }
  assert (same_:trim c=c).
  { pose proof (Permutation_in (trim c) (Permutation_sym eq) ltac:(now right;right;left)) as mem.
    unfold trim in *. destruct (fst c<=?142); [reflexivity|]. cbn [triple In] in mem. intuition congruence. }
  rewrite same_ in eq. exact (Permutation_trans perm (Permutation_sym eq)).
Qed.

Lemma all_good cs : forallb good cs=true -> checked cs.
Proof.
  intros h c m. apply checked_tick. rewrite forallb_forall in h. auto.
Qed.

Theorem works_law : WorksLaw.
Proof.
  split; [apply all_good;vm_compute;reflexivity|].
  repeat split;apply rejects_iff;vm_compute;reflexivity.
Qed.

Theorem missing_law : MissingLaw.
Proof.
  unfold MissingLaw,both,negP. repeat match goal with |- _ /\ _ => split end;
   first [apply all_good;vm_compute;reflexivity
         |apply rejects_iff;vm_compute;reflexivity
         |intro p; apply rejects_iff in p;vm_compute in p;discriminate].
Qed.
