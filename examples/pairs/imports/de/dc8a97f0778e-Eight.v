From Stdlib Require Import Arith Bool Lia List PeanoNat.
Require Import Counted CountSteps CountPrice Robust.

Definition marker e := 2*2^e+8.
Lemma marker_fits e : 3<=e -> marker e<=top e.
Proof.
 intro h. pose proof (Nat.pow_le_mono_r 2 3 e ltac:(lia) h) as a.
 change (8<=2^e) in a. unfold marker,top. lia.
Qed.

Lemma leading e n t : e<n -> t<2^e -> ones n (2^e+t)=ones n t+1.
Proof.
 revert n t. induction e as [|e ih]; intros n t h bound.
 - change (t<1) in bound. replace t with 0 by lia.
   rewrite Nat.add_0_r, power,nil by lia. auto.
 - destruct n as [|n];[lia|]. rewrite Nat.pow_succ_r' in bound |- *.
   parts t 2. assert (rec:ones n (2^e+t/2)=ones n (t/2)+1) by (apply ih;lia).
   change ((2*2^e+t) mod 2+ones n ((2*2^e+t)/2)=t mod 2+ones n (t/2)+1).
   parts (2*2^e+t) 2. replace ((2*2^e+t)/2) with (2^e+t/2) by lia. lia.
Qed.

Lemma marker_works e : 3<=e -> triple e (marker e) 2 4 3.
Proof.
 intro h. pose proof (Nat.pow_le_mono_r 2 3 e ltac:(lia) h) as a.
 change (8<=2^e) in a.
 assert (high:forall v,v<=8->ones (e+2) (2*2^e+v)=ones (e+2) v+1).
 { intros v l. rewrite <- Nat.pow_succ_r'. apply leading; [lia|rewrite Nat.pow_succ_r';lia]. }
 unfold triple,marker. split; [exists (2*2^e+8)|split;[exists (2*2^e+7)|exists (2*2^e+6)]];
   split;try lia;split.
 - unfold mass. parts (2*2^e+8) 2. parts ((2*2^e+8)/2) 2.
   destruct (four_divides e ltac:(lia)). parts (2^e) 4. lia.
 - rewrite high by lia. replace 8 with (2^3) by reflexivity. rewrite power by lia. auto.
 - unfold mass. destruct (Nat.ltb_spec0 (2*2^e+7) (2^e));[lia|].
   destruct (Nat.ltb_spec0 (2*2^e+7) (3*2^e));lia.
 - rewrite high by lia. replace 7 with (2^3-1) by reflexivity. rewrite before by lia. auto.
 - unfold mass. destruct (Nat.ltb_spec0 (2*2^e+6) (2*2^e));lia.
 - rewrite high by lia. replace (e+2) with (S (e+1)) by lia.
   replace 6 with (2*(2^2-1)) by reflexivity. rewrite even,before by lia. auto.
Qed.

Definition splitCount q a b c := a mod q<>b mod q /\ a mod q<>c mod q /\ b mod q<>c mod q.
Definition commonMod e q :=
  exists t,t<=top e /\ exists a b c,triple e t a b c /\ splitCount q a b c.
Lemma minimal e q : 3<=e -> 0<q -> (commonMod e q <-> 3<=q).
Proof.
 intros h p. split.
 - intros [t [_ [a [b [c [_ s]]]]]]. unfold splitCount in s.
   pose proof (Nat.mod_upper_bound a q ltac:(lia)).
   pose proof (Nat.mod_upper_bound b q ltac:(lia)).
   pose proof (Nat.mod_upper_bound c q ltac:(lia)). lia.
 - intro room. exists (marker e). split; [apply marker_fits;assumption|].
   exists 2,4,3. split; [apply marker_works;assumption|].
   unfold splitCount. destruct (lt_dec 4 q) as [b|b].
   + rewrite !Nat.mod_small by lia. lia.
   + assert (q=3 \/ q=4) as [u|u] by lia; subst q; vm_compute; intuition discriminate.
Qed.
Lemma pivot_binary e : (e+1) mod 2<>1 mod 2 <-> e mod 2=1.
Proof. parts (e+1) 2. parts e 2. change ((e+1) mod 2<>1 <-> e mod 2=1). lia. Qed.

Definition samePrimes e i j := forall p,prime p -> (available e i p <-> available e j p).
Definition sole e i t code := forall z,z<4*2^e -> (mass (2^e) i z=t <-> z=code).
Lemma same_three : samePrimes 3 A B.
Proof.
 intros p [h g]. rewrite !actual. unfold CutMenus.sees,CutMenus.out.
 assert (a:p<>8) by (intro e;subst p;apply (g 2 ltac:(lia) ltac:(lia));reflexivity).
 assert (b:p<>25) by (intro e;subst p;apply (g 5 ltac:(lia) ltac:(lia));reflexivity).
 assert (c:p<>32) by (intro e;subst p;apply (g 2 ltac:(lia) ltac:(lia));reflexivity).
 unfold CutMenus.lo,CutMenus.hi. change (p<=33 /\ p<>1 /\ p<>32 /\ (CutMenus.indexOf 8 A p<0 \/ 0<=CutMenus.indexOf 8 A p) <->
   p<=33 /\ p<>8 /\ p<>25 /\ (CutMenus.indexOf 8 B p<0 \/ 0<=CutMenus.indexOf 8 B p)).
 lia.
Qed.
Lemma seventeen : samePrimes 3 A B /\ sole 3 A 17 15 /\ sole 3 B 17 16 /\
  ~available 3 C 17.
Proof.
 split;[apply same_three|]. split.
 - intros z h. change (z<32) in h. unfold mass. parts z 2. parts (z/2) 2. lia.
 - split.
   + intros z h. change (mass 8 B z=17 <-> z=16).
     unfold mass. destruct (Nat.ltb_spec0 z 8); [lia|]. destruct (Nat.ltb_spec0 z (3*8));lia.
   + intros p. apply actual in p. destruct p as [_ [_ [ne _]]]. apply ne. reflexivity.
Qed.
