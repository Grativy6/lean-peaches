From Stdlib Require Import Arith List Lia Bool.
Require Import FirstOffer Turns Reach Offers Listener Pulse.
Import ListNotations.
Fixpoint continues n h l:Prop:=match l with
 | []=>True
 | z::t=>z<n /\ live true h z /\ continues n(z::h)t end.
Definition legal n (s:Episode):=fst s<n /\ continues n [fst s] (snd s).
Definition permitted n (S:Plan):=forall e,In e S->legal n e.
Fixpoint opened x y l:list Edge:=match l with
 | []=>[]
 | z::t=>if z=?y then opened x y t else
    if z=?x then opened y z t else (y,z)::opened y z t end.
Definition openedBy (s:Episode):=opened(fst s)(fst s)(snd s).
Definition bank (s:Plan):=flat_map openedBy s.
Definition size (s:Episode):=length(snd s)+1.
Fixpoint total (s:Plan):nat:=match s with []=>0|x::t=>size x+total t end.

Lemma readable n h l (go:continues n h l):valid n l.
Proof.
 revert h go. induction l as [|z l ih];intros h go;[intros x bad;contradiction|].
 apply TwoTurns.valid_cons;[exact(proj1 go)|exact(ih _ (proj2(proj2 go)))].
Qed.
Theorem available n S (ok:permitted n S):ready n S.
Proof.
 intros e u. destruct(ok _ u)as [a b]. split;[exact a|exact(readable _ _ _ b)].
Qed.
Lemma fresh n h x y z (v:valid n h)(a:lawful true 2 h)
 (hx:x<n)(hy:y<n)(slotNow:after(listener n keepAll)h=slot n x y)
 (hz:z<n)(go:live true h z)(zx:z<>x)(zy:z<>y):~In z h.
Proof.
 assert(exactness:Offers.correct n true(listener n keepAll)).
 { apply correctListener. intros _ i j hi hj ne. reflexivity. }
 apply(proj1(exactness h v a z hz go)). rewrite slotNow,(table _ _ _ hx hy). auto.
Qed.

Theorem newNames n h x y l (v:valid n h)(a:lawful true 2 h)
 (hx:x<n)(hy:y<n)(slotNow:after(listener n keepAll)h=slot n x y)
 (go:continues n h l):
 let heads:=map snd(opened x y l)in
 NoDup heads /\ valid n heads /\ forall z,In z heads->~In z h.
Proof.
 revert h x y v a hx hy slotNow go. induction l as [|z l ih];intros h x y v a hx hy slotNow go.
 - cbn. split;[constructor|]. split;intros i bad;contradiction.
 - destruct go as [hz [allowed next]].
   pose proof(TwoTurns.valid_cons _ _ _ hz v)as vz.
   assert(az:lawful true 2(z::h))by(split;assumption).
   assert(trans:after(listener n keepAll)(z::h)=if z=?y then slot n x y else slot n y z).
   { cbn [after]. rewrite slotNow,(turn _ _ _ hx hy). unfold keepAll. now rewrite andb_true_r. }
   cbn [opened]. destruct(Nat.eqb_spec z y)as [->|eq].
   + destruct(ih _ _ _ vz az hx hy trans next)as [nd [fit no]].
     split;[exact nd|]. split;[assumption|intros i t m;apply(no _ t);now right].
   + destruct(ih _ _ _ vz az hy hz trans next)as [nd [fit no]].
     destruct(Nat.eqb_spec z x)as [->|back].
     * split;[exact nd|]. split;[assumption|intros i t m;apply(no _ t);now right].
     * cbn [map snd]. split.
       -- constructor;[intro mem;apply(no _ mem);now left|exact nd].
       -- split;[now apply TwoTurns.valid_cons|]. intros i [<-|mem].
          ++ exact(fresh _ _ _ _ _ v a hx hy slotNow hz allowed back eq).
          ++ intro bad. apply(no _ mem). now right.
Qed.
Theorem perRun n s (ok:legal n s):length(openedBy s)<=n-1.
Proof.
 destruct s as [x t]. destruct ok as [hx go]. cbn in hx,go.
 destruct(newNames n [x] x x t (head_valid _ _ hx)(head_safe true x)hx hx eq_refl go)
   as [nd [fit no]].
 assert(unique:NoDup(x::map snd(opened x x t))).
 { constructor;[intro mem;apply(no x mem);now left|exact nd]. }
 assert(labels:incl(x::map snd(opened x x t))(seq 0 n)).
 { intros i mem. apply in_seq. pose proof(TwoTurns.valid_cons _ _ _ hx fit i mem). lia. }
 pose proof(NoDup_incl_length unique labels)as le.
 rewrite length_seq in le. cbn [length]in le. rewrite length_map in le.
 unfold openedBy. cbn [fst snd]. clear -le. rewrite Nat.sub_1_r. now apply Nat.lt_le_pred.
Qed.
Theorem distinctCost n S (ok:permitted n S):
 length(bank S)<=length S*(n-1).
Proof.
 unfold bank. induction S as [|s S ih];[cbn;lia|].
 pose proof(perRun n s(ok s (or_introl eq_refl)))as a.
 specialize(ih ltac:(intros e he;apply ok;right;assumption)).
 cbn [flat_map length]. rewrite length_app. nia.
Qed.

Theorem spend x y hot l:
 length(opened x y l)+2*length(taps x y hot l)<=length l+(if hot then 1 else 0).
Proof.
 revert x y hot. induction l as [|z l ih];intros x y hot;[cbn;lia|].
 pose proof(ih x y true)as a. pose proof(ih y z false)as b. cbn [andb]in a,b.
 cbn [taps opened length]. destruct(z=?y);[destruct hot;lia|].
 destruct(z=?x),hot;cbn [andb length];lia.
Qed.
Theorem invoice S:length S+length(bank S)+2*length(allTests S)<=total S.
Proof.
 unfold bank,allTests. induction S as [|s S ih];[reflexivity|].
 pose proof(spend (fst s)(fst s)false(snd s))as a.
 cbn [andb] in a. cbn [flat_map length total]. rewrite !length_app. unfold openedBy,tested,size in *. lia.
Qed.
