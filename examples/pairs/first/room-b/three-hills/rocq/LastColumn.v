(* A finite number of lamps is not required. Each row sees its
   own coordinate with gain 2^a plus w(i) times the shared coordinate. *)
From Stdlib Require Import Arith List ZArith Lia.
Require Import PolynomialRows SplitRows TwoCounters.
Open Scope Z_scope.

Definition recovers {J:Type} (q a:nat) (p:Z) (w:J->Z) :=
   forall (l m:nat) (x y:J->nat),
   (bits q|p*(Z.of_nat l-Z.of_nat m)) ->
   (forall i,(bits q|bits a*(Z.of_nat (x i)-Z.of_nat (y i)) + w i*(Z.of_nat l-Z.of_nat m))) ->
   (l mod 2=m mod 2)%nat /\ forall i,(x i mod 2=y i mod 2)%nat.

Theorem price {J:Type} (index:J) (a c t:nat) (p:Z) (w:J->Z)
    (bottom:(bits c|p)) (deep:~(bits (S c)|p)) (le:(t<=a)%nat)
    (nonnegative:forall i,0<=w i) (common:forall i,(bits t|w i))
    (exact0:t=a \/ exists i,~(bits (S t)|w i)) q :
    recovers q a p w <-> (Nat.max a (c+(a-t))<q)%nat.
Proof.
  split.
  - intro full.
    assert (own:(a<q)%nat).
    { destruct (le_dec q a) as [low|];[|lia]. exfalso.
      pose proof (full 0%nat 0%nat (fun _=>1%nat) (fun _=>0%nat)) as tied.
      assert (e:(bits q|p*(Z.of_nat O-Z.of_nat O))) by
        (rewrite Z.sub_diag,Z.mul_0_r;apply Z.divide_0_r).
      specialize (tied e).
      assert (eq:forall i,(bits q|bits a*(Z.of_nat 1-Z.of_nat 0)+w i*(Z.of_nat O-Z.of_nat O))).
      { intro i;rewrite Z.sub_diag,Z.mul_0_r,Z.add_0_r. apply Z.divide_mul_l;apply raise_bits;assumption. }
      pose proof (proj2 (tied eq) index). discriminate. }
    destruct (le_dec q (c+(a-t))) as [small|];[|lia].
    exfalso.
    set (x:=fun i=>Z.to_nat (w i/bits t)).
    assert (prod:forall i,bits t*Z.of_nat (x i)=w i).
    { intro i;unfold x. rewrite Z2Nat.id by (apply Z.div_pos;[apply nonnegative|apply positive]).
      destruct (common i) as [z eq]. rewrite eq,Z.div_mul by apply nonzero. ring. }
    set (m:=Z.to_nat (bits (a-t))).
    assert (cast:Z.of_nat m=bits (a-t)) by (unfold m;rewrite Z2Nat.id;[reflexivity|pose proof (positive (a-t));lia]).
    assert (gone:(bits q|p*(Z.of_nat 0-Z.of_nat m))).
    { rewrite cast. apply (lower q _ _ small).
      destruct bottom as [z eq]. exists (-z);rewrite concat,eq;change (Z.of_nat 0) with 0;ring. }
    assert (same:forall i,(bits q|bits a*(Z.of_nat (x i)-Z.of_nat O)+w i*(Z.of_nat O-Z.of_nat m))).
    { intro i. rewrite cast. replace (bits a) with (bits t*bits (a-t)) by (rewrite <-concat;f_equal;lia).
      rewrite <-(prod i). change (Z.of_nat O) with 0.
      replace (bits t*bits (a-t)*(Z.of_nat (x i)-0)+bits t*Z.of_nat (x i)*(0-bits (a-t))) with 0 by ring.
      apply Z.divide_0_r. }
    destruct (full 0%nat m x (fun _=>O) gone same) as [lo hi].
    destruct exact0 as [eq|[i nz]].
    + subst t;unfold m in lo;rewrite Nat.sub_diag in lo. discriminate.
    + apply nz. specialize (hi i). apply (f_equal Z.of_nat) in hi.
      rewrite Nat2Z.inj_mod in hi.
      change (Z.of_nat (x i) mod 2=0) in hi.
      apply Z.mod_divide in hi;[|lia].
      rewrite <-(prod i),twice. destruct hi as [z eq]. exists z;rewrite eq;ring.
  - intros large l m x y last rows.
    destruct (far _ _ deep) as [nz lim].
    set (d:=S (a-t)).
    assert (ok:(bits d|Z.of_nat l-Z.of_nat m)).
    { apply (strip p _ d q nz);[unfold d;lia|exact last]. }
    split.
    + apply parity. exact (lower 1 d _ ltac:(unfold d;lia) ok).
    + intro i. apply parity. specialize (rows i).
      assert (extra:(bits (S a)|w i*(Z.of_nat l-Z.of_nat m))).
      { replace (S a) with (t+d)%nat by (unfold d;lia). rewrite concat.
        destruct (common i) as [b eb]. destruct ok as [r er]. exists (b*r);rewrite eb,er;ring. }
      apply (lower (S a) q _ ltac:(lia)) in rows.
      pose proof (Z.divide_sub_r _ _ _ rows extra) as diff.
      rewrite Z.add_simpl_r,twice in diff. destruct diff as [r er].
      exists r. apply (proj1 (Z.mul_cancel_l _ _ (bits a) (nonzero _))).
      rewrite er;ring.
Qed.
Import ListNotations.
Definition index n := {i:nat | (i<n)%nat}.
Definition readVec (xs:list Z) : index (length xs) -> Z :=
  fun i=>nth (proj1_sig i) xs 0.
Definition start (n:nat) (h:(0<n)%nat) : index n := exist _ O h.

Lemma profile (xs:list Z) t
    (ok:forallb (fun z=>andb (0<=?z) (z mod bits t =? 0)) xs=true) :
    (forall i,0<=readVec xs i) /\ forall i,(bits t|readVec xs i).
Proof.
  rewrite forallb_forall in ok.
  assert (one:forall i,0<=readVec xs i /\ (bits t|readVec xs i)).
  { intro i. specialize (ok (readVec xs i) (nth_In _ _ (proj2_sig i))).
    rewrite Bool.andb_true_iff,Z.leb_le,Z.eqb_eq,Z.mod_divide in ok by apply nonzero. exact ok. }
  split;intro i;apply one.
Qed.

Definition eightA : list Z := [4263539441960;4954914488320;4783181135872;5325820592128;6333105242112;4719084306432;6041558319104;6131367936000;6148320002048;2720496418814;8127491801088].
Theorem eightA_price q :
   recovers q 2 7796796555264 (readVec eightA) <-> (19<=q)%nat.
Proof.
  destruct (profile eightA 1 ltac:(vm_compute;reflexivity)) as [pos multiple].
  apply (price (start 11%nat ltac:(lia)) 2 17 1 7796796555264 (readVec eightA)).
  - rewrite <-Z.mod_divide by apply nonzero. vm_compute;reflexivity.
  - rewrite <-Z.mod_divide by apply nonzero. vm_compute;discriminate.
  - lia.
  - exact pos.
  - exact multiple.
  - right;exists (exist (fun z:nat=>(z<11)%nat) 9%nat ltac:(cbv beta;lia)).
    rewrite <-Z.mod_divide by apply nonzero;vm_compute;discriminate.
Qed.

Definition eightB : list Z := [4973601554656;5408026198016;5002491854852;5620182089728;6622245879808;4921534971908;6696093089788;6450297569280;6395406974978;2872301125629;8334278328320].
Theorem eightB_price q :
   recovers q 2 8396347670528 (readVec eightB) <-> (20<=q)%nat.
Proof.
  destruct (profile eightB 0 ltac:(vm_compute;reflexivity)) as [pos multiple].
  apply (price (start 11%nat ltac:(lia)) 2 17 0 8396347670528 (readVec eightB)).
  - rewrite <-Z.mod_divide by apply nonzero. vm_compute;reflexivity.
  - rewrite <-Z.mod_divide by apply nonzero. vm_compute;discriminate.
  - lia.
  - exact pos.
  - exact multiple.
  - right;exists (exist (fun z:nat=>(z<11)%nat) 9%nat ltac:(cbv beta;lia)).
    rewrite <-Z.mod_divide by apply nonzero;vm_compute;discriminate.
Qed.

Definition eightC : list Z := [4444551970900;4540240429056;5220492902408;5190135906304;6133138653184;4356579000324;5761437532152;6600598355968;6117371281412;2964878065660;8216919605252].
Theorem eightC_price q :
   recovers q 2 7687117602816 (readVec eightC) <-> (18<=q)%nat.
Proof.
  destruct (profile eightC 2 ltac:(vm_compute;reflexivity)) as [pos multiple].
  apply (price (start 11%nat ltac:(lia)) 2 17 2 7687117602816 (readVec eightC)).
  - rewrite <-Z.mod_divide by apply nonzero. vm_compute;reflexivity.
  - rewrite <-Z.mod_divide by apply nonzero. vm_compute;discriminate.
  - lia.
  - exact pos.
  - exact multiple.
  - left;reflexivity.
Qed.

Definition ten : list Z := [3875700836;6394445824;5421105152;5580554241;3455188992;4372922368;3286466560;5226463232;3309436927;4801691648;5782863872;6746374144;6830129152;3261038591].
Theorem ten_price q :
   recovers q 0 5653970944 (readVec ten) <-> (15<=q)%nat.
Proof.
  destruct (profile ten 0 ltac:(vm_compute;reflexivity)) as [pos multiple].
  apply (price (start 14%nat ltac:(lia)) 0 14 0 5653970944 (readVec ten)).
  - rewrite <-Z.mod_divide by apply nonzero. vm_compute;reflexivity.
  - rewrite <-Z.mod_divide by apply nonzero. vm_compute;discriminate.
  - lia.
  - exact pos.
  - exact multiple.
  - left;reflexivity.
Qed.

Definition twelve : list Z := [11469505167898;7160820400128;3942774210559;6882966634497;7841946009600;4435802587135;7619538321408;4318155505664;9767739195392;5253658836992;7372758581248;8451918921728;9824671629311;5045846802432;7348792852481;6634340351999;7890346704897].
Theorem twelve_price q :
   recovers q 0 4924998418432 (readVec twelve) <-> (20<=q)%nat.
Proof.
  destruct (profile twelve 0 ltac:(vm_compute;reflexivity)) as [pos multiple].
  apply (price (start 17%nat ltac:(lia)) 0 19 0 4924998418432 (readVec twelve)).
  - rewrite <-Z.mod_divide by apply nonzero. vm_compute;reflexivity.
  - rewrite <-Z.mod_divide by apply nonzero. vm_compute;discriminate.
  - lia.
  - exact pos.
  - exact multiple.
  - left;reflexivity.
Qed.

Definition fourteen : list Z := [2365676861791050;2849822973362176;2371211094917120;3133768479014912;2848819981058046;3304467080413184;2934907999354878;1827636183564288;2797944667373570;3049084277489664;2185983487377406;2572529986174974;3543870897913856;3209707422482432;2426666387243008;1901313478623232;2780919949688830;2533530886209536;2869789605232640].
Theorem fourteen_price q :
   recovers q 1 3384990196826112 (readVec fourteen) <-> (23<=q)%nat.
Proof.
  destruct (profile fourteen 1 ltac:(vm_compute;reflexivity)) as [pos multiple].
  apply (price (start 19%nat ltac:(lia)) 1 22 1 3384990196826112 (readVec fourteen)).
  - rewrite <-Z.mod_divide by apply nonzero. vm_compute;reflexivity.
  - rewrite <-Z.mod_divide by apply nonzero. vm_compute;discriminate.
  - lia.
  - exact pos.
  - exact multiple.
  - left;reflexivity.
Qed.

Definition altered : list Z := [2365676861791051;2849822973362176;2371211094917120;3133768479014912;2848819981058046;3304467080413184;2934907999354878;1827636183564288;2797944667373570;3049084277489664;2185983487377406;2572529986174974;3543870897913856;3209707422482432;2426666387243008;1901313478623232;2780919949688830;2533530886209536;2869789605232640].
Theorem altered_price q :
   recovers q 1 3384990196826112 (readVec altered) <-> (24<=q)%nat.
Proof.
  destruct (profile altered 0 ltac:(vm_compute;reflexivity)) as [pos multiple].
  apply (price (start 19%nat ltac:(lia)) 1 22 0 3384990196826112 (readVec altered)).
  - rewrite <-Z.mod_divide by apply nonzero. vm_compute;reflexivity.
  - rewrite <-Z.mod_divide by apply nonzero. vm_compute;discriminate.
  - lia.
  - exact pos.
  - exact multiple.
  - right;exists (exist (fun z:nat=>(z<19)%nat) 0%nat ltac:(cbv beta;lia)).
    rewrite <-Z.mod_divide by apply nonzero;vm_compute;discriminate.
Qed.
