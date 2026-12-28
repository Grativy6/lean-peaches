From Stdlib Require Import List Arith PeanoNat Bool ZArith Lia.
Require LastCrate.

Definition eqN (a b : nat) := a = b.
Definition leN (a b : nat) := a <= b.
Definition iffP (a b : Prop) := a <-> b.
Definition both (a b : Prop) := a /\ b.
Definition allN (f : nat -> Prop) := forall i, f i.
Definition plusN (a b : nat) := a+b.
Definition nextN (a : nat) := S a.
(* Index zero is a dummy. Index k+1 stores the count at k swaps.
   Integers make the finite differences signed. *)
Fixpoint row (n k:nat) : Z :=
 match n,k with
 | _,O=>0%Z | O,S _=>1%Z
 | S m,S j=>(row m (S j)+row m j)%Z
 end.
Definition pow (b:nat) := 2^b.
Definition residue (n p:nat) := n mod p.
Definition snap b n := Z.to_nat (row n 17 mod Z.of_nat (pow b)).
Definition future b n t := snap b (n+t).
Definition agrees b n m := forall t, future b n t = future b m t.
Definition alone b bits :=
 exists (save:nat->nat) (read:nat->nat->nat),
 (forall n,save n<pow bits) /\ forall n t,read (save n) t=future b n t.
Definition withCount b bits :=
 exists (save:nat->nat) (read:nat->nat->nat->nat),
 (forall n,save n<pow bits) /\ forall n t,read (snap b n) (save n) t=future b n t.

Definition CostLaw : Prop :=
allN (fun b => allN (fun k =>
  both (iffP (alone (nextN b) k) (leN (plusN 4 (nextN b)) k))
       (iffP (withCount (nextN b) k) (leN 4 k))))
.

Definition PeriodLaw : Prop :=
allN (fun b => allN (fun n => allN (fun m =>
  iffP (agrees (nextN b) n m)
       (eqN (residue n (pow (plusN 4 (nextN b)))) (residue m (pow (plusN 4 (nextN b))))))))
.

Definition EmptyLaw : Prop :=
both (alone 0 0) (withCount 0 0)
.

Definition span b := 16*pow b.
Definition unit b := Z.of_nat (pow b).
Lemma power b : 0<pow b.
Proof. unfold pow. pose proof (Nat.pow_nonzero 2 b ltac:(lia));lia. Qed.
Lemma doubles b : span (S b)=span b+span b.
Proof. unfold span,pow. rewrite Nat.pow_succ_r'. ring. Qed.
Lemma unit_step b : unit (S b)=(2*unit b)%Z.
Proof. unfold unit,pow. rewrite Nat.pow_succ_r',Nat2Z.inj_mul. reflexivity. Qed.
Lemma period_size b : pow (4+b)=span b.
Proof. unfold pow,span,pow. now rewrite Nat.pow_add_r. Qed.

Definition vector := nat->nat->Z.
Definition linear (f:vector) :=
 (forall n, f n O=0%Z) /\
 forall n k,k<17 -> f (S n) (S k)=(f n (S k)+f n k)%Z.
Definition multiples (f:vector) (u:Z) :=
 forall n k,k<=17 -> exists q:Z,f n k=(q*u)%Z.

(* Repeatedly double the forward step. Two copies of the intermediate
   column disappear modulo twice the common factor. *)
Lemma hop f u : linear f -> multiples f u ->
 forall j n k,k<=17 -> exists q:Z,
   (f (n+pow j)%nat k - f n k - f n (k-pow j)%nat = q * (2*u))%Z.
Proof.
  intros [base add] div. induction j; intros n k l.
  - exists 0%Z. replace (n+pow 0) with (S n) by (unfold pow;cbn;lia).
    replace (pow 0) with 1 by reflexivity.
    destruct k; [rewrite !base;reflexivity || ring|].
    replace (S k-1) with k by lia. rewrite add by lia. ring.
  - destruct (IHj n k l) as [a p].
    destruct (IHj (n+pow j) k l) as [b t].
    destruct (IHj n (k-pow j) ltac:(lia)) as [c s].
    destruct (div n (k-pow j) ltac:(lia)) as [d e].
    exists (a+b+c+d)%Z.
    assert (times:pow (S j)=pow j+pow j) by (unfold pow;rewrite Nat.pow_succ_r';lia).
    replace (n+pow (S j)) with (n+pow j+pow j) by lia.
    replace (k-pow (S j)) with (k-pow j-pow j) by lia. nia.
Qed.

Lemma row0 n : row n O=0%Z.
Proof. destruct n;reflexivity. Qed.
Lemma row1 n : row n 1=1%Z.
Proof.
  induction n; [reflexivity|]. change (row n 1%nat + row n O=1)%Z.
  rewrite row0, IHn. reflexivity.
Qed.
Lemma rowLin : linear row.
Proof. split; [apply row0|intros;reflexivity]. Qed.

Definition spike b k := if Nat.eqb k 17 then unit b else 0%Z.
Definition delta b : vector := fun n k =>
 (row (n+span b)%nat k-row n k-spike b k)%Z.
Lemma deltaLin b : linear (delta b).
Proof.
  split.
  - intro n. unfold delta. rewrite !row0. reflexivity.
  - intros n k l. unfold delta.
    replace (S n+span b) with (S (n+span b)) by lia.
    rewrite !(proj2 rowLin _ k l). unfold spike.
    assert (ne:k<>17) by lia. rewrite (proj2 (Nat.eqb_neq k 17) ne). ring.
Qed.

Lemma deltaInit : multiples (delta 0) (unit 1).
Proof.
  intros n k l.
  destruct (hop row 1%Z rowLin ltac:(intros i a _;exists (row i a);ring) 4 n k l) as [q h].
  exists q. unfold delta, spike. replace (span 0) with (pow 4) by reflexivity.
  change (row (n+pow 4)%nat k - row n k - row n (k-16)%nat=q*(2*1))%Z in h.
  destruct (Nat.eqb_spec k 17) as [->|ne].
  - replace (17-16)%nat with 1%nat in h by reflexivity.
    rewrite row1 in h. exact h.
  - replace (k-16) with 0 in h by lia. rewrite row0 in h. exact h.
Qed.

Lemma delta_low b n k : k<=1 -> delta b n k=0%Z.
Proof.
  intro l. unfold delta. destruct k as [|[|k]]; [rewrite !row0|rewrite !row1|lia]; reflexivity.
Qed.
Lemma all_delta b : multiples (delta b) (unit (S b)).
Proof.
  induction b; [exact deltaInit|]. intros n k l.
  destruct (hop _ _ (deltaLin b) IHb (4+b) n k l) as [q h].
  rewrite period_size in h.
  assert (low:k-span b<=1) by (unfold span;pose proof (power b);lia).
  rewrite (delta_low b n _ low) in h.
  destruct (IHb n k l) as [p e]. exists (p+q)%Z.
  assert (twice:spike (S b) k=(2*spike b k)%Z).
  { unfold spike. destruct (k=?17); [apply unit_step|ring]. }
  unfold delta in *. rewrite twice, doubles, Nat.add_assoc, (unit_step (S b)). nia.
Qed.
Lemma pulse b n : exists z:Z,
 (row (n+span b)%nat 17%nat - row n 17%nat = (2*z+1)*unit b)%Z.
Proof.
  destruct (all_delta b n 17 ltac:(lia)) as [z h].
  unfold delta, spike in h. rewrite Nat.eqb_refl,unit_step in h. exists z. nia.
Qed.

Lemma positive b : (0<unit b)%Z.
Proof. unfold unit. pose proof (power b);lia. Qed.
Lemma value b n : snap b n < pow b.
Proof.
  unfold snap. pose proof (Z.mod_pos_bound (row n 17) _ (positive b)). unfold unit in *. lia.
Qed.

Lemma compare_read b x y : snap b x = snap b y <->
 exists q:Z,(row x 17%nat-row y 17%nat=q*unit b)%Z.
Proof.
  unfold snap. fold (unit b).
  pose proof (positive b) as pos. split.
  - intro e.
    pose proof (Z.mod_pos_bound (row x 17) _ pos).
    pose proof (Z.mod_pos_bound (row y 17) _ pos).
    pose proof (Z.div_mod (row x 17) (unit b) ltac:(lia)).
    pose proof (Z.div_mod (row y 17) (unit b) ltac:(lia)).
    exists (row x 17%nat / unit b-row y 17%nat / unit b)%Z. nia.
  - intros [q eq]. replace (row x 17) with (row y 17%nat+q*unit b)%Z by lia.
    rewrite Z.mod_add by lia. reflexivity.
Qed.

Lemma period b n : snap b (n+span b) = snap b n.
Proof. apply compare_read. destruct (pulse b n) as [q h]. now exists (2*q+1)%Z. Qed.
Lemma flip b n : snap (S b) (n+span b) <> snap (S b) n.
Proof.
  intro eq. apply compare_read in eq as [p eq]. rewrite unit_step in eq.
  destruct (pulse b n) as [q h]. pose proof (positive b).
  assert ((2*q+1=2*p)%Z) by (apply (Z.mul_reg_r _ _ (unit b));nia).
  lia.
Qed.

Lemma zero_mod b : span b<>0.
Proof. unfold span. pose proof (power b); lia. Qed.
Lemma repeat_period b a m :
 snap b (a+m*span b)=snap b a.
Proof. induction m; [now rewrite Nat.mul_0_l,Nat.add_0_r |].
  rewrite Nat.mul_succ_l,Nat.add_assoc,period. assumption.
Qed.
Lemma normal b a : snap b (a mod span b)=snap b a.
Proof.
  rewrite <- (repeat_period b (a mod span b) (a/span b)).
  f_equal. pose proof (Nat.div_mod a _ (zero_mod b)). nia.
Qed.
Lemma forward b x y : x mod span b = y mod span b -> agrees b x y.
Proof.
  intros eq t. unfold future. rewrite <-normal, <- (normal b (y+t)).
  rewrite (Nat.Div0.add_mod x t), (Nat.Div0.add_mod y t). now rewrite eq.
Qed.

Lemma halfway b d : (d+d) mod span (S b) = 0 ->
 d mod span (S b) = 0 \/ d mod span (S b) = span b.
Proof.
  rewrite Nat.Div0.add_mod, doubles.
  pose proof (Nat.mod_upper_bound d _ (zero_mod (S b))) as hi. rewrite doubles in hi.
  set (r:=d mod (span b+span b)) in *. intro eq.
  destruct (Nat.lt_ge_cases r (span b)).
  - rewrite Nat.mod_small in eq by lia. left;lia.
  - right. assert (red:(r+r) mod (span b+span b)=r+r-(span b+span b)).
    { symmetry. apply (Nat.mod_unique _ _ 1);lia. }
    lia.
Qed.

Definition stationary n b d :=
 forall t, n<=t -> snap (S b) (t+d) = snap (S b) t.
Lemma undo_double n b d : stationary n b d -> (d+d) mod span (S b)=0 ->
 d mod span (S b)=0.
Proof.
  intros eq both_. destruct (halfway _ _ both_) as [ok|odd]; [assumption|].
  exfalso. apply (flip b n).
  assert (e:snap (S b) (n+span b)=snap (S b) (n+d)).
  { rewrite <-(normal _ (n+span b)), <-(normal _ (n+d)).
    f_equal. rewrite (Nat.Div0.add_mod n d),odd,(Nat.Div0.add_mod n (span b)).
    rewrite (Nat.mod_small (span b) (span (S b))) by (rewrite doubles;pose proof (zero_mod b);lia).
    reflexivity. }
  rewrite e. now apply eq.
Qed.

Lemma least n b d : stationary n b d -> d mod span (S b)=0.
Proof.
  assert (strip:forall k d, stationary n b d ->
       (pow k*d) mod span (S b)=0 -> d mod span (S b)=0).
  { induction k; intros a stable e.
    - unfold pow in e. rewrite Nat.pow_0_r, Nat.mul_1_l in e. assumption.
    - apply (undo_double n _ _ stable). apply IHk.
      + intros t lo. rewrite Nat.add_assoc,stable,stable;auto;lia.
      + unfold pow in *. rewrite Nat.pow_succ_r' in e.
        replace (2^k*(a+a)) with (2*2^k*a) by ring. exact e. }
  intro eq. apply (strip (4+S b) _ eq). rewrite period_size,Nat.mul_comm. apply Nat.Div0.mod_mul.
Qed.

Lemma after n y b : n<=y -> agrees (S b) n y ->
 n mod span (S b) = y mod span (S b).
Proof.
  intros le match_. assert (p:stationary n b (y-n)).
  { intros t l. specialize (match_ (t-n)). unfold future in match_.
    replace (n+(t-n)) with t in match_ by lia.
    replace (t+(y-n)) with (y+(t-n)) by lia. symmetry. assumption. }
  pose proof (least _ _ _ p) as e.
  replace y with (n+(y-n)) at 1 by lia.
  now rewrite (Nat.Div0.add_mod n (y-n)),e,Nat.add_0_r,Nat.Div0.mod_mod.
Qed.

Theorem period_law : PeriodLaw.
Proof.
  intros b n m. unfold nextN,iffP,eqN,residue,plusN. rewrite period_size.
  split; [|apply forward]. intro e.
  destruct (Nat.le_ge_cases n m); [now apply after|].
  symmetry. apply after; [assumption|intro t;symmetry;apply e].
Qed.

Lemma half_index b n :
 n mod span (S b)=n mod span b \/ n mod span (S b)=n mod span b+span b.
Proof.
  pose proof (Nat.div_mod n _ (zero_mod (S b))) as dec.
  pose proof (Nat.mod_upper_bound n _ (zero_mod (S b))) as hi.
  rewrite doubles in *. set (r:=n mod (span b+span b)) in *.
  destruct (Nat.lt_ge_cases r (span b)).
  - left. apply (Nat.mod_unique _ _ (2*(n/(span b+span b))));nia.
  - right. assert (e:r-span b=n mod span b).
    { apply (Nat.mod_unique _ _ (2*(n/(span b+span b))+1));nia. }
    lia.
Qed.

Lemma public_index b n m :
 n mod 16=m mod 16 -> snap b n=snap b m -> n mod span b=m mod span b.
Proof.
  intro lo. induction b; [intros;exact lo|]. intro eq.
  assert (reduced : snap b n=snap b m).
  { apply compare_read in eq as [q e]. apply compare_read.
    exists (2*q)%Z. rewrite unit_step in e. nia. }
  specialize (IHb reduced).
  rewrite <-(normal _ n), <-(normal _ m) in eq.
  destruct (half_index b n) as [a|a], (half_index b m) as [c|c];
    rewrite a,c,IHb in eq |- *; try reflexivity.
  - exfalso. exact (flip b (m mod span b) (eq_sym eq)).
  - exfalso. exact (flip b (m mod span b) eq).
Qed.

Lemma capacity b t (tag:nat->nat) :
 (forall n,tag n<t) ->
 (forall n m,tag n=tag m -> agrees (S b) n m) ->
 span (S b) <= t.
Proof.
  intros safe works. apply (LastCrate.fit_count _ _ tag).
  - intros. auto.
  - intros i j l h e. pose proof (proj1 (period_law b i j) (works i j e)) as r.
    unfold eqN,residue,plusN,nextN in r. rewrite period_size in r.
    now rewrite !Nat.mod_small in r by lia.
Qed.
Definition candidate b public priv i := (snap b i =? public) && (i mod 16 =? priv).
Definition restore b public priv :=
 match find (candidate b public priv) (seq 0 (span b)) with
 | Some i=>i | None=>0
 end.

Lemma restores b n :
 agrees b (restore b (snap b n) (n mod 16)) n.
Proof.
  unfold restore. apply forward.
  destruct (find (candidate b (snap b n) (n mod 16)) (seq 0 (span b))) eqn:r.
  - apply find_some in r as [_ test]. unfold candidate in test.
    apply Bool.andb_true_iff in test as [hi lo]. apply Nat.eqb_eq in lo,hi.
    now apply public_index.
  - pose proof (Nat.mod_upper_bound n _ (zero_mod b)).
    assert (inside : In (n mod span b) (seq 0 (span b))) by (apply in_seq;lia).
    pose proof (find_none _ _ r _ inside) as bad.
    assert (m : (n mod span b) mod 16=n mod 16).
    { pose proof (Nat.div_mod n _ (zero_mod b)) as e.
      set (z:=n mod span b) in *. replace n with (z+(pow b*(n/span b))*16) at 1
        by (unfold span in *;nia). rewrite Nat.Div0.mod_add. reflexivity. }
    unfold candidate in bad. rewrite normal,m,!Nat.eqb_refl in bad. discriminate.
Qed.

Theorem cost_law : CostLaw.
Proof.
  intros b k. unfold both,iffP,nextN,leN,plusN.
  split; split.
  - intros [save [read [safe ok]]].
    apply (proj2 (Nat.pow_le_mono_r_iff 2 _ _ ltac:(lia))).
    change (pow (4+S b) <=pow k). rewrite period_size.
    apply (capacity b _ save safe). intros n m eq t.
    rewrite <- !ok,eq. reflexivity.
  - intro price. exists (fun n=>n mod span (S b)), (fun i=>future (S b) i).
    split.
    + intro n. apply Nat.lt_le_trans with (span (S b)); [apply Nat.mod_upper_bound,zero_mod|].
      rewrite <-period_size. apply Nat.pow_le_mono_r;lia.
    + intro n. apply forward. apply Nat.Div0.mod_mod.
  - intros [save [read [safe ok]]].
    set (tag:=fun n=>snap (S b) n*pow k + save n).
    assert (space:span (S b) <=pow (S b)*pow k).
    { apply (capacity _ _ tag).
      - intro n. unfold tag. pose proof (value (S b) n). specialize (safe n). nia.
      - intros i j eq h. unfold tag in eq. pose proof (safe i). pose proof (safe j).
        assert (a:snap (S b) i=snap (S b) j).
        { destruct (Nat.lt_trichotomy (snap (S b) i) (snap (S b) j)) as [l|[l|l]];nia. }
        assert (c:save i=save j) by (rewrite a in eq;lia).
        rewrite <- !ok,a,c. reflexivity. }
    apply (proj2 (Nat.pow_le_mono_r_iff 2 4 k ltac:(lia))).
    change (16<=pow k). unfold span in space. pose proof (power (S b)). nia.
  - intro price.
    exists (fun n=>n mod 16), (fun public priv=>future (S b) (restore (S b) public priv)).
    split.
    + intro n. apply Nat.lt_le_trans with 16;[apply Nat.mod_upper_bound;lia|].
      change (2^4<=2^k). apply Nat.pow_le_mono_r;lia.
    + exact (restores (S b)).
Qed.

Theorem empty_law : EmptyLaw.
Proof.
  assert (z:forall n t,future 0 n t=0).
  { intros. unfold future,snap,pow. rewrite Nat.pow_0_r.
    change (Z.to_nat (row (n+t) 17 mod 1)=0). now rewrite Z.mod_1_r. }
  split.
  - exists (fun _=>0),(fun _ _=>0). split;[intros;apply power|intros;symmetry;apply z].
  - exists (fun _=>0),(fun _ _ _=>0). split;[intros;apply power|intros;symmetry;apply z].
Qed.
