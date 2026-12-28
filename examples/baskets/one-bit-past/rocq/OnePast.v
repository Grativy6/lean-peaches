From Stdlib Require Import Arith Lia Bool.
Require Import RunNames LineItems.

Definition Matrix := nat -> View.
Definition allMatrix (p:Matrix -> Prop) := forall f,p f.
Definition someMatrix (p:Matrix -> Prop) := exists f,p f.
Fixpoint addUp (v:View) (n:nat) :=
  match n with 0 => 0 | S i => addUp v i+v i end.

Fixpoint splitPairs (v:View) (n:nat) :=
  match n with 0 => 0 | S i => splitPairs v i + addUp v i * v i end.

Definition minus (a b:nat) := a-b.
Definition times (a b:nat) := a*b.
Definition quotient (a b:nat) := a/b.
Definition residue (a b:nat) := a mod b.
Definition under (a b:nat) := a <? b.

Definition LiveGroups : nat -> View -> Prop :=
fun n c => allN (fun i => implies (ltN i n) (ltN zero (c i)))
.

Definition Up : nat -> nat :=
fun x => choose (sameN x zero) zero one
.

Definition Partial : nat -> nat -> nat :=
fun s x => choose (under x s) (Up x) zero
.

Definition Need : nat -> nat -> nat :=
fun s m => addN (quotient m s) (Up (residue m s))
.

Definition Square : nat -> nat :=
fun m => times m m
.

Definition Best : nat -> nat -> nat :=
fun s m => addN (times (quotient m s) (Square s)) (Square (residue m s))
.

Definition Loss : nat -> nat -> nat :=
fun s m => quotient (minus (Square m) (Best s m)) two
.

Definition Used : nat -> View -> nat :=
fun h r => addUp (fun j => Up (r j)) h
.

Definition PartialCount : nat -> nat -> View -> nat :=
fun h s r => addUp (fun j => Partial s (r j)) h
.

Definition Squares : nat -> View -> nat :=
fun h r => addUp (fun j => Square (r j)) h
.

Definition Bounded : nat -> nat -> View -> Prop :=
fun h s r => allN (fun j => implies (ltN j h) (leN (r j) s))
.

Definition Run : nat -> nat -> nat -> View :=
fun s m l j => choose (under j l) zero
  (choose (under j (addN l (quotient m s))) s
    (choose (sameN j (addN l (quotient m s))) (residue m s) zero))
.

Definition Demand : nat -> nat -> View -> nat :=
fun n s c => addUp (fun i => Need s (c i)) n
.

Definition Packed : nat -> View -> Matrix :=
fun s c i => Run s (c i) (Demand i s c)
.

Definition Report : nat -> nat -> nat -> View -> Matrix -> Prop :=
fun n h s c p => both (LiveGroups n c) (both
  (allN (fun i => implies (ltN i n) (both (eqN (addUp (p i) h) (c i)) (Bounded h s (p i)))))
  (allN (fun j => implies (ltN j h)
    (leN (addUp (fun i => Up (p i j)) n) one))))
.

Definition Heads : nat -> nat -> Matrix -> nat :=
fun n h p => addUp (fun i => Used h (p i)) n
.

Definition Exposed : nat -> nat -> Matrix -> nat :=
fun n h p => addUp (fun i => splitPairs (p i) h) n
.

Definition Floor : nat -> nat -> View -> nat :=
fun n s c => addUp (fun i => Loss s (c i)) n
.

Definition Possible : nat -> nat -> nat -> View -> Prop :=
fun n h s c => someMatrix (fun p => Report n h s c p)
.

Definition Private : nat -> nat -> nat -> View -> Prop :=
fun n h s c => someMatrix (fun p => both (Report n h s c p) (eqN (Exposed n h p) zero))
.

Definition Tight : nat -> nat -> nat -> Matrix -> Prop :=
fun n h s p => allN (fun i => implies (ltN i n)
  (leN (PartialCount h s (p i)) one))
.

Definition Binary : nat -> nat -> nat -> View -> Prop :=
fun n b k c => both (leN k b) (Possible n (power k) (power (minus b k)) c)
.

Definition Quiet : nat -> nat -> nat -> View -> Prop :=
fun n b k c => both (leN k b) (Private n (power k) (power (minus b k)) c)
.

Definition Mark : nat -> nat -> nat :=
fun x y => choose (sameN x y) one zero
.

Definition Hits : nat -> View -> View :=
fun m f j => addUp (fun x => Mark (f x) j) m
.

Definition Differences : nat -> View -> nat :=
fun m f => addUp (fun x => minus x (Hits x f (f x))) m
.

Definition Letters : nat -> nat -> nat -> View -> Matrix -> Matrix -> Prop :=
fun n h s c u v => both (LiveGroups n c) (both
  (allN (fun i => implies (ltN i n) (allN (fun x => implies (ltN x (c i))
    (both (ltN (u i x) h) (ltN (v i x) s))))))
  (allN (fun i => allN (fun j => allN (fun x => allN (fun y =>
    implies (ltN i n) (implies (ltN j n) (implies (ltN x (c i)) (implies (ltN y (c j))
    (implies (eqN (u i x) (u j y)) (both (eqN i j) (implies (eqN (v i x) (v j y)) (eqN x y)))))))))))))
.

Definition Loads : View -> Matrix -> Matrix :=
fun c u i => Hits (c i) (u i)
.

Definition Seen : nat -> View -> Matrix -> nat :=
fun n c u => addUp (fun i => Differences (c i) (u i)) n
.

Definition Give : nat -> View -> Matrix :=
fun s c i x => addN (Demand i s c) (quotient x s)
.

Definition Keep : nat -> Matrix :=
fun s _ x => residue x s
.

Definition NeedLaw : Prop :=
allN (fun s => allN (fun m => allN (fun h =>
  implies (ltN zero s) (iffP (leN (Need s m) h) (leN m (times h s))))))
.

Definition PairLaw : Prop :=
allN (fun h => allMap (fun r =>
  eqN (Square (addUp r h)) (addN (Squares h r) (times two (splitPairs r h)))))
.

Definition HeadLaw : Prop :=
allN (fun h => allN (fun s => allMap (fun r =>
  implies (ltN zero s) (implies (Bounded h s r)
    (leN (Need s (addUp r h)) (Used h r))))))
.

Definition SquareLaw : Prop :=
allN (fun h => allN (fun s => allMap (fun r =>
  implies (ltN zero s) (implies (Bounded h s r)
    (both (leN (Squares h r) (Best s (addUp r h)))
    (iffP (eqN (Squares h r) (Best s (addUp r h))) (leN (PartialCount h s r) one)))))))
.

Definition RunLaw : Prop :=
allN (fun h => allN (fun s => allN (fun m => allN (fun l =>
  implies (ltN zero s) (implies (leN (addN l (Need s m)) h)
    (both (Bounded h s (Run s m l)) (both (eqN (addUp (Run s m l) h) m)
    (both (eqN (Used h (Run s m l)) (Need s m)) (eqN (Squares h (Run s m l)) (Best s m))))))))))
.

Definition PriceLaw : Prop :=
allN (fun s => allN (fun m =>
  implies (ltN zero s) (eqN (Square m) (addN (Best s m) (times two (Loss s m))))))
.

Definition ZeroLaw : Prop :=
allN (fun s => allN (fun m =>
  implies (ltN zero s) (iffP (eqN (Loss s m) zero) (leN m s))))
.

Definition RowLaw : Prop :=
allN (fun h => allN (fun s => allMap (fun r =>
  implies (ltN zero s) (implies (Bounded h s r)
    (both (leN (Loss s (addUp r h)) (splitPairs r h))
    (iffP (eqN (splitPairs r h) (Loss s (addUp r h))) (leN (PartialCount h s r) one)))))))
.

Definition SharingLaw : Prop :=
allN (fun n => allN (fun h => allN (fun s => allMap (fun c => allMatrix (fun p =>
  implies (Report n h s c p) (leN (Heads n h p) h))))))
.

Definition NecessaryLaw : Prop :=
allN (fun n => allN (fun h => allN (fun s => allMap (fun c => allMatrix (fun p =>
  implies (ltN zero s) (implies (Report n h s c p)
    (both (leN (Demand n s c) (Heads n h p)) (leN (Floor n s c) (Exposed n h p)))))))))
.

Definition EqualLaw : Prop :=
allN (fun n => allN (fun h => allN (fun s => allMap (fun c => allMatrix (fun p =>
  implies (ltN zero s) (implies (Report n h s c p)
    (iffP (eqN (Exposed n h p) (Floor n s c)) (Tight n h s p))))))))
.

Definition ConstructionLaw : Prop :=
allN (fun n => allN (fun h => allN (fun s => allMap (fun c =>
  implies (ltN zero s) (implies (LiveGroups n c) (implies (leN (Demand n s c) h)
    (both (Report n h s c (Packed s c)) (both (eqN (Heads n h (Packed s c)) (Demand n s c))
      (eqN (Exposed n h (Packed s c)) (Floor n s c))))))))))
.

Definition ExactLaw : Prop :=
allN (fun n => allN (fun h => allN (fun s => allMap (fun c =>
  implies (ltN zero s) (iffP (Possible n h s c)
    (both (LiveGroups n c) (leN (Demand n s c) h)))))))
.

Definition PrivateLaw : Prop :=
allN (fun n => allN (fun h => allN (fun s => allMap (fun c =>
  implies (ltN zero s) (iffP (Private n h s c)
    (both (LiveGroups n c) (both (leN n h) (Bounded n s c))))))))
.

Definition BinaryLaw : Prop :=
allN (fun n => allN (fun b => allN (fun k => allMap (fun c =>
  iffP (Binary n b k c)
    (both (leN k b) (both (LiveGroups n c) (leN (Demand n (power (minus b k)) c) (power k))))))))
.

Definition QuietLaw : Prop :=
allN (fun n => allN (fun b => allN (fun k => allMap (fun c =>
  iffP (Quiet n b k c) (both (leN k b)
    (both (LiveGroups n c) (both (leN n (power k)) (Bounded n (power (minus b k)) c))))))))
.

Definition ObservationLaw : Prop :=
allN (fun n => allN (fun h => allN (fun s => allMap (fun c => allMatrix (fun u => allMatrix (fun v =>
  implies (Letters n h s c u v) (Report n h s c (Loads c u))))))))
.

Definition DifferenceLaw : Prop :=
allN (fun n => allN (fun h => allN (fun s => allMap (fun c => allMatrix (fun u => allMatrix (fun v =>
  implies (Letters n h s c u v)
    (eqN (Seen n c u) (Exposed n h (Loads c u)))))))))
.

Definition UnavoidableLaw : Prop :=
allN (fun n => allN (fun h => allN (fun s => allMap (fun c => allMatrix (fun u => allMatrix (fun v =>
  implies (ltN zero s) (implies (Letters n h s c u v)
    (both (leN (Floor n s c) (Seen n c u))
      (iffP (eqN (Seen n c u) (Floor n s c)) (Tight n h s (Loads c u)))))))))))
.

Definition WriteLaw : Prop :=
allN (fun n => allN (fun h => allN (fun s => allMap (fun c =>
  implies (ltN zero s) (implies (LiveGroups n c) (implies (leN (Demand n s c) h)
    (both (Letters n h s c (Give s c) (Keep s)) (eqN (Seen n c (Give s c)) (Floor n s c)))))))))
.

Definition WidthLaw : Prop :=
allN (fun n => allN (fun h => allN (fun s => allMap (fun c =>
  implies (ltN zero s) (iffP (Possible n h s c)
    (someMatrix (fun u => someMatrix (fun v => Letters n h s c u v))))))))
.

Definition NoSplitLaw : Prop :=
allN (fun n => allN (fun h => allN (fun s => allMap (fun c =>
  implies (ltN zero s) (iffP (Private n h s c)
    (someMatrix (fun u => someMatrix (fun v => both (Letters n h s c u v) (eqN (Seen n c u) zero)))))))))
.



Lemma sum_step (f:View) n : addUp f (S n)=addUp f n+f n.
Proof. reflexivity. Qed.

Lemma pieces s m (hs:0<s) : m=m/s*s+m mod s /\ m mod s<s.
Proof.
  split;[rewrite Nat.mul_comm;apply Nat.div_mod;lia|apply Nat.mod_upper_bound;lia].
Qed.

Lemma up_ok x : (x=0 /\ Up x=0) \/ (0<x /\ Up x=1).
Proof. destruct x;[left|right];split;try reflexivity;lia. Qed.

Theorem need_law : NeedLaw.
Proof.
  intros s m h hs. unfold ltN,zero in hs.
  pose proof (pieces s m hs) as w. pose proof (up_ok (m mod s)).
  unfold iffP,Need,leN,residue,quotient,addN,times.
  split.
  - intro l. destruct (Nat.eq_dec (m mod s) 0).
    + assert (m/s<=h) by lia. nia.
    + assert (m/s+1<=h) by lia. nia.
  - intro l. assert (m/s<=h) by nia.
    destruct (Nat.eq_dec (m/s) h).
    + rewrite e in w. lia.
    + lia.
Qed.

Theorem pair_law : PairLaw.
Proof.
  intros h r. unfold eqN,Square,Squares,addN,times,two.
  induction h as [|h ih];[reflexivity|].
  rewrite !sum_step. cbn [splitPairs]. unfold Square,times in *. nia.
Qed.

Theorem head_law : HeadLaw.
Proof.
  intros h s r hs legal. apply (proj2 (need_law _ _ _ hs)).
  unfold Bounded,allN,implies,leN,ltN in legal.
  unfold leN,Used,times. induction h as [|h ih];[apply Nat.le_0_l|].
  assert (w:forall i,i<h -> r i<=s) by (intros;apply legal;lia).
  specialize (ih w). specialize (legal h (ltac:(lia))). rewrite !sum_step.
  destruct (up_ok (r h)) as [[e y]|[e y]];rewrite y;nia.
Qed.

Lemma part_cases x s (h:x<=s) :
    ((x=0 \/ x=s) /\ Partial s x=0) \/ (0<x /\ x<s /\ Partial s x=1).
Proof.
  unfold Partial,choose,under,zero.
  pose proof (up_ok x). destruct (x<?s) eqn:t;[apply Nat.ltb_lt in t|apply Nat.ltb_ge in t];lia.
Qed.

Lemma qr m s q r (l:r<s) (e:m=q*s+r) : m/s=q /\ m mod s=r.
Proof.
  assert (p:m/s=q) by (symmetry;apply (Nat.div_unique m s q r);nia).
  destruct (pieces s m (ltac:(lia))) as [z _]. rewrite p in z. lia.
Qed.

Lemma gain m x s (l:x<=s) (hs:0<s) :
    Best s m+Square x<=Best s (m+x) /\
      (Best s m+Square x=Best s (m+x) <-> (m mod s=0 \/ x=0 \/ x=s)).
Proof.
  destruct (pieces s m hs) as [e t]. unfold Best,addN,Square,times,quotient,residue.
  destruct (lt_dec (m mod s+x) s) as [k|k].
  - destruct (qr (m+x) _ (m/s) _ k (ltac:(lia))) as [q r].
    rewrite q,r. nia.
  - set (z:=m mod s+x-s).
    assert (lt:z<s) by (unfold z;lia).
    destruct (qr (m+x) _ (m/s+1) _ lt (ltac:(unfold z;nia))) as [q r].
    rewrite q,r. assert (j:s+z=m mod s+x) by (unfold z;lia).
    assert (id:s*s+z*z=m mod s*(m mod s)+x*x+2*(s-m mod s)*(s-x)).
    { replace z with (m mod s+x-s) by lia. nia. }
    assert (a:2*(s-m mod s)*(s-x)=0 <-> x=s) by nia. nia.
Qed.

Lemma part_rem h s r (hs:0<s) (p:Bounded h s r) (u:PartialCount h s r<=1) :
    addUp r h mod s=0 <-> PartialCount h s r=0.
Proof.
  unfold Bounded,allN,implies,leN,ltN in p.
  unfold PartialCount in u |- *. induction h as [|h ih].
  - cbn [addUp]. pose proof (proj2 (qr 0 s 0 0 hs (ltac:(lia)))). lia.
  - rewrite sum_step in u. pose proof (part_cases (r h) s (p h (ltac:(lia)))) as v.
    assert (l:forall i,i<h -> r i<=s) by (intros;apply p;lia).
    specialize (ih l (ltac:(lia))). rewrite !sum_step.
    destruct (pieces s (addUp r h) hs) as [e x].
    destruct v as [[[a|a] t]|[i [j t]]].
    + rewrite t,a,!Nat.add_0_r. exact ih.
    + destruct (qr (addUp r h+r h) s (addUp r h/s+1) _ x (ltac:(nia))) as [_ w].
      rewrite w. lia.
    + assert (z:addUp r h mod s=0) by lia.
      destruct (qr (addUp r h+r h) s (addUp r h/s) _ j (ltac:(lia))) as [_ eq]. lia.
Qed.

Theorem square_law : SquareLaw.
Proof.
  intros h s r hs p. unfold ltN,zero in hs. unfold both,iffP,leN,eqN,one.
  induction h as [|h ih].
  - unfold PartialCount,Squares,Best,Square. cbn [addUp].
    unfold residue,quotient,addN,times. destruct (qr 0 s 0 0 hs (ltac:(lia))) as [l z]. rewrite l,z. lia.
  - assert (old:Bounded h s r).
    { intros i hi. apply p. unfold ltN in *. lia. }
    assert (last:r h<=s) by exact (p h (Nat.lt_succ_diag_r h)).
    pose proof (gain (addUp r h) (r h) s last hs) as t.
    assert (step:Squares (S h) r=Squares h r+Square (r h)) by reflexivity.
    assert (each:PartialCount (S h) s r=PartialCount h s r+Partial s (r h)) by reflexivity.
    rewrite step,sum_step,each. specialize (ih old).
    pose proof (part_cases (r h) s last) as v.
    destruct (le_dec (PartialCount h s r) 1);[pose proof (part_rem _ _ _ hs old l)|];lia.
Qed.

Lemma run_head s m l j (h:j<l) : Run s m l j=0.
Proof. unfold Run,under,choose. rewrite (proj2 (Nat.ltb_lt j l) h). reflexivity. Qed.

Lemma run_mid s m l j (h:l<=j) (z:j<l+m/s) : Run s m l j=s.
Proof.
  unfold Run,under,choose,addN,quotient.
  rewrite (proj2 (Nat.ltb_ge j l) h),(proj2 (Nat.ltb_lt _ _) z). reflexivity.
Qed.

Lemma run_end s m l : Run s m l (l+m/s)=m mod s.
Proof.
  unfold Run,under,choose,addN,sameN,residue,quotient.
  rewrite (proj2 (Nat.ltb_ge (l+m/s) l) (ltac:(lia))),Nat.ltb_irrefl,Nat.eqb_refl. reflexivity.
Qed.

Lemma run_past s m l j (h:l+m/s<j) : Run s m l j=0.
Proof.
  unfold Run,under,choose,addN,sameN,quotient,zero.
  rewrite (proj2 (Nat.ltb_ge j l) (ltac:(lia))),(proj2 (Nat.ltb_ge j (l+m/s)) (ltac:(lia))),
    (proj2 (Nat.eqb_neq j (l+m/s)) (ltac:(lia))). reflexivity.
Qed.

Lemma run_sum s m l h (f:View) (hf:f 0=0) (len:l+Need s m<=h) :
    addUp (fun j => f (Run s m l j)) h=m/s*f s+f (m mod s).
Proof.
  set (g:=fun j => f (Run s m l j)).
  assert (blank:forall k,k<=l -> addUp g k=0).
  { induction k as [|k ih];intro a;[reflexivity|].
    rewrite sum_step. assert (z:g k=0) by (unfold g;rewrite run_head by lia;exact hf). rewrite z. lia. }
  assert (pre:forall k,k<=m/s -> addUp g (l+k)=k*f s).
  { induction k as [|k ih];intro a.
    - rewrite Nat.add_0_r,blank by lia. reflexivity.
    - assert (z:g (l+k)=f s) by (unfold g;rewrite run_mid by lia;reflexivity).
      rewrite Nat.add_succ_r,sum_step,z,ih by lia. lia. }
  assert (tail:forall k,addUp g (S (l+m/s)+k)=m/s*f s+f (m mod s)).
  { induction k as [|k ih].
    - assert (q:g (l+m/s)=f (m mod s)) by (unfold g;rewrite run_end;reflexivity).
      rewrite Nat.add_0_r,sum_step,q,pre by lia. reflexivity.
    - assert (z:g (S (l+m/s)+k)=0) by (unfold g;rewrite run_past by lia;exact hf).
      rewrite Nat.add_succ_r,sum_step,z,ih. lia. }
  unfold Need,addN,quotient,residue in len. pose proof (up_ok (m mod s)).
  destruct (Nat.eq_dec h (l+m/s)) as [e|ne].
  - assert (m mod s=0) as zr by lia. rewrite e,pre,zr,hf by lia. lia.
  - replace h with (S (l+m/s)+(h-S (l+m/s))) by lia. apply tail.
Qed.

Theorem run_law : RunLaw.
Proof.
  intros h s m l hs len. change (0<s) in hs. change (l+Need s m<=h) in len.
  destruct (pieces s m hs) as [eq r].
  split.
  - intros j hi. unfold leN,Run,choose,zero,residue.
    repeat match goal with | |- context [if ?c then _ else _] => destruct c end;lia.
  - split.
    + exact (eq_trans (run_sum s m l h (fun x=>x) eq_refl len) (eq_sym eq)).
    + split.
      * assert (Up s=1) as ps by (pose proof (up_ok s);lia).
        unfold eqN,Used,Need,quotient,residue,addN.
        rewrite (run_sum s m l h Up eq_refl len),ps,Nat.mul_1_r. reflexivity.
      * exact (run_sum s m l h Square eq_refl len).
Qed.

Theorem price_law : PriceLaw.
Proof.
  intros s m hs. set (h:=Need s m). set (r:=Run s m 0).
  destruct (run_law h s m 0 hs (Nat.le_refl h)) as [_ [a [_ b]]].
  pose proof (pair_law h r) as p.
  change (addUp r h=m) in a. change (Squares h r=Best s m) in b.
  unfold eqN,addN,two,times in p. rewrite a,b in p.
  unfold eqN,addN,Loss,two,times,quotient,minus.
  rewrite p. replace (Best s m+2*splitPairs r h-Best s m) with (splitPairs r h*2) by lia.
  rewrite Nat.div_mul by lia. reflexivity.
Qed.

Lemma at_most s m (hs:0<s) : Best s m<=m*s.
Proof.
  destruct (pieces s m hs) as [a b].
  unfold Best,Square,addN,residue,quotient,times.
  assert (m*s=(m/s*s+m mod s)*s) by (rewrite <- a;reflexivity).
  nia.
Qed.

Theorem zero_law : ZeroLaw.
Proof.
  intros s m hs. pose proof (price_law s m hs) as p.
  unfold iffP,eqN,leN,zero. unfold ltN,zero in hs. unfold eqN,Square,addN,two,times in p.
  split.
  - intro e. pose proof (at_most s m hs). nia.
  - intro l. destruct (Nat.eq_dec m s) as [->|ne].
    + destruct (qr s s 1 0 hs (ltac:(lia))) as [q r].
      unfold Best,addN,Square,times,residue,quotient in p. rewrite q,r in p. nia.
    + destruct (qr m s 0 m (ltac:(lia)) (ltac:(lia))) as [q r].
      unfold Best,addN,Square,times,residue,quotient in p. rewrite q,r in p. nia.
Qed.

Theorem row_law : RowLaw.
Proof.
  intros h s r hs leg.
  pose proof (pair_law h r) as e. pose proof (price_law s (addUp r h) hs) as p.
  pose proof (square_law h s r hs leg) as z.
  unfold both,leN,eqN,iffP in z |- *. unfold eqN,addN,times,two in e,p. lia.
Qed.

Lemma sums n (r t:View) (p:forall i,i<n -> r i<=t i) :
    addUp r n<=addUp t n /\ (addUp r n=addUp t n <-> forall i,i<n -> r i=t i).
Proof.
  induction n as [|n ih].
  - cbn. split;[lia|]. split;intros;lia.
  - assert (q:forall i,i<n -> r i<=t i) by (intros;apply p;lia).
    destruct (ih q) as [u v]. specialize (p n (Nat.lt_succ_diag_r _)).
    rewrite !sum_step. split;[lia|]. split.
    + intros e i hi. destruct (Nat.eq_dec i n) as [->|l];[lia|]. apply v;lia.
    + intro h. pose proof (h n (Nat.lt_succ_diag_r _)).
      assert (addUp r n=addUp t n) by (apply v;intros;apply h;lia). lia.
Qed.

Lemma sum_eq n (r t:View) (p:forall i,i<n -> r i=t i) : addUp r n=addUp t n.
Proof.
  assert (v:forall i,i<n -> r i<=t i) by (intros;apply Nat.eq_le_incl;apply p;lia).
  exact (proj2 (proj2 (sums n r t v)) p).
Qed.

Lemma plus_sum (r t:View) h :
    addUp (fun i => r i+t i) h=addUp r h+addUp t h.
Proof. induction h as [|h ih];[reflexivity|rewrite !sum_step,ih;lia]. Qed.

Lemma sum_constant n x : addUp (fun _ => x) n=n*x.
Proof. induction n as [|n ih];[reflexivity|rewrite sum_step,ih;lia]. Qed.

Lemma exchange (p:Matrix) n h :
    Heads n h p=addUp (fun j => addUp (fun i => Up (p i j)) n) h.
Proof.
  induction n as [|n ih].
  - change (0=addUp (fun _ => 0) h). rewrite sum_constant. lia.
  - change (Heads n h p+Used h (p n)=
      addUp (fun j => addUp (fun i => Up (p i j)) n+Up (p n j)) h).
    rewrite (plus_sum (fun j => addUp (fun i => Up (p i j)) n) (fun j=>Up (p n j)) h),ih.
    reflexivity.
Qed.

Theorem sharing_law : SharingLaw.
Proof.
  intros n h s c p r. unfold leN. rewrite exchange.
  pose proof (proj1 (sums h (fun j => addUp (fun i=>Up (p i j)) n) (fun _=>1)
      (proj2 (proj2 r)))) as v. rewrite sum_constant in v. lia.
Qed.

Lemma price_each n h s c p (hs:0<s) (r:Report n h s c p)
    i (hi:i<n) :
    Need s (c i)<=Used h (p i) /\ Loss s (c i)<=splitPairs (p i) h /\
    (splitPairs (p i) h=Loss s (c i) <-> PartialCount h s (p i)<=1).
Proof.
  destruct (proj1 (proj2 r) i hi) as [l t]. unfold eqN in l. rewrite <- l.
  exact (conj (head_law h s (p i) hs t) (row_law h s (p i) hs t)).
Qed.

Theorem necessary_law : NecessaryLaw.
Proof.
  intros n h s c p hs r. unfold Demand,Heads,Exposed,Floor,both,leN. split.
  - apply (proj1 (sums _ _ _ (fun i hi=>proj1 (price_each n h s c p hs r i hi)))).
  - apply (proj1 (sums _ _ _ (fun i hi=>proj1 (proj2 (price_each n h s c p hs r i hi))))).
Qed.

Theorem equal_law : EqualLaw.
Proof.
  intros n h s c p hs r.
  pose proof (proj2 (sums n (fun i=>Loss s (c i)) (fun i=>splitPairs (p i) h)
      (fun i hi=>proj1 (proj2 (price_each n h s c p hs r i hi))))) as t.
  split.
  - intros e i hi. apply (proj1 (proj2 (proj2 (price_each n h s c p hs r i hi)))).
    symmetry. apply (proj1 t);[symmetry;exact e|exact hi].
  - intro l. symmetry. apply (proj2 t). intros i hi. symmetry.
    exact (proj2 (proj2 (proj2 (price_each n h s c p hs r i hi))) (l i hi)).
Qed.

Lemma demand_step n s c : Demand (S n) s c=Demand n s c+Need s (c n).
Proof. reflexivity. Qed.

Lemma demand_mono i n s c (h:i<=n) : Demand i s c<=Demand n s c.
Proof. induction h as [|j l ih];[reflexivity|rewrite demand_step;lia]. Qed.

Lemma packed_empty s i j c (l:Demand (S i) s c<=j) : Packed s c i j=0.
Proof.
  rewrite demand_step in l. unfold Need,addN,quotient,residue in l.
  unfold Packed. pose proof (up_ok (c i mod s)).
  destruct (Nat.eq_dec j (Demand i s c+c i/s)) as [e|e].
  - rewrite e,run_end. lia.
  - apply run_past. lia.
Qed.

Lemma packed_unique n s j c : addUp (fun i=>Up (Packed s c i j)) n<=1.
Proof.
  induction n as [|n ih];[apply Nat.le_0_l|]. rewrite sum_step.
  destruct (lt_dec j (Demand n s c)) as [h|h].
  - assert (z:Packed s c n j=0) by (apply run_head;exact h).
    rewrite z. change (addUp (fun i=>Up (Packed s c i j)) n+0<=1). lia.
  - assert (z:addUp (fun i=>Up (Packed s c i j)) n=addUp (fun _=>0) n).
    { apply sum_eq. intros i l.
      rewrite packed_empty;[reflexivity|]. pose proof (demand_mono (S i) n s c l). lia. }
    rewrite z,sum_constant. pose proof (up_ok (Packed s c n j)). lia.
Qed.

Theorem construction_law : ConstructionLaw.
Proof.
  intros n h s c hs pos l.
  assert (unit:forall i,i<n ->
      Bounded h s (Packed s c i) /\ addUp (Packed s c i) h=c i /\
      Used h (Packed s c i)=Need s (c i) /\ Squares h (Packed s c i)=Best s (c i)).
  { intros i hi. exact (run_law h s (c i) (Demand i s c) hs
       (Nat.le_trans _ _ _ (demand_mono (S i) n s c hi) l)). }
  split.
  - split;[exact pos|]. split.
    + intros i hi. destruct (unit i hi) as [v [p _]]. exact (conj p v).
    + intros j hj. exact (packed_unique n s j c).
  - split.
    + apply sum_eq. intros i hi. exact (proj1 (proj2 (proj2 (unit i hi)))).
    + apply sum_eq. intros i hi.
      pose proof (pair_law h (Packed s c i)) as e.
      pose proof (price_law s (c i) hs) as p. unfold eqN,addN,times,two in e,p.
      destruct (unit i hi) as [_ [m [_ t]]]. rewrite m,t in e. lia.
Qed.

Theorem exact_law : ExactLaw.
Proof.
  intros n h s c hs. split.
  - intros [p r]. split;[exact (proj1 r)|].
    exact (Nat.le_trans _ _ _ (proj1 (necessary_law n h s c p hs r)) (sharing_law _ _ _ _ _ r)).
  - intros [l b]. exists (Packed s c). exact (proj1 (construction_law _ _ _ _ hs l b)).
Qed.

Lemma all_zero n v : addUp v n=0 <-> forall i,i<n -> v i=0.
Proof.
  pose proof (proj2 (sums n (fun _=>0) v (fun i _=>Nat.le_0_l _))) as h.
  rewrite sum_constant,Nat.mul_0_r in h. split.
  - intros e i hi. symmetry. apply h;[symmetry|];assumption.
  - intro p. symmetry. apply h. intros i hi. symmetry. apply p. exact hi.
Qed.

Lemma positive_need n c s (p:LiveGroups n c) (hs:0<s) : n<=Demand n s c.
Proof.
  assert (l:addUp (fun _=>1) n<=Demand n s c).
  { refine (proj1 (sums _ _ _ _)). intros i hi.
    assert (v:0<c i) by exact (p i hi).
    destruct (le_dec 1 (Need s (c i))) as [w|w];[exact w|].
    assert (t:c i<=0*s) by (apply (proj1 (need_law s (c i) 0 hs));unfold leN;lia). lia. }
  rewrite sum_constant in l. lia.
Qed.

Theorem private_law : PrivateLaw.
Proof.
  intros n h s c hs. split.
  - intros [p [r z]].
    assert (u:Demand n s c<=h).
    { apply (proj2 (proj1 (exact_law n h s c hs) (ex_intro _ p r))). }
    pose proof (proj2 (necessary_law _ _ _ _ _ hs r)) as e.
    unfold leN in e. unfold eqN,zero in z.
    assert (w:Floor n s c=0) by lia.
    split;[exact (proj1 r)|]. split.
    + exact (Nat.le_trans _ _ _ (positive_need _ _ s (proj1 r) hs) u).
    + intros i hi. exact (proj1 (zero_law s (c i) hs) (proj1 (all_zero n (fun j=>Loss s (c j))) w i hi)).
  - intros [pos [count fits]].
    assert (d:Demand n s c<=addUp (fun _=>1) n).
    { refine (proj1 (sums _ _ _ _)). intros i hi. apply (proj2 (need_law _ _ _ hs)).
      unfold leN,times. rewrite Nat.mul_1_l. exact (fits i hi). }
    rewrite sum_constant,Nat.mul_1_r in d.
    assert (z:Floor n s c=0).
    { apply (proj2 (all_zero n (fun i=>Loss s (c i)))). intros i hi.
      exact (proj2 (zero_law s (c i) hs) (fits i hi)). }
    destruct (construction_law n h s c hs pos (Nat.le_trans _ _ _ d count)) as [p [_ e]].
    exists (Packed s c). exact (conj p (eq_trans e z)).
Qed.

Lemma power_pos x : 0<power x.
Proof. unfold power. pose proof (Nat.pow_nonzero 2 x (ltac:(lia))). lia. Qed.

Theorem binary_law : BinaryLaw.
Proof.
  intros n b k c. unfold Binary,iffP,both.
  pose proof (exact_law n (power k) (power (minus b k)) c (power_pos _)) as h.
  unfold iffP,both in h. tauto.
Qed.

Theorem quiet_law : QuietLaw.
Proof.
  intros n b k c. unfold Quiet,iffP,both.
  pose proof (private_law n (power k) (power (minus b k)) c (power_pos _)) as h.
  unfold iffP,both in h. tauto.
Qed.

Lemma mark_one x y : Mark x y=1 <-> x=y.
Proof.
  unfold Mark,choose,sameN,zero,one.
  destruct (x=?y) eqn:t;[apply Nat.eqb_eq in t|apply Nat.eqb_neq in t];lia.
Qed.

Lemma mark_zero x y : Mark x y=0 <-> x<>y.
Proof.
  unfold Mark,choose,sameN,zero,one.
  destruct (x=?y) eqn:t;[apply Nat.eqb_eq in t|apply Nat.eqb_neq in t];lia.
Qed.

Lemma mark_case x y : Mark x y=0 \/ Mark x y=1.
Proof. rewrite mark_zero,mark_one. lia. Qed.

Lemma single n (f:View) j (p:j<n) : addUp (fun i=>Mark j i*f i) n=f j.
Proof.
  induction n as [|n ih];[lia|]. rewrite sum_step.
  destruct (Nat.eq_dec j n) as [->|ne].
  - assert (z:addUp (fun i=>Mark n i*f i) n=0).
    { apply all_zero. intros i l. rewrite (proj2 (mark_zero n i) (ltac:(lia))). lia. }
    rewrite z,(proj2 (mark_one n n) eq_refl). lia.
  - rewrite (proj2 (mark_zero j n) ne),ih by lia. lia.
Qed.

Lemma mark_sum n j (p:j<n) : addUp (Mark j) n=1.
Proof.
  rewrite <- (single n (fun _=>1) j p) at 1. apply sum_eq. intros;lia.
Qed.

Lemma sum_exchange n m (f:Matrix) :
    addUp (fun i=>addUp (f i) m) n=addUp (fun j=>addUp (fun i=>f i j) n) m.
Proof.
  induction n as [|n ih].
  - change (0=addUp (fun _=>0) m). rewrite sum_constant. lia.
  - rewrite sum_step,ih. symmetry. exact (plus_sum (fun j=>addUp (fun i=>f i j) n) (f n) m).
Qed.

Lemma at_one n (f:View) (p:forall i,i<n -> f i<=1)
    (u:forall i j,i<n -> j<n -> 0<f i -> 0<f j -> i=j) : addUp f n<=1.
Proof.
  induction n as [|n ih];[apply Nat.le_0_l|].
  rewrite sum_step. destruct (Nat.eq_dec (f n) 0) as [z|z].
  - rewrite z,Nat.add_0_r. apply ih.
    + intros;apply p;lia.
    + intros;apply u;lia.
  - assert (w:addUp f n=0).
    { apply all_zero. intros i hi. destruct (Nat.eq_dec (f i) 0) as [e|e];[exact e|].
      specialize (u i n (ltac:(lia)) (ltac:(lia)) (ltac:(lia)) (ltac:(lia))). lia. }
    specialize (p n (ltac:(lia))). lia.
Qed.

Lemma hit_exists n f j (p:0<Up (Hits n f j)) : exists i,i<n /\ f i=j.
Proof.
  assert (pos:0<Hits n f j) by (pose proof (up_ok (Hits n f j));lia).
  clear p. induction n as [|n ih];[change (0<0) in pos;lia|].
  unfold Hits in pos. rewrite sum_step in pos.
  destruct (Nat.eq_dec (f n) j) as [e|ne].
  - exists n. lia.
  - rewrite (proj2 (mark_zero _ _) ne) in pos.
    unfold Hits in ih. destruct (ih (ltac:(lia))) as [i h]. exists i. lia.
Qed.

Lemma hits_sum f m h (p:forall i,i<m -> f i<h) : addUp (Hits m f) h=m.
Proof.
  pose proof (sum_exchange m h (fun i=>Mark (f i))) as w.
  assert (a:addUp (fun i=>addUp (Mark (f i)) h) m=addUp (fun _=>1) m).
  { apply sum_eq. intros i hi. apply mark_sum. apply p. exact hi. }
  rewrite sum_constant,Nat.mul_1_r in a. exact (eq_trans (eq_sym w) a).
Qed.

Lemma hit_cap f g s m j (p:forall i,i<m -> g i<s)
    (u:forall x y,x<m -> y<m -> f x=f y -> g x=g y -> x=y) :
    Hits m f j<=s.
Proof.
  set (a:=fun x k => Mark (g x) k*Mark (f x) j).
  assert (row:forall x,x<m -> addUp (a x) s=Mark (f x) j).
  { intros x l. exact (single s (fun _=>Mark (f x) j) (g x) (p x l)). }
  assert (col:forall k,addUp (fun x=>a x k) m<=1).
  { intro k. apply at_one.
    - intros i z. unfold a. pose proof (mark_case (g i) k). pose proof (mark_case (f i) j). nia.
    - intros x y l t e v. unfold a in e,v. apply u;try assumption.
      + destruct (Nat.eq_dec (f x) j) as [q|q];[|rewrite (proj2 (mark_zero _ _) q) in e;nia].
        destruct (Nat.eq_dec (f y) j) as [w|w];[congruence|rewrite (proj2 (mark_zero _ _) w) in v;nia].
      + destruct (Nat.eq_dec (g x) k) as [q|q];[|rewrite (proj2 (mark_zero _ _) q) in e;nia].
        destruct (Nat.eq_dec (g y) k) as [w|w];[congruence|rewrite (proj2 (mark_zero _ _) w) in v;nia]. }
  assert (eq:addUp (fun x=>addUp (a x) s) m=Hits m f j) by (apply sum_eq;exact row).
  pose proof (proj1 (sums s (fun k=>addUp (fun x=>a x k) m) (fun _=>1)
                (fun k _=>col k))) as upper.
  rewrite <- (sum_exchange m s a),eq,sum_constant,Nat.mul_1_r in upper. exact upper.
Qed.

Theorem observation_law : ObservationLaw.
Proof.
  intros n h s c u v [pos [r ok]]. split;[exact pos|]. split.
  - intros i hi. split.
    + exact (hits_sum (u i) (c i) h (fun x hx=>proj1 (r i hi x hx))).
    + intros j hj. exact (hit_cap (u i) (v i) s (c i) j (fun x hx=>proj2 (r i hi x hx))
        (fun x y l t e=>proj2 (ok i i x y hi hi l t e))).
  - intros j hj. apply at_one.
    + intros i hi. pose proof (up_ok (Loads c u i j)). lia.
    + intros i k hi hk l t.
      destruct (hit_exists (c i) (u i) j l) as [x [hx e]].
      destruct (hit_exists (c k) (u k) j t) as [y [hy w]].
      exact (proj1 (ok i k x y hi hk hx hy (eq_trans e (eq_sym w)))).
Qed.

Lemma square_step m h (f:View) (l:f m<h) :
    Squares h (Hits (S m) f)=Squares h (Hits m f)+(2*Hits m f (f m)+1).
Proof.
  set (g:=fun i => 2*Hits m f i+1).
  assert (u:forall i,i<h -> Square (Hits (S m) f i)=
       Square (Hits m f i)+Mark (f m) i*g i).
  { intros i k. assert (t:Hits (S m) f i=Hits m f i+Mark (f m) i) by reflexivity.
    rewrite t. unfold g,Square,times. destruct (mark_case (f m) i) as [d|d];rewrite d;nia. }
  set (a:=fun i=>Square (Hits m f i)).
  set (b:=fun i=>Mark (f m) i*g i).
  assert (eq:Squares h (Hits (S m) f)=addUp (fun i=>a i+b i) h) by (apply sum_eq;exact u).
  assert (t:addUp b h=2*Hits m f (f m)+1) by exact (single h g (f m) l).
  rewrite eq,(plus_sum a b h),t. reflexivity.
Qed.

Lemma count_before m h f (p:forall i,i<m -> f i<h) :
    m*m=Squares h (Hits m f)+2*Differences m f.
Proof.
  induction m as [|m ih].
  - pose proof (pair_law h (Hits 0 f)) as t.
    change (Square (addUp (Hits 0 f) h)=Squares h (Hits 0 f)+2*splitPairs (Hits 0 f) h) in t.
    rewrite (hits_sum _ _ _ p) in t. change (0=Squares h (Hits 0 f)+2*splitPairs (Hits 0 f) h) in t.
    change (0=Squares h (Hits 0 f)+2*0). lia.
  - assert (w:forall i,i<m -> f i<h) by (intros;apply p;lia). specialize (ih w).
    assert (u:Hits m f (f m)<=m).
    { assert (t:forall i,i<m -> Mark (f i) (f m)<=1) by (intros;pose proof (mark_case (f i) (f m));lia).
      pose proof (proj1 (sums m _ (fun _=>1) t)) as x. rewrite sum_constant,Nat.mul_1_r in x. exact x. }
    assert (y:Differences (S m) f=Differences m f+(m-Hits m f (f m))) by reflexivity.
    rewrite (square_step _ _ _ (p m (ltac:(lia)))),y. nia.
Qed.

Theorem difference_law : DifferenceLaw.
Proof.
  intros n h s c u v p. unfold eqN,Seen,Exposed,Loads.
  apply sum_eq. intros i hi.
  assert (l:forall x,x<c i -> u i x<h) by (intros x hx;exact (proj1 (proj1 (proj2 p) i hi x hx))).
  pose proof (count_before _ _ _ l).
  pose proof (pair_law h (Hits (c i) (u i))) as t.
  unfold eqN,Square,addN,times,two in t. rewrite (hits_sum _ _ _ l) in t. lia.
Qed.

Theorem unavoidable_law : UnavoidableLaw.
Proof.
  intros n h s c u v hs p. pose proof (observation_law _ _ _ _ _ _ p) as r.
  pose proof (difference_law _ _ _ _ _ _ p) as e. unfold eqN in e.
  rewrite e. exact (conj (proj2 (necessary_law _ _ _ _ _ hs r)) (equal_law _ _ _ _ _ hs r)).
Qed.

Lemma tally s l m j (hs:0<s) :
    Hits m (fun x=>l+x/s) j=Run s m l j.
Proof.
  induction m as [|m ih].
  - change (0=Run s 0 l j). unfold Run,choose,quotient,residue,zero,addN.
    destruct (qr 0 s 0 0 hs (ltac:(lia))) as [a b]. rewrite a,b,Nat.add_0_r.
    destruct (under j l),(sameN j l);reflexivity.
  - change (Hits m (fun x=>l+x/s) j+Mark (l+m/s) j=Run s (S m) l j).
    rewrite ih. destruct (pieces s m hs) as [e k].
    destruct (lt_dec (S (m mod s)) s) as [h|h].
    + destruct (qr (S m) s (m/s) (S (m mod s)) h (ltac:(lia))) as [u v].
      unfold Run,Mark,quotient,residue,addN,sameN,choose,under,zero,one. rewrite u,v.
      repeat match goal with
        | |- context [if ?a <? ?b then _ else _] =>
            let z:=fresh in destruct (a<?b) eqn:z;[apply Nat.ltb_lt in z|apply Nat.ltb_ge in z]
        | |- context [if ?a =? ?b then _ else _] =>
            let z:=fresh in destruct (a=?b) eqn:z;[apply Nat.eqb_eq in z|apply Nat.eqb_neq in z]
      end;lia.
    + destruct (qr (S m) s (S (m/s)) 0 hs (ltac:(nia))) as [u v].
      unfold Run,Mark,quotient,residue,addN,sameN,choose,under,zero,one. rewrite u,v.
      repeat match goal with
        | |- context [if ?a <? ?b then _ else _] =>
            let z:=fresh in destruct (a<?b) eqn:z;[apply Nat.ltb_lt in z|apply Nat.ltb_ge in z]
        | |- context [if ?a =? ?b then _ else _] =>
            let z:=fresh in destruct (a=?b) eqn:z;[apply Nat.eqb_eq in z|apply Nat.eqb_neq in z]
      end;lia.
Qed.

Lemma under_next n s c (hs:0<s) x (hx:x<c n) :
    Give s c n x<Demand (S n) s c.
Proof.
  assert (k:c n<=Need s (c n)*s) by exact (proj1 (need_law s (c n) _ hs) (Nat.le_refl _)).
  unfold Give,addN,quotient. rewrite demand_step.
  destruct (pieces s x hs) as [e w]. nia.
Qed.

Lemma route n h s c (hs:0<s) (p:LiveGroups n c)
    (d:Demand n s c<=h) : Letters n h s c (Give s c) (Keep s).
Proof.
  split;[exact p|]. split.
  - intros i l x hx. split.
    + exact (Nat.lt_le_trans _ _ _ (under_next i s c hs x hx)
       (Nat.le_trans _ _ _ (demand_mono (S i) n s c l) d)).
    + unfold Keep,residue,ltN. apply Nat.mod_upper_bound. lia.
  - intros i j x y _ _ hx hy e. unfold eqN in e.
    pose proof (under_next i s c hs x hx) as a.
    pose proof (under_next j s c hs y hy) as b.
    assert (c1:Demand i s c<=Give s c i x) by (unfold Give,addN;lia).
    assert (c2:Demand j s c<=Give s c j y) by (unfold Give,addN;lia).
    assert (ij:i=j).
    { destruct (lt_dec i j) as [q|q];[pose proof (demand_mono (S i) j s c q);lia|].
      destruct (lt_dec j i) as [t|t];[pose proof (demand_mono (S j) i s c t);lia|lia]. }
    split;[exact ij|]. subst j. intro u.
    unfold Give,addN,quotient in e. unfold eqN,Keep,residue in u. unfold eqN.
    pose proof (pieces s x hs). pose proof (pieces s y hs). nia.
Qed.

Lemma loaded n s h c (hs:0<s) :
    Exposed n h (Loads c (Give s c))=Exposed n h (Packed s c).
Proof.
  unfold Exposed. apply sum_eq. intros i hi.
  assert (w:forall j,Loads c (Give s c) i j=Packed s c i j).
  { intro j. exact (tally s (Demand i s c) (c i) j hs). }
  assert (m:addUp (Loads c (Give s c) i) h=addUp (Packed s c i) h) by (apply sum_eq;intros;apply w).
  assert (v:Squares h (Loads c (Give s c) i)=Squares h (Packed s c i)).
  { apply sum_eq. intros j hj. now rewrite w. }
  pose proof (pair_law h (Loads c (Give s c) i)) as a.
  pose proof (pair_law h (Packed s c i)) as b.
  unfold eqN,addN,times,two in a,b. rewrite m,v in a. lia.
Qed.

Theorem write_law : WriteLaw.
Proof.
  intros n h s c hs l u. pose proof (route n h s c hs l u) as p.
  pose proof (difference_law _ _ _ _ _ _ p) as v.
  pose proof (proj2 (proj2 (construction_law _ _ _ _ hs l u))) as w.
  exact (conj p (eq_trans v (eq_trans (loaded n s h c hs) w))).
Qed.

Theorem width_law : WidthLaw.
Proof.
  intros n h s c hs. split.
  - intro p. destruct (proj1 (exact_law _ _ _ _ hs) p) as [l u].
    exists (Give s c),(Keep s). exact (proj1 (write_law _ _ _ _ hs l u)).
  - intros [u [v p]]. exists (Loads c u). exact (observation_law _ _ _ _ _ _ p).
Qed.

Theorem no_split_law : NoSplitLaw.
Proof.
  intros n h s c hs. split.
  - intros [p [r z]].
    pose proof (proj2 (proj1 (exact_law n h s c hs) (ex_intro _ p r))) as d.
    pose proof (proj2 (necessary_law _ _ _ _ _ hs r)) as low.
    unfold leN in low. unfold eqN,zero in z.
    assert (t:Floor n s c=0) by lia.
    destruct (write_law n h s c hs (proj1 r) d) as [u w].
    exists (Give s c),(Keep s). exact (conj u (eq_trans w t)).
  - intros [u [v [p w]]]. exists (Loads c u). split;[exact (observation_law _ _ _ _ _ _ p)|].
    exact (eq_trans (eq_sym (difference_law _ _ _ _ _ _ p)) w).
Qed.
