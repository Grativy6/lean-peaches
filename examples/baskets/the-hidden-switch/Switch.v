From Stdlib Require Import Arith Bool List Lia.
Require Import RunNames Retired CompleteTable Keep Roof Window Faces Radius Count Seven Courier Divider Seal.
Require Import LineItems Shortest Interval Position Quotes Routing Panel Grants Calibration.
Import ListNotations.

Definition Label := nat -> nat.
Definition Table := nat -> bool -> nat.
Definition allTable (p : Table -> Prop) := forall f,p f.
Definition someTable (p : Table -> Prop) := exists f,p f.
Definition anyPos (p:nat->Prop) := exists i,p i.
Fixpoint ever n (w:Seen) :=
  match n with O=>false | S k=>ever k w || w k end.

Definition Covered : nat -> nat -> Label -> Prop :=
fun n k c => both (Fits n k c)
  (allN (fun j => implies (ltN j k) (anyPos (fun i => both (ltN i n) (eqN (c i) j)))))
.

Definition Split : nat -> Label -> Seen -> Seen :=
fun n c w j => ever n (fun i => andB (sameN (c i) j) (w i))
.

Definition Room : nat -> Seen -> nat :=
fun k v => addN k (count k v)
.

Definition Size : nat -> nat -> Label -> Seen -> nat :=
fun n k c w => Room k (Split n c w)
.

Definition Within : nat -> nat -> Table -> Prop :=
fun n slots f => allN (fun i => implies (ltN i n)
  (allB (fun b => ltN (f i b) slots)))
.

Definition Changes : nat -> Seen -> Table -> Prop :=
fun n w f => allN (fun i => implies (ltN i n)
  (iffP (eqB (w i) lit) (neN (f i off) (f i lit))))
.

Definition Blind : nat -> Label -> Table -> Prop :=
fun n c f => allN (fun i => allN (fun j => allB (fun b => allB (fun d =>
  implies (ltN i n) (implies (ltN j n) (implies (eqN (f i b) (f j d)) (eqN (c i) (c j))))))))
.

Definition Codec : nat -> Label -> Table -> Prop :=
fun n c f => someMap (fun g => allN (fun i => implies (ltN i n)
    (allB (fun b => eqN (g (f i b)) (c i)))))
.

Definition Plan : nat -> nat -> Label -> Seen -> Prop :=
fun n slots c w => someTable (fun f => both (Within n slots f)
  (both (Changes n w f) (Blind n c f)))
.

Definition Mint : nat -> Label -> Seen -> Table :=
fun n c w i b => addN (Room (c i) (Split n c w)) (choose (andB (w i) b) one zero)
.

Definition SplitLaw : Prop :=
allN (fun n => allMap (fun c => allSeen (fun w => allN (fun j =>
  iffP (eqB (Split n c w j) lit) (anyPos (fun i =>
    both (ltN i n) (both (eqN (c i) j) (eqB (w i) lit))))))))
.

Definition ReadLaw : Prop :=
allN (fun n => allMap (fun c => allTable (fun f =>
  iffP (Codec n c f) (Blind n c f))))
.

Definition MintLaw : Prop :=
allN (fun n => allN (fun k => allMap (fun c => allSeen (fun w =>
  implies (Fits n k c) (both (Within n (Size n k c w) (Mint n c w))
    (both (Changes n w (Mint n c w)) (Blind n c (Mint n c w))))))))
.

Definition SymbolsLaw : Prop :=
allN (fun n => allN (fun k => allMap (fun c => allSeen (fun w => allN (fun slots =>
  implies (Covered n k c) (iffP (Plan n slots c w) (leN (Size n k c w) slots)))))))
.

Lemma ever_iff n (w:Seen) : ever n w=true <-> exists i,i<n /\ w i=true.
Proof.
  induction n as [|n ih].
  - split. discriminate. intros [i [l _]]. lia.
  - cbn [ever]. rewrite orb_true_iff,ih. split.
    + intros [[i [l e]]|e]. exists i. split;auto;lia. exists n. split;auto;lia.
    + intros [i [l e]]. destruct (Nat.eq_dec i n).
      * right. now subst.
      * left. exists i. split;auto;lia.
Qed.
Theorem split_law : SplitLaw.
Proof.
  intros n c w j. unfold iffP,Split,eqB,lit,anyPos,both,ltN,eqN,sameN,andB.
  rewrite ever_iff. split;intros [i [l h]];exists i;split;auto.
  - rewrite andb_true_iff,Nat.eqb_eq in h. exact h.
  - now rewrite andb_true_iff,Nat.eqb_eq.
Qed.

Fixpoint readMark (c:Label) (f:Table) mark n :=
  match n with 0=>0 | S k =>
    if (f k false=?mark) || (f k true=?mark) then c k else readMark c f mark k end.
Theorem read_law : ReadLaw.
Proof.
  intros n c f. split.
  - intros [g h] i j b d x y eq. exact (eq_trans (eq_sym (h i x b)) (eq_trans (f_equal g eq) (h j y d))).
  - intro ok. exists (fun v=>readMark c f v n).
    assert (works : forall m,m<=n->forall i,i<m->forall b,readMark c f (f i b) m=c i).
    { induction m as [|m ih];intros e i l b. lia.
      cbn [readMark]. destruct ((f m false=?f i b)||(f m true=?f i b))eqn:v.
      - apply orb_true_iff in v. destruct v as [v|v];apply Nat.eqb_eq in v.
        + exact (ok m i false b e (Nat.lt_le_trans _ _ _ l e) v).
        + exact (ok m i true b e (Nat.lt_le_trans _ _ _ l e) v).
      - apply ih. lia. destruct (Nat.eq_dec i m).
        + subst i. destruct b;rewrite Nat.eqb_refl in v;rewrite ?orb_true_r in v;discriminate.
        + lia. }
    exact (works n (Nat.le_refl _)).
Qed.

Lemma count_mono (v:Seen) i j (l:i<=j): count i v <= count j v.
Proof. induction l. lia. cbn [count]. lia. Qed.
Lemma room_mono (v:Seen) i j (h:i<=j) : Room i v<=Room j v.
Proof. exact (Nat.add_le_mono _ _ _ _ h (count_mono v i j h)). Qed.
Lemma minted n c w i (l:i<n) b :
    Room (c i) (Split n c w)<=Mint n c w i b /\
    Mint n c w i b<Room (S (c i)) (Split n c w).
Proof.
  assert (active:w i=true -> Split n c w (c i)=true).
  { intro h. apply (proj2 (split_law n c w (c i))). exists i. exact (conj l (conj eq_refl h)). }
  unfold Mint,Room,addN. cbn [count].
  destruct (w i)eqn:e.
  - rewrite (active eq_refl). destruct b;unfold choose,andB,one,zero;cbn [andb];lia.
  - destruct (Split n c w (c i));unfold choose,andB,zero;cbn [andb];lia.
Qed.
Theorem mint_law : MintLaw.
Proof.
  intros n k c w h. split.
  - intros i l b. exact (Nat.lt_le_trans _ _ _ (proj2 (minted n c w i l b))
       (room_mono _ _ _ (h i l))).
  - split.
    + intros i _. unfold iffP,eqB,neN,Mint,lit,off,addN. destruct (w i);unfold andB,choose,one,zero;cbn [andb];split;intuition (try congruence;lia).
    + intros i j b d hi hj same.
      pose proof (minted n c w i hi b)as x. pose proof (minted n c w j hj d)as y.
      unfold eqN in *. destruct (Nat.lt_trichotomy (c i)(c j))as [l|[eq|l]].
      * pose proof (room_mono (Split n c w) _ _ l). lia.
      * exact eq.
      * pose proof (room_mono (Split n c w) _ _ l). lia.
Qed.

Lemma tickets k v x (l:x<Room k v) :
    exists i,i<k /\ exists b:bool,(b=true -> v i=true) /\ x=Room i v+(if b then 1 else 0).
Proof.
  induction k as [|k ih]. change(x<0)in l. lia.
  destruct (lt_dec x (Room k v))as [prior|prior].
  - destruct (ih prior) as [i [t [b [u e]]]]. exists i. split. lia. exists b. auto.
  - destruct (Nat.eq_dec x (Room k v))as [e|e].
    + exists k. split. lia. exists false. split. discriminate. lia.
    + exists k. split. lia. exists true. unfold Room,addN in *. cbn [count]in l.
      destruct (v k);split;auto;lia.
Qed.

Theorem symbols_law : SymbolsLaw.
Proof.
  intros n k c w slots covered. split.
  - intros [f [fit [turns blind]]].
    pose (v:=Split n c w).
    assert (oneFor:forall i,i<k->exists z,z<n /\ c z=i /\ (v i=true -> w z=true)).
    { intros i li. destruct (v i)eqn:e.
      - destruct (proj1 (split_law n c w i) e)as [z [l [h y]]].
        exists z. exact (conj l (conj h (fun _=>y))).
      - destruct (proj2 covered i li)as [z [l h]].
        exists z. split. exact l. split. exact h. discriminate. }
    destruct (Panel.select_each k (fun i z => z<n /\ c z=i /\ (v i=true -> w z=true)) oneFor)
      as [rep hrep].
    pose (links:=fun x tag=>exists i,i<k /\ exists b:bool,(b=true->v i=true) /\
        x=Room i v+(if b then 1 else 0) /\ tag=f (rep i) b).
    assert (pick:forall x,x<Room k v -> exists y,links x y).
    { intros x l. destruct (tickets k v x l)as [i [h [b [u e]]]].
      exists (f (rep i) b). exists i. split. exact h. exists b. auto. }
    destruct (Panel.select_each (Room k v) links pick)as [mark good].
    apply (proj1 (capacity_law (Room k v) slots)). exists mark. split.
    + intros x l. destruct (good x l) as [i [h [b [_ [_ eq]]]]].
      rewrite eq. exact (fit _ (proj1 (hrep i h)) b).
    + apply (proj2 (label_law _ _)). intros x y hx hy eq.
      destruct (good x hx)as [i [hi [b [bv [xb ex]]]]].
      destruct (good y hy)as [j [hj [d [dv [yd ey]]]]].
      assert (same: f (rep i) b=f (rep j) d)by exact (eq_trans (eq_sym ex) (eq_trans eq ey)).
      assert (ij:i=j).
      { rewrite <-(proj1 (proj2 (hrep i hi))),<-(proj1 (proj2 (hrep j hj))).
        exact (blind _ _ b d (proj1 (hrep i hi)) (proj1 (hrep j hj)) same). }
      subst j.
      assert (diff:v i=true->f (rep i) false<>f (rep i) true).
      { intro h. exact (proj1 (turns _ (proj1 (hrep i hi))) (proj2 (proj2 (hrep i hi)) h)). }
      assert(bd:b=d).
      { destruct b,d;try reflexivity.
        - exfalso. exact (diff (bv eq_refl) (eq_sym same)).
        - exfalso. exact (diff (dv eq_refl) same). }
      subst d. exact (eq_trans xb (eq_sym yd)).
  - intro room. destruct (mint_law n k c w (proj1 covered))as [fit [turns blind]].
    exists (Mint n c w). split.
    + intros i l b. exact (Nat.lt_le_trans _ _ _ (fit i l b) room).
    + exact (conj turns blind).
Qed.
