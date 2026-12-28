From Stdlib Require Import Arith Lia List Bool NArith.
Require OneQuiet AfterTheVote TwoReaders.
Import ListNotations.
Open Scope nat_scope.

Definition everyW (p : OneQuiet.Rates -> Prop) := forall w, p w.
Definition someW (p : OneQuiet.Rates -> Prop) := exists w, p w.
Definition allD (p : nat -> Prop) := forall d, p d.
Definition askD (p : nat -> Prop) := exists d, p d.
Definition everyMode (p : bool -> Prop) := forall b, p b.
Definition both (p q : Prop) := p /\ q.
Definition given (p q : Prop) := p -> q.
Definition iffP (p q : Prop) := p <-> q.
Definition free := false.
Definition capped := true.
(* Equivalent terminal presentation proved by the Lean report bridge. *)
Definition minimum (w : OneQuiet.Rates) (D : nat) :=
  OneQuiet.present w 18 D /\ forall v E, OneQuiet.present v 18 E -> D<=E.
Definition clock (w : OneQuiet.Rates) (D : nat) := OneQuiet.best 16 w 18 D.
Definition budget (D : nat) := D = OneQuiet.capacity 18.

(* Two lists run over the same ordered pasts. The first one is split into
   cells by old date. The second is a single cell per change count. *)
Inductive Value := Zed | Single | Double.
Definition Column := (list Value * list Value)%type.
Definition Board := nat -> Column.
Definition quota (b : bool) (m : nat) := if b && Nat.odd m then 0 else Nat.div2 m.
Fixpoint choose (n f : nat) : nat :=
  match n,f with _,0 => 1 | 0,S _ => 0
  | S j,S k => choose j k + choose j (S k) end.
Definition ways (r f : nat) :=
  match r,f with 0,0 => 1 | S n,S k => choose n k | _,_ => 0 end.
Definition sizes f := map (fun r => ways r f) (seq 0 17).
Definition total (xs : list nat) := fold_right Nat.add 0 xs.
Definition debit b ms := total (map (quota b) ms).
Definition target b ms := total ms - debit b ms - quota b (total ms).
Definition rowSize b f := target b (sizes f).
Definition rowAt b f m := rowSize b f = m.
Definition topFree := 42.
Definition topCap := N.to_nat 23376%N.

Fixpoint zeros (xs : list Value) :=
  match xs with []=>0 | Zed::t => S (zeros t) | _::t => zeros t end.
Fixpoint twos (xs : list Value) :=
  match xs with []=>0 | Double::t => S (twos t) | _::t => twos t end.
Fixpoint ones (xs : list Value) :=
  match xs with []=>0 | Single::t => S (ones t) | _::t => ones t end.
Definition cell (b : bool) (m : nat) (xs : list Value) :=
  length xs=m /\ zeros xs=twos xs /\ (b=true -> zeros xs=0 \/ ones xs=0).
Inductive blocks (b : bool) : list nat -> list Value -> Prop :=
| done : blocks b [] []
| more : forall m ms u v, cell b m u -> blocks b ms v -> blocks b (m::ms) (u++v).
Definition valid (b : bool) (ms : list nat) (column : Column) :=
  blocks b ms (fst column) /\ cell b (total ms) (snd column).
Definition flags (c : Column) :=
  map (fun p => match fst p, snd p with Zed,_ | _,Zed => false | _,_ => true end)
    (combine (fst c) (snd c)).
Definition live (c : Column) := length (filter (fun bit => bit) (flags c)).
Definition sumRows (v : nat -> nat) := total (map v (seq 0 17)).
Definition number (a : Board) := sumRows (fun f => live (a f)).
Definition clear (p q : Column) :=
  Forall2 (fun a b => a && b = false) (flags p) (flags q).
Definition permitted (w : OneQuiet.Rates) (D : nat) (b : bool) (a : Board) :=
  clock w D /\ forall f, f<=16 -> valid b (sizes f) (a f).
Definition leastPairs w D b n :=
  (exists a, permitted w D b a /\ number a=n) /\
  forall a, permitted w D b a -> n<=number a.
Definition ends f := f=0 \/ f=16.
Definition mustKeep w D b :=
  forall a, permitted w D b a -> forall f, ends f -> flags (a f)=[true].
Definition separate w D b n :=
  exists a c, permitted w D b a /\ permitted w D b c /\ number a=n /\ number c=n /\
    forall f, f<=16 ->
      (ends f /\ flags (a f)=[true] /\ flags (c f)=[true]) \/
      (~ends f /\ clear (a f) (c f)).
Definition eligibleF (f : nat) := f<=16.
Definition shape (f : nat) :=
  total (sizes f)=choose 16 f /\
  forall r, r<=16 -> nth r (sizes f) 0=ways r f.
Definition named w D b :=
  forall f j, f<=16 -> j<total (sizes f) ->
    ((forall a, permitted w D b a -> nth j (flags (a f)) false=true) <-> ends f).
Definition jointColumn c d :=
  length (filter (fun p=>fst p && snd p) (combine (flags c) (flags d))).
Definition shared (a c : Board) := sumRows (fun f=>jointColumn (a f) (c f)).
Definition leastCommon w D b n k :=
  (forall a c, permitted w D b a -> permitted w D b c -> k<=shared a c) /\
  exists a c, permitted w D b a /\ permitted w D b c /\
    number a=n /\ number c=n /\ shared a c=k.

Definition ExistsLaw : Prop :=
  someW (fun w => askD (fun D => minimum w D))
.

Definition ClockLaw : Prop :=
  everyW (fun w => allD (fun D => iffP (minimum w D) (clock w D)))
.

Definition PriceLaw : Prop :=
  everyW (fun w => allD (fun D => given (minimum w D) (budget D)))
.

Definition ExactLaw : Prop :=
  everyW (fun w => allD (fun D => given (minimum w D)
    (both (leastPairs w D free topFree) (leastPairs w D capped topCap))))
.

Definition ExtremeLaw : Prop :=
  everyW (fun w => allD (fun D => given (minimum w D)
    (everyMode (fun b => mustKeep w D b))))
.

Definition SwapLaw : Prop :=
  everyW (fun w => allD (fun D => given (minimum w D)
    (both (separate w D free topFree) (separate w D capped topCap))))
.

Definition EightLaw : Prop :=
  both (rowAt free 8 1) (rowAt capped 8 3218)
.

Definition ShapeLaw : Prop :=
  allD (fun f => given (eligibleF f) (shape f))
.

Definition NamedLaw : Prop :=
  everyW (fun w => allD (fun D => given (minimum w D)
    (both (named w D free) (named w D capped))))
.

Definition OverlapLaw : Prop :=
  everyW (fun w => allD (fun D => given (minimum w D)
    (both (leastCommon w D free topFree 2) (leastCommon w D capped topCap 2))))
.

Theorem clock_law : ClockLaw.
Proof.
  intros w D. split.
  - intros [p opt]. apply (proj2 (OneQuiet.optimum_law _ _ _ _)).
    split; [exact (proj1 TwoReaders.first_law)|]. split; [exact p|].
    apply Nat.le_antisymm.
    + exact (opt _ _ (OneQuiet.built 18)).
    + exact (OneQuiet.minimum _ _ _ p).
  - intro o. destruct (proj1 (OneQuiet.optimum_law _ _ _ _) o) as [_ [p E]].
    split; [exact p|]. intros v F q. unfold OneQuiet.eqN in E. rewrite E.
    exact (OneQuiet.minimum _ _ _ q).
Qed.

Theorem exists_law : ExistsLaw.
Proof.
  destruct (proj1 OneQuiet.direct_law) as [w opt].
  exists w,(OneQuiet.capacity 18). exact (proj2 (clock_law _ _) opt).
Qed.

Theorem price_law : PriceLaw.
Proof.
  intros w D m. exact (proj2 (proj2 (proj1 (OneQuiet.optimum_law _ _ _ _)
    (proj1 (clock_law _ _) m)))).
Qed.

(* Explicit comparison with the cell contract: spend exactly m cases
   and, when capped, name at most two distinct values. *)
Definition amount (a : Value) :=
  match a with Zed => 0 | Single => 1 | Double => 2 end.
Definition twoLabels (xs : list Value) :=
  exists a b, forall u, In u xs -> u=a \/ u=b.

Lemma counts xs : length xs = zeros xs + ones xs + twos xs.
Proof.
  induction xs as [|a xs ih]; [reflexivity|]. destruct a;cbn;lia.
Qed.

Lemma payment xs : total (map amount xs) = ones xs + 2*twos xs.
Proof.
  induction xs as [|a xs ih]; [reflexivity|].
  unfold total in *. destruct a;cbn in *;lia.
Qed.

Lemma member (v : Value) xs : In v xs <->
  0 < match v with Zed=>zeros xs | Single=>ones xs | Double=>twos xs end.
Proof.
  induction xs as [|a xs ih].
  - destruct v;cbn;tauto || lia.
  - destruct a,v;cbn in *;intuition (try discriminate;lia).
Qed.

Lemma two_labels xs (eq : zeros xs = twos xs) :
  twoLabels xs <-> zeros xs=0 \/ ones xs=0.
Proof.
  split.
  - intros [a [b H]].
    destruct (Nat.eq_dec (zeros xs) 0); [now left|].
    destruct (Nat.eq_dec (ones xs) 0); [now right|].
    pose proof (H Zed (proj2 (member Zed xs) ltac:(cbn;lia))) as X.
    pose proof (H Single (proj2 (member Single xs) ltac:(cbn;lia))) as Y.
    pose proof (H Double (proj2 (member Double xs) ltac:(cbn;lia))) as Z.
    destruct X,Y,Z;congruence.
  - intros [H|H].
    + exists Single,Double. intros u hit. apply (proj1 (member u xs)) in hit.
      destruct u;cbn in hit; [lia|auto|auto].
    + exists Zed,Double. intros u hit. apply (proj1 (member u xs)) in hit.
      destruct u;cbn in hit; [auto|lia|auto].
Qed.

Lemma cell_spec b m xs : cell b m xs <->
    length xs=m /\ total (map amount xs)=m /\ (b=true -> twoLabels xs).
Proof.
  unfold cell. rewrite payment. pose proof (counts xs). split.
  - intros [l [e q]]. rewrite two_labels by exact e. intuition lia.
  - intros [l [e q]]. assert (E : zeros xs=twos xs) by lia.
    rewrite two_labels in q by exact E. auto.
Qed.

Lemma price b m xs : cell b m xs -> zeros xs <= quota b m.
Proof.
  intros [len [eq cap]]. pose proof (counts xs).
  pose proof (Nat.div2_odd m). unfold quota.
  destruct b, (Nat.odd m); cbn in *;lia.
Qed.

Lemma quota_size b m : 2*quota b m <= m.
Proof.
  pose proof (Nat.div2_odd m). unfold quota.
  destruct b, (Nat.odd m); cbn in *;lia.
Qed.

Lemma joined xs ys :
  zeros (xs++ys)=zeros xs+zeros ys /\
  twos (xs++ys)=twos xs+twos ys /\ ones (xs++ys)=ones xs+ones ys.
Proof.
  induction xs as [|a xs ih];[cbn;auto|]. destruct a;cbn;intuition lia.
Qed.

Lemma blocks_info b ms xs (blocks_ok : blocks b ms xs) :
    length xs = total ms /\ zeros xs = twos xs /\ zeros xs <= debit b ms.
Proof.
  induction blocks_ok as [|m ms u v ok rest ih]; [cbn;auto|].
  pose proof (price _ _ _ ok). destruct ok as [l [q t]].
  destruct (joined u v) as [A [B C]]. rewrite length_app.
  change (length u + length v = m+total ms /\ zeros (u++v)=twos (u++v) /\
          zeros (u++v)<=quota b m+debit b ms).
  lia.
Qed.

Lemma bill xs ys (eq : length xs=length ys) :
  length xs <= live (xs,ys) + zeros xs + zeros ys.
Proof.
  unfold live,flags. cbn. revert ys eq.
  induction xs as [|x xs ih]; intros [|y ys] e; try discriminate; [cbn;lia|].
  specialize (ih ys ltac:(cbn in e;lia)).
  destruct x,y; cbn in *; lia.
Qed.

Lemma lower b ms c (v : valid b ms c) : target b ms <= live c.
Proof.
  destruct c as [xs ys]. destruct v as [X Y].
  pose proof (blocks_info _ _ _ X).
  pose proof (price _ _ _ Y). unfold target.
  cbn [fst snd] in *. destruct Y as [e _].
  pose proof (bill xs ys ltac:(lia)). lia.
Qed.

(* A minimal witness and a second one on exactly the same slots. *)
Definition flip x := match x with Zed=>Double | Single=>Single | Double=>Zed end.
Definition opposite := map flip.

Lemma turned xs :
  length (opposite xs)=length xs /\ zeros (opposite xs)=twos xs /\
    twos (opposite xs)=zeros xs /\ ones (opposite xs)=ones xs.
Proof.
  unfold opposite. induction xs as [|x xs ih];[cbn;auto|]. destruct x;cbn;intuition lia.
Qed.

Lemma turned_cell b m xs : cell b m xs -> cell b m (opposite xs).
Proof.
  unfold cell. pose proof (turned xs). intuition lia.
Qed.

Lemma turned_blocks b ms xs : blocks b ms xs -> blocks b ms (opposite xs).
Proof.
  intro H. induction H as [|m ms u v c q ih]; [constructor|].
  unfold opposite. rewrite map_app. apply more; [now apply turned_cell|exact ih].
Qed.

Definition arm b m :=
  repeat Zed (quota b m) ++ repeat Double (quota b m) ++ repeat Single (m-2*quota b m).

Lemma packs a n :
  (a=Zed -> zeros (repeat a n)=n /\ twos (repeat a n)=0 /\ ones (repeat a n)=0) /\
  (a=Double -> zeros (repeat a n)=0 /\ twos (repeat a n)=n /\ ones (repeat a n)=0) /\
  (a=Single -> zeros (repeat a n)=0 /\ twos (repeat a n)=0 /\ ones (repeat a n)=n).
Proof.
  destruct a;induction n;cbn;intuition (try discriminate;lia).
Qed.

Lemma arm_ok b m : cell b m (arm b m) /\ zeros (arm b m)=quota b m.
Proof.
  unfold arm,cell.
  pose proof (quota_size b m) as le.
  set (q:=quota b m) in *.
  pose proof (proj1 (packs Zed q) eq_refl).
  pose proof (proj1 (proj2 (packs Double q)) eq_refl).
  pose proof (proj2 (proj2 (packs Single (m-2*q))) eq_refl).
  pose proof (joined (repeat Double q) (repeat Single (m-2*q))).
  pose proof (joined (repeat Zed q) (repeat Double q ++ repeat Single (m-2*q))).
  rewrite !length_app, !repeat_length.
  assert (K : b=true -> q=0 \/ m=2*q).
  { intro E. subst b. unfold q,quota. pose proof (Nat.div2_odd m).
    destruct (Nat.odd m);cbn in *;lia. }
  repeat split;try lia. intro e;specialize (K e);lia.
Qed.

Fixpoint build b ms :=
  match ms with []=>[] | m::tail=>arm b m ++ build b tail end.

Lemma built b ms : blocks b ms (build b ms) /\ zeros (build b ms)=debit b ms.
Proof.
  induction ms as [|m ms [validX eq]].
  - split;[constructor|reflexivity].
  - cbn [build]. destruct (arm_ok b m) as [c E]. split; [now apply more|].
    rewrite (proj1 (joined _ _)), E, eq. reflexivity.
Qed.

(* Put zero on every old Double and two on every old Zed.
   Of the old singles, send the first k to zero and the rest to two. *)
Fixpoint fill (xs : list Value) (k : nat) : list Value :=
  match xs with
  | [] => []
  | Zed::t => Double :: fill t k
  | Double::t => Zed :: fill t k
  | Single::t => match k with 0 => Double::fill t 0 | S i => Zed::fill t i end
  end.

Lemma completion xs : forall k, k<=ones xs ->
    length (fill xs k)=length xs /\ zeros (fill xs k)=twos xs+k /\ ones (fill xs k)=0.
Proof.
  induction xs as [|x xs ih];intros k h;[cbn in *;lia|].
  destruct x.
  - specialize (ih k h). cbn. lia.
  - cbn in h. destruct k as [|k].
    + specialize (ih 0 ltac:(lia)). cbn. lia.
    + specialize (ih k ltac:(lia)). cbn. lia.
  - specialize (ih k h). cbn. lia.
Qed.

Lemma two_scores xs : forall k,
  live (xs,fill xs k) + zeros xs + zeros (fill xs k)=length xs /\
  live (opposite xs,opposite (fill xs k)) + zeros (opposite xs) +
    zeros (opposite (fill xs k)) = length xs /\
  clear (xs,fill xs k) (opposite xs,opposite (fill xs k)).
Proof.
  unfold live,clear,flags,opposite. cbn.
  induction xs as [|x xs ih]; intro k.
  - cbn. repeat split. constructor.
  - destruct x.
    + specialize (ih k). cbn. split; [lia|]. split; [lia|].
      constructor;[reflexivity|exact (proj2 (proj2 ih))].
    + destruct k as [|k].
      * specialize (ih 0). cbn. split; [lia|]. split; [lia|].
        constructor;[reflexivity|exact (proj2 (proj2 ih))].
      * specialize (ih k). cbn. split; [lia|]. split; [lia|].
        constructor;[reflexivity|exact (proj2 (proj2 ih))].
    + specialize (ih k). cbn. split; [lia|]. split; [lia|].
      constructor;[reflexivity|exact (proj2 (proj2 ih))].
Qed.

Definition dual (c : Column) : Column := (opposite (fst c), opposite (snd c)).

Lemma dual_valid b ms c (v : valid b ms c) : valid b ms (dual c).
Proof.
  split;[apply turned_blocks;exact (proj1 v)|apply turned_cell;exact (proj2 v)].
Qed.

Lemma even_choice b ms (E : Nat.odd (total ms)=false) :
    exists c, valid b ms c /\ live c=target b ms /\
      live (dual c)=target b ms /\ clear c (dual c).
Proof.
  set (xs:=build b ms). destruct (built b ms) as [X HX].
  fold xs in X,HX.
  destruct (blocks_info _ _ _ X) as [L [Z _]].
  pose proof (counts xs) as C. set (m:=total ms) in *.
  pose proof (Nat.div2_odd m) as M. rewrite E in M. cbn [Nat.b2n] in M.
  set (k:=Nat.div2 m - twos xs).
  assert (K : k<=ones xs) by (unfold k;lia).
  set (ys:=fill xs k).
  destruct (completion xs k K) as [len [zero one]]. fold ys in len,zero,one.
  pose proof (counts ys) as Y.
  assert (limit : quota b m = Nat.div2 m).
  { unfold quota. now rewrite E, Bool.andb_false_r. }
  assert (A : zeros ys = quota b m) by (unfold k in zero;lia).
  assert (balance : zeros ys=twos ys) by lia.
  destruct (two_scores xs k) as [F [G sep]]. fold ys in F,G,sep.
  pose proof (turned xs). pose proof (turned ys).
  exists (xs,ys). split.
  - split;[exact X|]. change (cell b m ys). unfold cell. intuition lia.
  - unfold dual,target. fold m. cbn [fst snd].
    split;[lia|]. split;[lia|exact sep].
Qed.

Lemma one_slot xs (l : length xs=1) (z : zeros xs=twos xs) : xs=[Single].
Proof.
  destruct xs as [|x [|y ys]];try discriminate. destruct x;cbn in z;congruence.
Qed.

Lemma end_flags b ms c (small : total ms=1) (v : valid b ms c) : flags c=[true].
Proof.
  destruct c as [xs ys]. destruct v as [X [l [z _]]].
  destruct (blocks_info _ _ _ X) as [A [B _]]. cbn [fst snd] in *.
  rewrite (one_slot xs ltac:(lia) B), (one_slot ys ltac:(lia) z). reflexivity.
Qed.

Lemma end_choice b ms (e : total ms=1) :
    exists c, valid b ms c /\ live c=target b ms /\ live (dual c)=target b ms.
Proof.
  destruct (built b ms) as [X A].
  destruct (blocks_info _ _ _ X) as [L [Z _]].
  pose proof (one_slot (build b ms) ltac:(lia) Z) as S.
  rewrite S in X,A. cbn in A.
  exists ([Single],[Single]). split.
  - split;[exact X|]. rewrite e. unfold cell. cbn. auto.
  - unfold target. rewrite <- A,e. destruct b;split;reflexivity.
Qed.

Lemma census : forall f, f<=16 ->
  if (f =? 0) || (f =? 16) then total (sizes f)=1
  else Nat.odd (total (sizes f))=false.
Proof.
  assert (test : forallb (fun f=> if (f=?0)||(f=?16) then total (sizes f)=?1
                  else negb (Nat.odd (total (sizes f)))) (seq 0 17)=true) by (vm_compute;reflexivity).
  rewrite forallb_forall in test.
  intros f hf. specialize (test f ltac:(apply in_seq;lia)).
  destruct ((f =? 0) || (f =? 16)); [now apply Nat.eqb_eq|now apply negb_true_iff].
Qed.

Lemma one_end f (e : ends f) : total (sizes f)=1.
Proof.
  unfold ends in e.
  pose proof (census f ltac:(lia)) as C.
  destruct e as [E|E];subst f;exact C.
Qed.

Definition goalAt b f c :=
  valid b (sizes f) c /\ live c = rowSize b f /\ live (dual c) = rowSize b f /\
    (~ends f -> clear c (dual c)).

Lemma choose_column b f (hf : f<=16) : exists c, goalAt b f c.
Proof.
  pose proof (census f hf) as C.
  destruct ((f =? 0) || (f =? 16)) eqn:E.
  - rewrite orb_true_iff, !Nat.eqb_eq in E.
    destruct (end_choice b _ C) as [c [v [a z]]].
    exists c. exact (conj v (conj a (conj z (fun ne=>False_rect _ (ne E))))).
  - destruct (even_choice b _ C) as [c [v [a [z pair]]]].
    exists c. exact (conj v (conj a (conj z (fun _=>pair)))).
Qed.

Lemma place b n (hn : n<=17) : exists a : Board, forall f, f<n -> goalAt b f (a f).
Proof.
  induction n as [|n ih].
  - exists (fun _ => ([],[])). intros;lia.
  - destruct (ih ltac:(lia)) as [a g].
    destruct (choose_column b n ltac:(lia)) as [c q].
    exists (fun f => if f =? n then c else a f).
    intros f hf. destruct (Nat.eqb_spec f n);[now subst f|apply g;lia].
Qed.

Lemma sums (x y : nat->nat) (l : list nat) :
  (forall f, In f l -> x f <= y f) -> total (map x l)<=total (map y l).
Proof.
  induction l as [|a l ih];intro H;[now cbn|].
  assert (A : x a<=y a) by (apply H;now left).
  specialize (ih (fun f h => H f (or_intror h))).
  change (x a+total (map x l)<=y a+total (map y l)). lia.
Qed.

Lemma sumSame (x y : nat->nat) (eq : forall f, f<=16 -> x f=y f) :
    sumRows x=sumRows y.
Proof.
  unfold sumRows. f_equal. apply map_ext_in. intros f H. apply in_seq in H. apply eq. lia.
Qed.

Lemma totals : sumRows (rowSize false)=topFree /\ sumRows (rowSize true)=topCap.
Proof.
  vm_compute. split; reflexivity.
Qed.

Theorem eight_law : EightLaw.
Proof.
  vm_compute. split; reflexivity.
Qed.

Theorem extreme_law : ExtremeLaw.
Proof.
  intros w D m b a [_ v] f e.
  exact (end_flags _ _ _ (one_end _ e) (v f ltac:(unfold ends in e;lia))).
Qed.

Lemma simultaneous w D b (m : minimum w D) :
    separate w D b (sumRows (rowSize b)).
Proof.
  destruct (place b 17 ltac:(lia)) as [a g].
  set (c:=fun f=>dual (a f)).
  assert (pa : permitted w D b a).
  { split; [exact (proj1 (clock_law w D) m)|].
    intros f hf. exact (proj1 (g f ltac:(lia))). }
  assert (pc : permitted w D b c).
  { split; [exact (proj1 (clock_law w D) m)|].
    intros f hf. apply dual_valid. exact (proj2 pa f hf). }
  exists a,c. split;[exact pa|]. split;[exact pc|]. split.
  - apply sumSame. intros f hf. exact (proj1 (proj2 (g f ltac:(lia)))).
  - split.
    + apply sumSame. intros f hf. exact (proj1 (proj2 (proj2 (g f ltac:(lia))))).
    + intros f hf.
      assert (splitEnds : ends f \/ ~ends f) by (unfold ends;lia).
      destruct splitEnds as [e|ne].
      * left. exact (conj e (conj (extreme_law w D m b a pa f e) (extreme_law w D m b c pc f e))).
      * right. exact (conj ne (proj2 (proj2 (proj2 (g f ltac:(lia)))) ne)).
Qed.

Theorem swap_law : SwapLaw.
Proof.
  intros w D m. split.
  - rewrite <- (proj1 totals). exact (simultaneous w D free m).
  - rewrite <- (proj2 totals). exact (simultaneous w D capped m).
Qed.

Lemma least w D b n (v : separate w D b n) (e : sumRows (rowSize b)=n) :
    leastPairs w D b n.
Proof.
  split.
  - destruct v as [a [c [p [_ [s _]]]]]. exists a. exact (conj p s).
  - intros a [_ p]. rewrite <- e. unfold number,sumRows. apply sums.
    intros f hf. apply in_seq in hf. exact (lower _ _ _ (p f ltac:(lia))).
Qed.

Theorem exact_law : ExactLaw.
Proof.
  intros w D m. destruct (swap_law w D m) as [F T]. split.
  - exact (least w D free _ F (proj1 totals)).
  - exact (least w D capped _ T (proj2 totals)).
Qed.

Theorem shape_law : ShapeLaw.
Proof.
  assert (ok : forallb (fun f=>total (sizes f)=?choose 16 f) (seq 0 17)=true)
    by (vm_compute;reflexivity).
  rewrite forallb_forall in ok.
  intros f h. unfold eligibleF in h. split.
  - apply Nat.eqb_eq. apply ok. apply in_seq. lia.
  - intros r hr.
    assert (nthmap : forall k, k<17 -> nth k (sizes f) 0 = ways k f).
    { intros k hk. unfold sizes.
      rewrite (nth_indep _ _ (ways 0 f)) by (rewrite length_map,length_seq;lia).
      rewrite (@map_nth nat nat (fun i => ways i f) (seq 0 17) 0 k).
      rewrite seq_nth by lia. reflexivity. }
    apply nthmap. lia.
Qed.

Lemma across xs ys (R : Forall2 (fun a b => a && b=false) xs ys) :
    forall j, nth j xs false=true -> nth j ys false=true -> False.
Proof.
  induction R as [|x y xs ys no eq ih];intros [|j] X Y;cbn in *;try discriminate.
  - rewrite X,Y in no. discriminate.
  - exact (ih j X Y).
Qed.

Lemma forced_names w D b k (m : minimum w D) (s : separate w D b k) : named w D b.
Proof.
  intros f j hf hj. split.
  - intro all. destruct s as [a [c [p [q [_ [_ diff]]]]]].
    destruct (diff f hf) as [[e _]|[_ no]];[exact e|].
    exfalso. exact (across _ _ no j (all a p) (all c q)).
  - intros e a p. rewrite (extreme_law w D m b a p f e).
    rewrite (one_end f e) in hj. replace j with 0 by lia. reflexivity.
Qed.

Theorem named_law : NamedLaw.
Proof.
  intros w D m. destruct (swap_law w D m) as [x y].
  exact (conj (forced_names _ _ _ _ m x) (forced_names _ _ _ _ m y)).
Qed.

Definition endpoints (f : nat) := if (f=?0)||(f=?16) then 1 else 0.

Lemma pair_size p q (R : clear p q) : jointColumn p q=0.
Proof.
  unfold jointColumn,clear in *. induction R as [|x y xs ys e t ih].
  - reflexivity.
  - cbn. rewrite e. exact ih.
Qed.

Lemma common_cost w D b k (m : minimum w D) (s : separate w D b k) :
    leastCommon w D b k 2.
Proof.
  assert (ends_eq : sumRows endpoints=2) by reflexivity.
  assert (forced : forall a c, permitted w D b a -> permitted w D b c ->
           forall f, ends f -> jointColumn (a f) (c f)=1).
  { intros a c p q f e. unfold jointColumn.
    rewrite (extreme_law _ _ m b a p f e),(extreme_law _ _ m b c q f e). reflexivity. }
  split.
  - intros a c p q. rewrite <- ends_eq. unfold shared,sumRows. apply sums. intros f hf.
    unfold endpoints. destruct ((f=?0)||(f=?16)) eqn:E; [|lia].
    rewrite orb_true_iff,!Nat.eqb_eq in E. now rewrite (forced a c p q f E).
  - destruct s as [a [c [p [q [na [nc z]]]]]].
    exists a,c. split; [exact p|]. split;[exact q|]. split;[exact na|]. split;[exact nc|].
    rewrite <- ends_eq. unfold shared. apply sumSame.
    intros f hf. unfold endpoints. destruct ((f=?0)||(f=?16)) eqn:E.
    + rewrite orb_true_iff,!Nat.eqb_eq in E. exact (forced a c p q f E).
    + rewrite orb_false_iff,!Nat.eqb_neq in E.
      destruct (z f hf) as [[hit _]|[_ clean]]; [unfold ends in hit;lia|exact (pair_size _ _ clean)].
Qed.

Theorem overlap_law : OverlapLaw.
Proof.
  intros w D m. destruct (swap_law w D m) as [F T].
  exact (conj (common_cost _ _ free _ m F) (common_cost _ _ capped _ m T)).
Qed.
