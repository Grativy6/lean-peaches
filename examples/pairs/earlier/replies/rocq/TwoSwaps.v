From Stdlib Require Import Arith ZArith List Permutation Lia.
Require Import Twins Prices Inventory Feeds Sharp EveryChange Messages Neighbors Triple Supply Subset.
Open Scope nat_scope.
Definition allN(p:nat->Prop):=forall n,p n.
Definition allI(p:Z->Prop):=forall x,p x.
Definition allF(p:Feed->Prop):=forall f,p f.
Definition allR(p:Row->Prop):=forall r,p r.
Definition implies(a b:Prop):=a->b.
Definition both(a b:Prop):=a /\ b.
Definition either(a b:Prop):=a \/ b.
Definition iffP(a b:Prop):=a<->b.
Definition eqN(a b:nat):=a=b.
Definition eqI(a b:Z):=a=b.
Definition neN(a b:nat):=a<>b.
Definition ltN(a b:nat):=a<b.
Definition leN(a b:nat):=a<=b.
Definition ltI(a b:Z):=(a<b)%Z.
Definition leI(a b:Z):=(a<=b)%Z.
Definition plus:=Z.add.
Definition next:=S.
Definition same(r s:Row):=Permutation r s.
Definition negOne:=(-1)%Z.
Definition two:=2%Z.
Definition one:=1%Z.
Definition zeroI:=0%Z.
Definition four:=4%Z.
Definition threeI:=3%Z.
Definition deny(p:Prop):=~p.
Definition delta:=Prices.log.
Definition contains(r:Row)x:=In x r.
Definition nonempty(r:Row):=r<>nil.
Definition half(x:Z):=(x/2)%Z.

Definition ReplyLaw : Prop :=
allN (fun n =>
  implies (leN 3 n)
  (both (Valid (before n))
    (both (Valid (after n))
    (both (Best (net 4 (before n)) 1)
    (both (Best (net 4 (after n)) n)
    (both (ltN 1 n)
    (both (eqI (net 4 (before n) 1) two)
    (both (eqI (net 4 (after n) n) one)
    (allN (fun t =>
  ltI (net 4 (after n) t) (net 4 (before n) 1)))))))))))
.
Definition DirectionLaw : Prop :=
allN (fun c => allF (fun f => allN (fun i => allN (fun a => allN (fun b =>
  implies (Best (net c f) a)
  (implies (Best (net c (swap f i)) b)
  (implies (neN a b)
  (either (both (eqN a (next i)) (ltI (net c (swap f i) b) (net c f a)))
    (both (eqN b (next i)) (ltI (net c f a) (net c (swap f i) b)))))))))))
.
Definition ReflectLaw : Prop :=
allN (fun c => allF (fun f => allN (fun i =>
  eqI (plus (net c f (next i)) (net c (swap f i) (next i))) (plus (net c f i) (net c f (next (next i)))))))
.
Definition NeighborsLaw : Prop :=
allN (fun c => allF (fun f => allN (fun i => allN (fun j =>
  implies (apart i j)
  (both (pulse (net c f) (net c (edit f i j)) i)
    (pulse (net c (edit f i j)) (net c f) j))))))
.
Definition LimitsLaw : Prop :=
allN (fun c => allF (fun f => allN (fun i => allN (fun j =>
  implies (apart i j)
  (implies (Best (net c f) (next i))
  (implies (Best (net c (edit f i j)) (next j))
  (both (leI two (dropAt (net c f) (net c (edit f i j)) i))
    (both (leI two (dropAt (net c (edit f i j)) (net c f) j))
    (within (dropAt (net c f) (net c (edit f i j)) i) (dropAt (net c (edit f i j)) (net c f) j) (outcome (net c f) (net c (edit f i j)) i j))))))))))
.
Definition ObservedLaw : Prop :=
allN (fun c => allF (fun f => allN (fun i => allN (fun j => allI (fun d => allI (fun h =>
  implies (apart i j)
  (implies (Best (net c f) (next i))
  (implies (Best (net c (edit f i j)) (next j))
  (implies (delta (net c f) (net c (edit f i j)) i j d h)
  (within d h (outcome (net c f) (net c (edit f i j)) i j)))))))))))
.
Definition StockLaw : Prop :=
allI (fun d => allI (fun h => allI (fun w =>
  implies (leI two d)
  (implies (leI two h)
  (implies (within d h w)
  (both (same (gross (toll d h) (original d h w)) (gross (toll d h) (stock d h)))
    (same (gross (toll d h) (revised d h w)) (gross (toll d h) (stock d h)))))))))
.
Definition SwapLaw : Prop :=
allI (fun d => allI (fun h => allI (fun w => allN (fun t =>
  eqI (finish d h w t) (book (toll d h) (revised d h w) t)))))
.
Definition ValidLaw : Prop :=
allI (fun d => allI (fun h => allI (fun w =>
  implies (leI two d)
  (implies (leI two h)
  (implies (within d h w)
  (both (Valid (start d h w))
    (Valid (finish d h w))))))))
.
Definition LogLaw : Prop :=
allI (fun d => allI (fun h => allI (fun w =>
  delta (old d h w) (new d h w) 1 4 d h)))
.
Definition WinnersLaw : Prop :=
allI (fun d => allI (fun h => allI (fun w =>
  implies (leI two d)
  (implies (leI two h)
  (implies (within d h w)
  (both (Best (old d h w) 2)
    (Best (new d h w) 5)))))))
.
Definition ValuesLaw : Prop :=
allI (fun d => allI (fun h => allI (fun w =>
  both (eqI (old d h w 2) (plus one (half d)))
    (eqI (new d h w 5) (plus (plus one (half d)) w)))))
.
Definition SharpLaw : Prop :=
allI (fun d => allI (fun h => allI (fun w =>
  iffP (possible d h w) (both (leI two d)
    (both (leI two h)
    (within d h w))))))
.
Definition ThreeLaw : Prop :=
allI (fun w =>
  iffP (possible four four w) (either (eqI w negOne) (either (eqI w zeroI) (eqI w one))))
.
Definition SceneLaw : Prop :=
allI (fun d => allI (fun h => allI (fun w =>
  implies (leI two d)
  (implies (leI two h)
  (implies (within d h w)
  (Scene d h (toll d h) 1 4 (original d h w) w))))))
.
Definition ExtraLaw : Prop :=
allI (fun d => allI (fun h => allN (fun c => allN (fun i => allN (fun j => allR (fun r => allI (fun w =>
  implies (Scene d h c i j r w)
  (eqI (changeAt h c i j r) w))))))))
.
Definition RoundLaw : Prop :=
allI (fun d => allI (fun h => allN (fun c => allN (fun i => allN (fun j => allR (fun r => allI (fun w =>
  implies (Scene d h c i j r w)
  (both (ltN (send d h c i j r) (count d h))
    (eqI (decode d (send d h c i j r)) w)))))))))
.
Definition EnoughLaw : Prop :=
allI (fun d => allI (fun h => allN (fun m =>
  implies (leN (count d h) m)
  (usable d h m (send d h)))))
.
Definition PriceLaw : Prop :=
allI (fun d => allI (fun h => allN (fun m =>
  implies (leI two d)
  (implies (leI two h)
  (iffP (priced d h m) (leN (count d h) m))))))
.
Definition BlockedLaw : Prop :=
allN (fun c => allF (fun f => allN (fun i => allN (fun j =>
  implies (touch i j)
  (implies (Best (net c f) (next i))
  (deny (Best (net c (edit f i j)) (next j))))))))
.
Definition ReverseLaw : Prop :=
allN (fun c => allF (fun f => allN (fun i => allN (fun j => allI (fun d => allI (fun h =>
  implies (touch i j)
  (implies (Best (net c f) (next i))
  (implies (Best (net c (edit f j i)) (next j))
  (implies (delta (net c f) (net c (edit f j i)) i j d h)
  (wide d h (outcome (net c f) (net c (edit f j i)) i j)))))))))))
.
Definition TouchLaw : Prop :=
allI (fun d => allI (fun h => allI (fun w =>
  implies (leI one d)
  (implies (leI one h)
  (iffP (touching d h w) (wide d h w))))))
.
Definition SplitLaw : Prop :=
both (touching threeI threeI negOne) (deny (possible threeI threeI negOne))
.
Definition BankLaw : Prop :=
allN (fun c => allR (fun r => allI (fun w =>
  implies (contains r w)
  (same (chosen c r w) (supply c r)))))
.
Definition CeilingLaw : Prop :=
allN (fun c => allR (fun r => allN (fun t =>
  implies (interior c r)
  (leI (value c (padding c r) t) zeroI))))
.
Definition ReachLaw : Prop :=
allN (fun c => allR (fun r => allI (fun w =>
  implies (interior c r)
  (implies (contains r w)
  (support c r w)))))
.
Definition SetLaw : Prop :=
allN (fun c => allR (fun r => allI (fun w =>
  implies (ltN 0 c)
  (implies (interior c r)
  (implies (nonempty r)
  (iffP (support c r w) (contains r w)))))))
.

Theorem reply_law : ReplyLaw.
Proof. exact Twins.one_more_reply. Qed.
Theorem direction_law : DirectionLaw.
Proof. exact Twins.direction. Qed.
Theorem reflect_law : ReflectLaw.
Proof. exact Prices.reflect. Qed.
Theorem neighbors_law : NeighborsLaw.
Proof. exact Prices.pulses. Qed.
Theorem limits_law : LimitsLaw.
Proof. exact Prices.limit. Qed.
Theorem observed_law : ObservedLaw.
Proof. exact Prices.fromLog. Qed.
Theorem stock_law : StockLaw.
Proof. exact Sharp.inventory. Qed.
Theorem swap_law : SwapLaw.
Proof. exact Sharp.actual. Qed.
Theorem valid_law : ValidLaw.
Proof. exact Sharp.feasible. Qed.
Theorem log_law : LogLaw.
Proof. exact Sharp.exactLog. Qed.
Theorem winners_law : WinnersLaw.
Proof. exact EveryChange.winners. Qed.
Theorem values_law : ValuesLaw.
Proof. exact (fun d h w => conj (proj1(proj2(proj2(scores d h w)))) (proj2(proj2(proj2(proj2(proj2(proj2(proj2(scores d h w))))))))). Qed.
Theorem sharp_law : SharpLaw.
Proof. exact EveryChange.sharp. Qed.
Theorem three_law : ThreeLaw.
Proof. exact EveryChange.three. Qed.
Theorem scene_law : SceneLaw.
Proof. exact Messages.realized. Qed.
Theorem extra_law : ExtraLaw.
Proof. exact Messages.predict. Qed.
Theorem round_law : RoundLaw.
Proof. exact Messages.roundTrip. Qed.
Theorem enough_law : EnoughLaw.
Proof. exact Messages.enough. Qed.
Theorem price_law : PriceLaw.
Proof. exact Messages.price. Qed.
Theorem blocked_law : BlockedLaw.
Proof. exact Neighbors.firstGone. Qed.
Theorem reverse_law : ReverseLaw.
Proof. exact Neighbors.touchBound. Qed.
Theorem touch_law : TouchLaw.
Proof. exact Triple.touchPrice. Qed.
Theorem split_law : SplitLaw.
Proof. exact Triple.exception. Qed.
Theorem bank_law : BankLaw.
Proof. exact Supply.uses. Qed.
Theorem ceiling_law : CeilingLaw.
Proof. exact Supply.ceiling. Qed.
Theorem reach_law : ReachLaw.
Proof. exact Subset.witness. Qed.
Theorem set_law : SetLaw.
Proof. exact Subset.arbitrary. Qed.
