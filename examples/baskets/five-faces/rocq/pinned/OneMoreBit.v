From Stdlib Require Import Arith Lia Bool List Sorting.Permutation.
Import ListNotations.
Require Import RunNames LineItems BlindTables SecondPeak.

Definition eight : nat := 8.
Definition thirtySeven : nat := 37.
Definition fiftyOne : nat := 51.
Definition fill (n:nat) : Row := repeat 2 n.

Definition Fits : Row -> Row -> Row -> nat -> nat -> Prop :=
fun r s v h j => both (Origin r s v) (Ridge v h j)
.

Definition Feasible : nat -> nat -> nat -> Prop :=
fun h j m => someRow (fun r => someRow (fun s => someRow (fun v =>
  both (Fits r s v h j) (eqN (timesAll r) m))))
.

Definition Face : nat -> nat -> nat -> nat -> nat -> Prop :=
fun h j m c p => both (leN two c)
  (both (eqN h (Crown m c p)) (eqN h (addN j (Step m p))))
.

Definition Shape : nat -> nat -> nat -> nat -> Prop :=
fun h j m a => both (ltN zero m)
 (either (both (eqN a two) (both (eqN h (times m two)) (eqN j zero)))
  (either (someN (fun c => both (eqN a (Span c zero)) (Face h j m c zero)))
          (someN (fun d => both (eqN a (Span d one)) (Face h j m d one)))))
.

Definition Options : nat -> nat -> nat -> Prop :=
fun h j m => someN (fun a => Shape h j m a)
.

Definition Overlap : nat -> nat -> Prop :=
fun c d => both (leN two c)
  (both (leN two d) (eqN (times two (times c c)) (times d (successor d))))
.

Definition Tie : nat -> nat -> Prop :=
fun h j => someN (fun m => someN (fun n =>
    both (ltN n m) (both (Feasible h j m) (Feasible h j n))))
.

Definition Criterion : nat -> nat -> Prop :=
fun h j => someN (fun c => someN (fun d => someN (fun n =>
    both (Overlap c d) (both (ltN zero n)
      (both (eqN h (times (times n two) (times c c))) (eqN h (addN j (times n two))))))))
.

Definition Bridge : nat -> nat -> nat -> nat -> nat -> nat -> Prop :=
fun m n a b c d => both (Overlap c d)
   (both (eqN m (times n two)) (both (eqN a (Span c zero)) (eqN b (Span d one))))
.

Definition Spare : nat -> Row :=
fun a => push a (push two (push two blank))
.

Definition Mail : Row -> Row -> Row :=
fun r s => Sheet lit (timesAll r) s
.

Definition MatchSize : Row -> Row -> Row -> Row -> Row -> Row -> Prop :=
fun r s v t u w => both (Origin r s v) (both (Origin t u w)
  (both (ltN (timesAll t) (timesAll r))
    (both (Ridge w (high v) (below v (high v))) (eqN (Drawers r s) (Drawers t u)))))
.

Definition MatchAll : Row -> Row -> Row -> Row -> Row -> Row -> Prop :=
fun r s v t u w => both (MatchSize r s v t u w) (SameWindow v w)
.

Definition Small : Row -> nat :=
fun r => minus (mass r) (total r)
.

Definition Edge : nat -> nat :=
fun c => addN (times eight c) three
.

Definition FillFactor : nat -> nat -> nat :=
fun c d => minus (times two c) d
.

Definition River : nat -> Row :=
fun c => push two (push (Span c zero) (push (Span c zero) blank))
.

Definition Hill : nat -> nat -> Row :=
fun c d => push (FillFactor c d) (push (FillFactor c d) (push (Span d one) blank))
.

Definition Stone : Row :=
push four blank
.

Definition SouthRow : Row :=
push two (push two (push two (push three (push eleven blank))))
.

Definition EastRow : Row :=
Spare sixteen
.

Definition SmallPair : nat -> Prop :=
fun n => someRow (fun r => someRow (fun s => someRow (fun v =>
    someRow (fun t => someRow (fun u => someRow (fun w =>
      both (MatchSize r s v t u w) (eqN (Drawers r s) n)))))))
.

Definition FullPair : nat -> Prop :=
fun n => someRow (fun r => someRow (fun s => someRow (fun v =>
    someRow (fun t => someRow (fun u => someRow (fun w =>
      both (MatchAll r s v t u w) (eqN (Drawers r s) n)))))))
.

Definition FirstNext : nat -> nat -> nat :=
fun c d => successor (addN (times three c) (times two d))
.

Definition OtherNext : nat -> nat -> nat :=
fun c d => successor (addN (times four c) (times three d))
.

Definition Entire : nat -> nat -> nat -> Prop :=
fun h j m => allN (fun n => someRow (fun r => someRow (fun s => someRow (fun v =>
  both (Fits r s v h j) (both (eqN (timesAll r) m) (ltN n (Drawers r s)))))))
.

Definition WestFill : nat -> nat -> nat :=
fun c d => addN (minus d c) two
.

Definition Lime : nat -> nat -> Row :=
fun c d => push (Span c zero) (push (WestFill c d) (push (WestFill c d) blank))
.

Definition Plum : nat -> Row :=
fun d => Spare (Span d one)
.

Definition LowEdge : nat -> nat :=
fun d => addN (times four d) five
.

Definition OnePart : Row :=
push two blank
.

Definition Delta : nat -> nat -> nat :=
fun h j => minus h j
.

Definition Band : nat -> nat -> nat -> nat -> Prop :=
fun h m c p => both (leN (Crown m c p) h) (ltN h (Crown m (successor c) p))
.

Definition Brackets : nat -> nat -> nat -> nat -> Prop :=
fun h j c d => implies (ltN j h)
   (both (Band h (Delta h j) c zero)
    (implies (eqN h (addN j (times (ratio (Delta h j) two) two)))
       (Band h (ratio (Delta h j) two) d one)))
.

Definition SquareOK : nat -> nat -> nat -> bool :=
fun h j c => andB (atLeast h (successor j))
  (andB (atLeast c two) (sameN h (Crown (Delta h j) c zero)))
.

Definition TriangleOK : nat -> nat -> nat -> bool :=
fun h j d => andB (atLeast h (successor j))
 (andB (sameN h (addN j (times (ratio (Delta h j) two) two)))
   (orB (sameN j zero)
     (andB (atLeast d two) (sameN h (Crown (ratio (Delta h j) two) d one)))))
.

Definition Allows : nat -> nat -> nat -> nat -> nat -> Prop :=
fun h j c d m => either
   (both (eqB (SquareOK h j c) lit) (eqN m (Delta h j)))
   (both (eqB (TriangleOK h j d) lit) (eqN m (ratio (Delta h j) two)))
.

Definition ObserverLaw : Prop :=
allRows (fun r => allRows (fun s => allRows (fun v => allN (fun h => allN (fun j =>
  implies (Fits r s v h j) (Shape h j (timesAll r) (high s)))))))
.

Definition ReverseLaw : Prop :=
allRows (fun r => allRows (fun s => allRows (fun v => allN (fun h => allN (fun j =>
  implies (Origin r s v) (implies (Shape h j (timesAll r) (high s)) (Ridge v h j)))))))
.

Definition RealizeLaw : Prop :=
allN (fun h => allN (fun j => allN (fun m => allN (fun a =>
  implies (Shape h j m a)
  (both (Fits (Partner m) (Spare a) (Mail (Partner m) (Spare a)) h j)
    (eqN (timesAll (Partner m)) m))))))
.

Definition ScaleMenuLaw : Prop :=
allN (fun h => allN (fun j => allN (fun m =>
  iffP (Feasible h j m) (Options h j m))))
.

Definition BridgeLaw : Prop :=
allN (fun h => allN (fun j => allN (fun m => allN (fun n => allN (fun a => allN (fun b =>
  implies (Shape h j m a) (implies (Shape h j n b)
   (implies (ltN n m) (someN (fun c => someN (fun d => Bridge m n a b c d)))))))))))
.

Definition TieLaw : Prop :=
allN (fun h => allN (fun j =>
  iffP (Tie h j) (Criterion h j)))
.

Definition FundamentalLaw : Prop :=
allN (fun c => allN (fun d =>
  implies (Overlap c d) (both (leN six c) (leN eight d))))
.

Definition SeparateLaw : Prop :=
allRows (fun r => allRows (fun s => allRows (fun v => allRows (fun t => allRows (fun u => allRows (fun w => allN (fun h => allN (fun j =>
  implies (Fits r s v h j) (implies (Fits t u w h j)
   (implies (ltN (timesAll t) (timesAll r)) (deny (eqB (Twin v) (Twin w)))))))))))))
.

Definition SlipLaw : Prop :=
allRows (fun r => allRows (fun s => allRows (fun v =>
  implies (Origin r s v) (eqN (total v) (mass s)))))
.

Definition WeightBoundLaw : Prop :=
allRows (fun s => allN (fun a =>
  implies (allN (fun x => implies (has x s) (leN two x)))
  (leN (addN (times two (total s)) (times (hits s a) (minus a two))) (mass s))))
.

Definition SmallEvenLaw : Prop :=
allRows (fun r => allRows (fun t =>
  implies (allN (fun x => implies (has x r) (leN two x)))
  (implies (allN (fun x => implies (has x t) (leN two x)))
    (implies (eqN (timesAll r) (times (timesAll t) two))
      (implies (ltN (Small r) three) (ltN (Small t) (Small r)))))))
.

Definition SharedLaw : Prop :=
allRows (fun r => allRows (fun s => allRows (fun v => allRows (fun t => allRows (fun u => allRows (fun w => allN (fun c => allN (fun d =>
  implies (MatchSize r s v t u w)
   (implies (Bridge (timesAll r) (timesAll t) (high s) (high u) c d)
     (leN (addN (times four d) five) (Drawers r s)))))))))))
.

Definition FullLaw : Prop :=
allRows (fun r => allRows (fun s => allRows (fun v => allRows (fun t => allRows (fun u => allRows (fun w => allN (fun c => allN (fun d =>
  implies (MatchAll r s v t u w)
   (implies (Bridge (timesAll r) (timesAll t) (high s) (high u) c d)
     (leN (Edge c) (Drawers r s)))))))))))
.

Definition SmallestLaw : Prop :=
allN (fun n =>
  implies (SmallPair n) (leN thirtySeven n))
.

Definition FullMinimumLaw : Prop :=
allN (fun n =>
  implies (FullPair n) (leN fiftyOne n))
.

Definition SmallHitLaw : Prop :=
SmallPair thirtySeven
.

Definition ConstructLaw : Prop :=
allN (fun c => allN (fun d =>
  implies (Overlap c d)
  (both (MatchAll Wings (River c) (Mail Wings (River c))
          Stone (Hill c d) (Mail Stone (Hill c d)))
    (eqN (Drawers Wings (River c)) (Edge c)))))
.

Definition SharpLaw : Prop :=
allN (fun c => allN (fun d =>
  implies (Overlap c d) (FullPair (Edge c))))
.

Definition FiftyOneLaw : Prop :=
FullPair fiftyOne
.

Definition RenewLaw : Prop :=
allN (fun c => allN (fun d =>
  implies (Overlap c d) (both (Overlap (FirstNext c d) (OtherNext c d))
   (both (ltN c (FirstNext c d)) (ltN d (OtherNext c d))))))
.

Definition LargerLaw : Prop :=
allN (fun n =>
  someN (fun c => someN (fun d => both (Overlap c d)
   (both (ltN n (Edge c)) (FullPair (Edge c))))))
.

Definition NoCapLaw : Prop :=
allN (fun h => allN (fun j => allN (fun m =>
  implies (Feasible h j m) (Entire h j m))))
.

Definition SmallReachLaw : Prop :=
allN (fun c => allN (fun d =>
  implies (Overlap c d)
  (both (MatchSize OnePart (Lime c d) (Mail OnePart (Lime c d))
         blank (Plum d) (Mail blank (Plum d)))
    (both (Bridge (timesAll OnePart) (timesAll blank) (high (Lime c d)) (high (Plum d)) c d)
      (eqN (Drawers OnePart (Lime c d)) (LowEdge d))))))
.

Definition LargeReachLaw : Prop :=
allN (fun c => allN (fun d =>
  implies (Overlap c d)
  (Bridge (timesAll Wings) (timesAll Stone) (high (River c)) (high (Hill c d)) c d)))
.

Definition LocateLaw : Prop :=
allN (fun h => allN (fun m => allN (fun c => allN (fun p => allN (fun x =>
  implies (ltN zero m) (implies (Band h m c p) (implies (eqN h (Crown m x p)) (eqN x c))))))))
.

Definition ReportLaw : Prop :=
allN (fun h => allN (fun j => allN (fun c => allN (fun d => allN (fun m =>
  implies (Brackets h j c d) (iffP (Feasible h j m) (Allows h j c d m)))))))
.

Definition AskLaw : Prop :=
allN (fun h => allN (fun j => allN (fun c => allN (fun d =>
  implies (Brackets h j c d)
   (iffP (Tie h j) (both (eqB (SquareOK h j c) lit) (eqB (TriangleOK h j d) lit)))))))
.

Definition DirectionLaw : Prop :=
allN (fun h => allN (fun j => allRows (fun r => allRows (fun s => allRows (fun v =>
  implies (Tie h j) (implies (Fits r s v h j)
    (both (iffP (eqB (Twin v) off) (eqN (timesAll r) (Delta h j)))
          (iffP (eqB (Twin v) lit) (eqN (timesAll r) (ratio (Delta h j) two))))))))))
.



Lemma first_aux (r:Row) (p:0<length r) : In (high r) r.
Proof. apply high_in,p. Qed.

Lemma ready r s v (o:Origin r s v) : Admits (timesAll r) s v.
Proof. exact (from_office _ _ _ o). Qed.

Lemma max_ok r s v (o:Origin r s v) : 2<=high s.
Proof. exact (proj1 (proj2 (proj1 o)) _ (first_aux s (proj1 (proj2 (ready _ _ _ o))))). Qed.

Lemma step_bound m c p (hp:p<=1) (hc:2<=c) :
    Step m p<=Crown m c p.
Proof.
  unfold Step,Crown,times,addN,successor. apply Nat.mul_le_mono_l. nia.
Qed.

Lemma ridge_face r s v c p h j (o:Origin r s v)
    (e:high s=Span c p) (hc:2<=c) (hp:p<=1) :
    Ridge v h j <-> Face h j (timesAll r) c p.
Proof.
  destruct (peak_law _ _ _ c p (ready _ _ _ o) hc hp e) as [[x y] _].
  pose proof (step_bound (timesAll r) _ _ hp hc).
  unfold eqN in x,y. unfold Ridge,Face,both,eqN,leN,two,addN.
  rewrite x in y. rewrite x,y. unfold Shelf,minus. lia.
Qed.

Theorem observer_law : ObserverLaw.
Proof.
  intros r s v h j [o z]. split;[exact (proj1 (proj1 (ready _ _ _ o)))|].
  pose proof (max_ok _ _ _ o) as g.
  destruct (Nat.eq_dec (high s) 2) as [k|k].
  - left. destruct (flat_law _ _ _ (ready _ _ _ o) k) as [x y].
    exact (conj k (conj (eq_trans (eq_sym (proj1 z)) x) (eq_trans (eq_sym (proj2 z)) y))).
  - right. pose proof (Nat.div_mod (high s) 2 ltac:(lia)).
    pose proof (Nat.mod_upper_bound (high s) 2 ltac:(lia)).
    destruct (Nat.eq_dec (high s mod 2) 1) as [d|d].
    + set (c:=high s/2+1).
      assert (x:high s=Span c 0) by (unfold c,Span,minus,one,addN;lia).
      left. exists c. split;[exact x|].
      exact (proj1 (ridge_face _ _ _ _ _ h j o x ltac:(unfold c;lia) ltac:(lia)) z).
    + set (c:=high s/2).
      assert (x:high s=Span c 1) by (unfold c,Span,minus,one,addN;lia).
      right. exists c. split;[exact x|].
      exact (proj1 (ridge_face _ _ _ _ _ h j o x ltac:(unfold c;lia) ltac:(lia)) z).
Qed.

Theorem reverse_law : ReverseLaw.
Proof.
  intros r s v h j o [_ [[f [q b]]|[[c [f z]]|[d [f z]]]]].
  - unfold eqN in q,b. rewrite q,b. exact (flat_law _ _ _ (ready _ _ _ o) f).
  - exact (proj2 (ridge_face _ _ _ c 0 h j o f (proj1 z) ltac:(lia)) z).
  - exact (proj2 (ridge_face _ _ _ d 1 h j o f (proj1 z) ltac:(lia)) z).
Qed.

Lemma factor_ok h j m a (x:Shape h j m a) : 2<=a.
Proof.
  destruct x as [_ [[e _]|[[c [e [t _]]]|[c [e [t _]]]]]];
    unfold eqN,Span,minus,addN,leN,two,one,zero in *;lia.
Qed.

Lemma made r s (ok:Valid r s) : Origin r s (Mail r s).
Proof. split;[exact ok|apply Permutation_refl]. Qed.

Theorem realize_law : RealizeLaw.
Proof.
  intros h j m a x. destruct (companion m (proj1 x)) as [k p].
  pose proof (factor_ok _ _ _ _ x) as e.
  assert (f:high (Spare a)=a).
  { change (Nat.max a 2=a). apply Nat.max_l,e. }
  assert (z:Valid (Partner m) (Spare a)).
  { split;[exact p|]. split;[|split;[apply Nat.le_refl|reflexivity]].
    change (forall i,In i [a;2;2]->2<=i). intros i [<-|[<-|[<-|[]]]];lia. }
  pose proof (made _ _ z) as o.
  split;[split;[exact o|]|exact k]. apply (reverse_law _ _ _ h j o).
  rewrite k,f. exact x.
Qed.

Theorem scale_menu_law : ScaleMenuLaw.
Proof.
  intros h j m. split.
  - intros [r [s [v [w e]]]]. unfold eqN in e. subst m.
    exists (high s). exact (observer_law _ _ _ _ _ w).
  - intros [a x]. exists (Partner m),(Spare a),(Mail (Partner m) (Spare a)).
    exact (realize_law h j m a x).
Qed.

Lemma shape_gap h j m a (w:Shape h j m a) : h=j+m \/ h=j+2*m.
Proof.
  destruct w as [_ [[_ [x y]]|[[c [_ [_ [_ z]]]]|[d [_ [_ [_ z]]]]]]];
    unfold eqN,Step,times,addN,zero,two,one,successor in *;lia.
Qed.

Lemma high_square h j m a (w:Shape h j m a) (q:h=j+m) :
    exists c, 2<=c /\ a=Span c 0 /\ h=m*(c*c).
Proof.
  destruct w as [p [[_ [x y]]|[[c [e [k [f _]]]]|[d [_ [_ [_ z]]]]]]].
  - change (0<m) in p. change (h=m*2) in x. change (j=0) in y. lia.
  - exists c. change (h=m*(c*(c+0))) in f. rewrite Nat.add_0_r in f. exact (conj k (conj e f)).
  - change (0<m) in p. change (h=j+m*2) in z. lia.
Qed.

Lemma high_triangle h j n b (w:Shape h j n b) (q:h=j+2*n) (r:0<j) :
    exists d, 2<=d /\ b=Span d 1 /\ h=n*(d*(d+1)).
Proof.
  destruct w as [p [[_ [_ y]]|[[c [_ [_ [_ z]]]]|[d [e [k [f _]]]]]]].
  - change (j=0) in y. lia.
  - change (0<n) in p. change (h=j+n*1) in z. lia.
  - exists d. exact (conj k (conj e f)).
Qed.

Lemma align h j m n a b (x:Shape h j m a) (y:Shape h j n b) (p:n<m) :
    exists c d, Bridge m n a b c d /\ h=m*(c*c) /\ h=j+m.
Proof.
  pose proof (shape_gap _ _ _ _ x) as k.
  pose proof (shape_gap _ _ _ _ y) as l.
  assert (n0:0<n) by exact (proj1 y).
  assert (e:m=n*2) by lia. assert (s:h=j+m) by lia.
  destruct (high_square _ _ _ _ x s) as [c [hc [ha f]]].
  assert (g:m*(2*2)<=m*(c*c)) by (apply Nat.mul_le_mono_l;nia).
  assert (jp:0<j) by lia.
  destruct (high_triangle _ _ _ _ y ltac:(lia) jp) as [d [hd [hb z]]].
  assert (eq:n*(2*(c*c))=n*(d*(d+1))) by (rewrite Nat.mul_assoc,<-e,<-f,z;reflexivity).
  apply Nat.mul_cancel_l in eq;[|lia].
  rewrite Nat.add_1_r in eq.
  exists c,d. split;[|split;assumption].
  exact (conj (conj hc (conj hd eq)) (conj e (conj ha hb))).
Qed.

Theorem bridge_law : BridgeLaw.
Proof.
  intros h j m n a b x y p. destruct (align _ _ _ _ _ _ x y p) as [c [d [f _]]].
  exists c,d. exact f.
Qed.

Theorem tie_law : TieLaw.
Proof.
  intros h j. split.
  - intros [m [n [p [x y]]]].
    destruct (proj1 (scale_menu_law h j m) x) as [a e].
    destruct (proj1 (scale_menu_law h j n) y) as [b f].
    destruct (align _ _ _ _ _ _ e f p) as [c [d [[t [z _]] [l r]]]].
    unfold eqN in z. subst m. exists c,d,n. exact (conj t (conj (proj1 f) (conj l r))).
  - intros [c [d [n [[hc [hd t]] [p [x y]]]]]].
    change (0<n) in p. change (h=n*2*(c*c)) in x.
    change (2*(c*c)=d*S d) in t. change (h=j+n*2) in y.
    assert (k:h=n*(d*(d+1))) by (rewrite x,<-Nat.mul_assoc,t,Nat.add_1_r;reflexivity).
    exists (n*2),n. split;[unfold ltN;lia|]. split;apply (proj2 (scale_menu_law _ _ _)).
    + exists (Span c 0). split;[change (0<n*2);lia|]. right;left. exists c.
      split;[reflexivity|]. split;[exact hc|]. split;
       [change (h=n*2*(c*(c+0)));rewrite Nat.add_0_r;exact x|change (h=j+n*2*1);lia].
    + exists (Span d 1). split;[exact p|]. right;right. exists d.
      exact (conj eq_refl (conj hd (conj k y))).
Qed.

Lemma small_square c d (t:2*(c*c)=d*(d+1)) k
    (l:k*(k+1)<2*(c*c)) (u:2*(c*c)<(k+1)*(k+2)) : False.
Proof. destruct (Nat.le_gt_cases d k);nia. Qed.

Theorem fundamental_law : FundamentalLaw.
Proof.
  intros c d [a [b t]].
  change (2<=c) in a. change (2*(c*c)=d*S d) in t. rewrite <- (Nat.add_1_r d) in t.
  assert (f:6<=c).
  { assert (z:c=2 \/ c=3 \/ c=4 \/ c=5 \/ 6<=c) by lia.
    destruct z as [z|[z|[z|[z|z]]]];[subst c|subst c|subst c|subst c|exact z];exfalso.
    - apply (small_square _ _ t 2);lia.
    - apply (small_square _ _ t 3);lia.
    - apply (small_square _ _ t 5);lia.
    - apply (small_square _ _ t 6);lia. }
  split;[exact f|]. change (8<=d). nia.
Qed.

Theorem separate_law : SeparateLaw.
Proof.
  intros r s v t u w h j [a [l b]] [q [k d]] p z.
  pose proof (proj1 (necessity_law r s v a)) as e.
  pose proof (proj1 (necessity_law t u w q)) as f.
  unfold eqN,eqB,ltN in *. unfold ReadScale in e,f.
  rewrite b,l,z in e. rewrite d,k in f. lia.
Qed.

Lemma raw_length m s : length (Sheet lit m s)=mass s.
Proof.
  induction s as [|a t ih];[reflexivity|].
  change (length (Strip lit m a++Sheet lit m t)=a+mass t).
  assert (l:length (Strip lit m a)=a) by exact (length_law lit m a).
  rewrite length_app,l,ih. reflexivity.
Qed.

Theorem slip_law : SlipLaw.
Proof.
  intros r s v h. exact (eq_trans (Permutation_length (proj2 h)) (raw_length _ _)).
Qed.

Theorem weight_bound_law : WeightBoundLaw.
Proof.
  intros s a u. change (forall x, In x s -> 2<=x) in u.
  change (2*length s+hits s a*(a-2)<=mass s).
  induction s as [|b t ih];[cbn;lia|].
  pose proof (u b (or_introl eq_refl)) as k.
  specialize (ih (fun x h=>u x (or_intror h))).
  assert (f:hits (b::t) a=hits t a+(if Nat.eq_dec b a then 1 else 0)).
  { unfold hits. cbn [count_occ]. destruct (Nat.eq_dec b a);lia. }
  rewrite f. cbn [length mass]. destruct (Nat.eq_dec b a);nia.
Qed.

Lemma enough_mass (s:Row) (h:forall x, In x s->2<=x) : 2*length s<=mass s.
Proof.
  pose proof (weight_bound_law s 2 h) as f.
  change (2*length s+hits s 2*(2-2)<=mass s) in f. lia.
Qed.

Lemma small_rule (r:Row) (h:forall x, In x r->2<=x) (e:Small r<3) m
    (q:timesAll r=m*2) : m=Small r.
Proof.
  pose proof (enough_mass _ h) as b.
  unfold Small,minus,total in *. destruct r as [|a t].
  - change (1=m*2) in q. lia.
  - pose proof (h a (or_introl eq_refl)) as u.
    destruct t as [|z w].
    + cbn [mass length timesAll] in *. lia.
    + pose proof (h z (or_intror (or_introl eq_refl))) as v.
      destruct w as [|y w].
      * cbn [length mass timesAll] in e,q|-*. assert (a=2) by lia. subst a. lia.
      * cbn [length] in b,e. lia.
Qed.

Theorem small_even_law : SmallEvenLaw.
Proof.
  intros r t h p q e.
  pose proof (small_rule r h e (timesAll t) q) as k.
  assert (l:Small t<=timesAll t-1) by exact (proj1 (product_law t p)).
  assert (g:0<timesAll t) by (apply product_pos,p).
  change (Small t<Small r). lia.
Qed.

Lemma major r s v (o:Origin r s v) :
    3<=length s /\ 2*length s<=mass s /\ 0<hits s (high s).
Proof.
  split;[exact (proj1 (proj2 (proj2 (proj1 o))))|].
  split;[apply enough_mass;exact (proj1 (proj2 (proj1 o)))|].
  apply hit_yes,high_in. exact (proj1 (proj2 (ready _ _ _ o))).
Qed.

Lemma edge_cost r s v (o:Origin r s v) k
    (p:k<=hits s (high s)) : 2*length s+k*(high s-2)<=mass s.
Proof.
  pose proof (weight_bound_law s (high s) (proj1 (proj2 (proj1 o)))) as a.
  change (2*length s+hits s (high s)*(high s-2)<=mass s) in a.
  eapply Nat.le_trans;[|exact a]. apply Nat.add_le_mono_l,Nat.mul_le_mono_r,p.
Qed.

Lemma decomp r s : Drawers r s=2*Small r+(2*mass s-length s).
Proof. reflexivity. Qed.

Theorem shared_law : SharedLaw.
Proof.
  intros r s v t u w c d [a [b [_ [_ eq]]]] y.
  assert (du:high u=d+(d+1)-1) by exact (proj2 (proj2 (proj2 y))).
  assert (f:8<=d) by exact (proj2 (fundamental_law _ _ (proj1 y))).
  destruct (major _ _ _ b) as [l [z g]].
  pose proof (edge_cost _ _ _ b 1 g) as p.
  change (4*d+5<=Drawers r s). unfold eqN in eq. rewrite eq,decomp. lia.
Qed.

Lemma repeat_peak r s v t u w c d (e:MatchAll r s v t u w)
    (y:Bridge (timesAll r) (timesAll t) (high s) (high u) c d) :
    2<=hits s (high s).
Proof.
  destruct e as [[a [b _]] [_ [_ [_ eq]]]].
  assert (sc:high s=Span c 0) by exact (proj1 (proj2 (proj2 y))).
  assert (du:high u=Span d 1) by exact (proj2 (proj2 (proj2 y))).
  destruct (peak_law _ _ _ c 0 (ready _ _ _ a) (proj1 (proj1 y)) ltac:(unfold leN,one;lia) sc) as [[x _] [q _]].
  destruct (peak_law _ _ _ d 1 (ready _ _ _ b) (proj1 (proj2 (proj1 y))) ltac:(apply Nat.le_refl) du)
    as [[z _] [k _]].
  unfold eqN in eq,x,z,q,k. unfold times,successor in q,k.
  pose proof (proj2 (proj2 (major _ _ _ b))) as f.
  rewrite x,z,q,k,<-sc,<-du in eq. lia.
Qed.

Theorem full_law : FullLaw.
Proof.
  intros r s v t u w c d e y.
  destruct (proj1 e) as [a [b [_ [_ eq]]]].
  assert (f:6<=c) by exact (proj1 (fundamental_law _ _ (proj1 y))).
  assert (g:high s=c+(c+0)-1) by exact (proj1 (proj2 (proj2 y))).
  pose proof (edge_cost _ _ _ a 2 (repeat_peak _ _ _ _ _ _ _ _ e y)) as p.
  pose proof (proj1 (major _ _ _ b)) as l. pose proof (proj1 (major _ _ _ a)) as k.
  assert (o: length s mod 2=1).
  { apply Nat.eqb_eq. exact (proj2 (proj2 (proj2 (proj1 a)))). }
  assert (x:length v=mass s) by exact (slip_law _ _ _ a).
  assert (z:length w=mass u) by exact (slip_law _ _ _ b).
  assert (q:length v=length w) by exact (proj1 (proj2 e)).
  unfold eqN in eq. rewrite !decomp in eq.
  change (8*c+3<=Drawers r s). rewrite decomp.
  destruct (Nat.lt_ge_cases (Small r) 3) as [le|le];[|lia].
  assert (hz:Small t<Small r) by exact (small_even_law r t (proj1 (proj1 a))
    (proj1 (proj1 b)) (proj1 (proj2 y)) le).
  lia.
Qed.

Lemma on_match r s v t u w (p:MatchSize r s v t u w) :
    exists c d, Bridge (timesAll r) (timesAll t) (high s) (high u) c d.
Proof.
  destruct p as [a [b [g [z _]]]].
  assert (e:Fits r s v (high v) (below v (high v))) by (split;[exact a|split;reflexivity]).
  exact (bridge_law _ _ _ _ _ _ (observer_law _ _ _ _ _ e)
    (observer_law t u w _ _ (conj b z)) g).
Qed.

Theorem smallest_law : SmallestLaw.
Proof.
  intros n [r [s [v [t [u [w [p k]]]]]]].
  destruct (on_match _ _ _ _ _ _ p) as [c [d f]].
  assert (a:8<=d) by exact (proj2 (fundamental_law _ _ (proj1 f))).
  assert (l:4*d+5<=Drawers r s) by exact (shared_law _ _ _ _ _ _ c d p f).
  change (37<=n). unfold eqN in k. lia.
Qed.

Theorem full_minimum_law : FullMinimumLaw.
Proof.
  intros n [r [s [v [t [u [w [p k]]]]]]].
  destruct (on_match _ _ _ _ _ _ (proj1 p)) as [c [d f]].
  assert (a:6<=c) by exact (proj1 (fundamental_law _ _ (proj1 f))).
  assert (l:8*c+3<=Drawers r s) by exact (full_law _ _ _ _ _ _ c d p f).
  change (51<=n). unfold eqN in k. lia.
Qed.

Theorem small_hit_law : SmallHitLaw.
Proof.
  assert (a:Valid [2] SouthRow) by (apply valid_rows;try reflexivity;cbn;lia).
  assert (b:Valid [] EastRow) by (apply valid_rows;try reflexivity;cbn;lia).
  exists [2],SouthRow,(Mail [2] SouthRow),[],EastRow,(Mail [] EastRow).
  split;[|reflexivity]. split;[exact (made _ _ a)|]. split;[exact (made _ _ b)|].
  split;[change (1<2);lia|]. split;[split;reflexivity|reflexivity].
Qed.

Lemma side_bounds c d (w:Overlap c d) : c<=d /\ 2*d<3*c.
Proof.
  pose proof (fundamental_law _ _ w) as [a b].
  destruct w as [_ [_ t]].
  unfold leN,six,eight,eqN,times,two,successor in *. split;nia.
Qed.

Lemma river_ok c d (w:Overlap c d) :
    Valid Wings (River c) /\ Valid Stone (Hill c d) /\
    2<=FillFactor c d /\ FillFactor c d<Span d 1 /\ 2<Span c 0.
Proof.
  assert (x:6<=c) by exact (proj1 (fundamental_law _ _ w)).
  destruct (side_bounds _ _ w) as [a b].
  assert (k:2<=FillFactor c d) by (unfold FillFactor,times,two,minus;lia).
  assert (z:FillFactor c d<Span d 1) by (unfold FillFactor,Span,one,addN,times,two,minus;lia).
  assert (y:2<Span c 0) by (unfold Span,one,addN,minus;lia).
  split.
  - apply valid_rows;[reflexivity| |cbn;lia|reflexivity].
    unfold longEnough. rewrite forallb_forall. intros v h. apply Nat.leb_le.
    change (In v [2;Span c 0;Span c 0]) in h. destruct h as [<-|[<-|[<-|[]]]];lia.
  - split;[|exact (conj k (conj z y))].
    apply valid_rows;[reflexivity| |cbn;lia|reflexivity].
    unfold longEnough. rewrite forallb_forall. intros v h. apply Nat.leb_le.
    change (In v [FillFactor c d;FillFactor c d;Span d 1]) in h.
    destruct h as [<-|[<-|[<-|[]]]];lia.
Qed.

Lemma linear_sum c d (w:Overlap c d) :
    mass (River c)=4*c /\ mass (Hill c d)=4*c /\
    Drawers Wings (River c)=Edge c /\ Drawers Stone (Hill c d)=Edge c.
Proof.
  assert (x:6<=c) by exact (proj1 (fundamental_law _ _ w)).
  destruct (side_bounds c d w) as [a b].
  unfold Drawers,Stone,Wings,River,Hill,push,Span,blank,FillFactor,
    Edge,times,addN,eight,three,two,four,total,minus,one,zero.
  cbn [mass length]. lia.
Qed.

Lemma major_peaks c d (w:Overlap c d) :
    high (River c)=Span c 0 /\ high (Hill c d)=Span d 1 /\
    hits (River c) (Span c 0)=2 /\ hits (Hill c d) (Span d 1)=1.
Proof.
  destruct (river_ok _ _ w) as [_ [_ [k [z y]]]].
  split.
  - change (Nat.max 2 (Nat.max (Span c 0) (Nat.max (Span c 0) 0))=Span c 0). lia.
  - split.
    + change (Nat.max (FillFactor c d) (Nat.max (FillFactor c d) (Nat.max (Span d 1) 0))=Span d 1). lia.
    + unfold hits,River,Hill,push,blank,two,one,zero. cbn [count_occ].
      destruct (Nat.eq_dec 2 (Span c 0)),(Nat.eq_dec (Span c 0) (Span c 0)),
        (Nat.eq_dec (FillFactor c d) (Span d 1)),(Nat.eq_dec (Span d 1) (Span d 1));lia.
Qed.

Theorem construct_law : ConstructLaw.
Proof.
  intros c d w. destruct (river_ok _ _ w) as [ra [hb _]].
  pose proof (made _ _ ra) as r. pose proof (made _ _ hb) as t.
  destruct (major_peaks c d w) as [x [y [p q]]].
  destruct (linear_sum c d w) as [a [b [l n]]].
  destruct (peak_law _ _ _ c 0 (ready _ _ _ r) (proj1 w) ltac:(unfold leN,one;lia) x)
    as [[h j] [k _]].
  destruct (peak_law _ _ _ d 1 (ready _ _ _ t) (proj1 (proj2 w)) ltac:(apply Nat.le_refl) y)
    as [[f g] [z _]].
  assert (cmp:Crown (timesAll Wings) c 0=Crown (timesAll Stone) d 1).
  { assert (e:2*(c*c)=d*S d) by exact (proj2 (proj2 w)).
    change (8*(c*(c+0))=4*(d*(d+1))). rewrite Nat.add_0_r,Nat.add_1_r,<-e. lia. }
  assert (sh:Shelf (timesAll Wings) c 0=Shelf (timesAll Stone) d 1).
  { unfold Shelf. rewrite cmp. reflexivity. }
  unfold eqN in h,j,k,f,g,z.
  pose proof (eq_trans f (eq_trans (eq_sym cmp) (eq_sym h))) as up.
  pose proof (eq_trans g (eq_trans (eq_sym sh) (eq_sym j))) as down.
  split;[|exact l]. split.
  - assert (g4:ltN (timesAll Stone) (timesAll Wings)) by (change (4<8);lia).
    exact (conj r (conj t (conj g4 (conj (conj up down) (eq_trans l (eq_sym n)))))).
  - split.
    + exact (eq_trans (raw_length _ _) (eq_trans a (eq_trans (eq_sym b) (eq_sym (raw_length _ _))))).
    + split;[symmetry;exact up|]. split;[symmetry;exact down|].
      unfold eqN. rewrite h,f,k,z,p,q. reflexivity.
Qed.

Theorem sharp_law : SharpLaw.
Proof.
  intros c d w. exists Wings,(River c),(Mail Wings (River c)),
     Stone,(Hill c d),(Mail Stone (Hill c d)).
  exact (construct_law c d w).
Qed.

Lemma seed : Overlap 6 8.
Proof.
  split;[change (2<=6);lia|]. split;[change (2<=8);lia|reflexivity].
Qed.

Theorem fifty_one_law : FiftyOneLaw.
Proof. exact (sharp_law 6 8 seed). Qed.

Theorem renew_law : RenewLaw.
Proof.
  intros c d [l [r e]].
  unfold both,Overlap,leN,eqN,FirstNext,OtherNext,successor,
    addN,times,ltN,three,four,two in *.
  repeat split;nia.
Qed.

Theorem larger_law : LargerLaw.
Proof.
  intro n. assert (g:exists c d, Overlap c d /\ n<c).
  { induction n as [|n ih].
    - exists 6,8. split;[exact seed|lia].
    - destruct ih as [c [d [t e]]].
      destruct (renew_law _ _ t) as [o [a _]]. unfold ltN in a.
      exists (FirstNext c d),(OtherNext c d). split;[exact o|lia]. }
  destruct g as [c [d [o k]]]. exists c,d. split;[exact o|].
  split;[unfold ltN,Edge,times,addN,eight,three;lia|exact (sharp_law _ _ o)].
Qed.

Lemma fill_bound n : high (fill n)<=2 /\ forall a, In a (fill n)->2<=a.
Proof.
  assert (p:forall a, In a (fill n)->a=2).
  { intros a h. exact (repeat_spec n 2 a h). }
  split.
  - apply high_iff. intros a h. rewrite (p a h). lia.
  - intros a h. rewrite (p a h). lia.
Qed.

Theorem no_cap_law : NoCapLaw.
Proof.
  intros h j m w n.
  destruct (proj1 (scale_menu_law h j m) w) as [a x].
  destruct (companion m (proj1 x)) as [p e].
  pose proof (factor_ok _ _ _ _ x) as f.
  set (l:=2*n+2).
  assert (q:high (a::fill l)=a).
  { change (Nat.max a (high (fill l))=a). apply Nat.max_l.
    pose proof (proj1 (fill_bound l)). lia. }
  assert (y:length (a::fill l)=2*n+3) by
    (unfold fill,l;cbn [length];rewrite repeat_length;lia).
  assert (z:Valid (Partner m) (a::fill l)).
  { split;[exact e|]. split.
    - intros b t. destruct t as [<-|t];[exact f|exact (proj2 (fill_bound l) b t)].
    - split;[change (3<=length (a::fill l));lia|].
      change ((length (a::fill l) mod 2 =? 1)=true).
      apply Nat.eqb_eq. rewrite y. replace (2*n+3) with (1+(n+1)*2) by lia.
      pose proof (Nat.div_mod (1+(n+1)*2) 2 ltac:(lia)).
      pose proof (Nat.mod_upper_bound (1+(n+1)*2) 2 ltac:(lia)). lia. }
  pose proof (made _ _ z) as o.
  exists (Partner m),(a::fill l),(Mail (Partner m) (a::fill l)).
  split;[split;[exact o|apply (reverse_law _ _ _ _ _ o);rewrite q,p;exact x]|].
  split;[exact p|]. pose proof (proj1 (proj2 (major _ _ _ o))) as g.
  unfold ltN. rewrite decomp. lia.
Qed.

Theorem small_reach_law : SmallReachLaw.
Proof.
  intros c d w.
  assert (a:6<=c) by exact (proj1 (fundamental_law _ _ w)).
  assert (b:8<=d) by exact (proj2 (fundamental_law _ _ w)).
  destruct (side_bounds _ _ w) as [g z].
  assert (p:2<=WestFill c d) by (unfold WestFill,minus,addN,two;lia).
  assert (q:WestFill c d<=Span c 0) by (unfold WestFill,Span,minus,addN,two,one;lia).
  assert (lc:2<=Span c 0) by lia.
  assert (ld:2<=Span d 1) by (unfold Span,minus,one,addN;lia).
  assert (l:high (Lime c d)=Span c 0).
  { change (Nat.max (Span c 0) (Nat.max (WestFill c d) (Nat.max (WestFill c d) 0))=Span c 0). lia. }
  assert (t:high (Plum d)=Span d 1).
  { change (Nat.max (Span d 1) 2=Span d 1). apply Nat.max_l,ld. }
  assert (u:Valid OnePart (Lime c d)).
  { apply valid_rows;[reflexivity| |cbn;lia|reflexivity].
    unfold longEnough. rewrite forallb_forall. intros j h. apply Nat.leb_le.
    change (In j [Span c 0;WestFill c d;WestFill c d]) in h.
    destruct h as [<-|[<-|[<-|[]]]];lia. }
  assert (v:Valid blank (Plum d)).
  { apply valid_rows;[reflexivity| |cbn;lia|reflexivity].
    unfold longEnough. rewrite forallb_forall. intros j h. apply Nat.leb_le.
    change (In j [Span d 1;2;2]) in h. destruct h as [<-|[<-|[<-|[]]]];lia. }
  pose proof (made _ _ u) as r. pose proof (made _ _ v) as s.
  destruct (peak_law _ _ _ c 0 (ready _ _ _ r) (proj1 w) ltac:(unfold leN,one;lia) l)
      as [[h j] _].
  destruct (peak_law _ _ _ d 1 (ready _ _ _ s) (proj1 (proj2 w)) ltac:(apply Nat.le_refl) t)
      as [[f y] _].
  assert (cmp:Crown (timesAll OnePart) c 0=Crown (timesAll blank) d 1).
  { assert (e:2*(c*c)=d*S d) by exact (proj2 (proj2 w)).
    change (2*(c*(c+0))=1*(d*(d+1))). rewrite Nat.add_0_r,Nat.add_1_r,Nat.mul_1_l,e. reflexivity. }
  assert (sh:Shelf (timesAll OnePart) c 0=Shelf (timesAll blank) d 1)
    by (unfold Shelf;rewrite cmp;reflexivity).
  assert (sizes:Drawers OnePart (Lime c d)=LowEdge d /\ Drawers blank (Plum d)=LowEdge d).
  { unfold Drawers,OnePart,Lime,Plum,Spare,WestFill,push,blank,Span,
      LowEdge,minus,times,addN,zero,one,two,four,five,total. cbn [mass length]. lia. }
  pose proof (eq_trans f (eq_trans (eq_sym cmp) (eq_sym h))) as up.
  pose proof (eq_trans y (eq_trans (eq_sym sh) (eq_sym j))) as down.
  split.
  - split;[exact r|]. split;[exact s|]. split;[change (1<2);lia|].
    split;[exact (conj up down)|exact (eq_trans (proj1 sizes) (eq_sym (proj2 sizes)))].
  - split;[|exact (proj1 sizes)]. split;[exact w|]. split;[reflexivity|exact (conj l t)].
Qed.

Theorem large_reach_law : LargeReachLaw.
Proof.
  intros c d w. destruct (major_peaks c d w) as [x [y _]].
  split;[exact w|]. split;[reflexivity|exact (conj x y)].
Qed.

Lemma strict_peak m x y p (hm:0<m) (e:x<y) :
    Crown m x p<Crown m y p.
Proof. unfold Crown,times,addN. apply Nat.mul_lt_mono_pos_l;nia. Qed.

Theorem locate_law : LocateLaw.
Proof.
  intros h m c p x hm [g k] l.
  change (0<m) in hm. unfold eqN in l|-*. unfold leN in g. unfold ltN,successor in k.
  destruct (Nat.lt_ge_cases x c) as [lt|lt].
  - pose proof (strict_peak _ _ _ p hm lt). lia.
  - destruct (Nat.eq_dec x c) as [e|e];[exact e|].
    assert (a:Crown m (S c) p<=Crown m x p).
    { unfold Crown,times,addN. apply Nat.mul_le_mono_l. nia. }
    lia.
Qed.

Lemma square_iff h j c : SquareOK h j c=true <->
    j<h /\ 2<=c /\ h=Crown (h-j) c 0.
Proof.
  unfold SquareOK,andB,atLeast,successor,sameN,two,Delta,zero,minus.
  rewrite !andb_true_iff,!Nat.leb_le,Nat.eqb_eq. reflexivity.
Qed.

Lemma triangle_iff h j d : TriangleOK h j d=true <->
    j<h /\ h=j+(h-j)/2*2 /\ (j=0 \/ 2<=d /\ h=Crown ((h-j)/2) d 1).
Proof.
  unfold TriangleOK,andB,orB,atLeast,successor,sameN,two,Delta,zero,one,minus,times,addN,ratio.
  rewrite !andb_true_iff,orb_true_iff,andb_true_iff,!Nat.leb_le,!Nat.eqb_eq. reflexivity.
Qed.

Theorem report_law : ReportLaw.
Proof.
  intros h j c d m b. pose proof (scale_menu_law h j m) as k. pose proof (Nat.div_mod (h-j) 2 ltac:(lia)). pose proof (Nat.mod_upper_bound (h-j) 2 ltac:(lia)). split.
  - intro f. destruct (proj1 k f) as [a [p z]]. change (0<m) in p.
    destruct z as [[_ [e q]]|[[x [_ [r [e q]]]]|[y [_ [r [e q]]]]]].
    + change (h=m*2) in e. change (j=0) in q. right.
      split;[apply (proj2 (triangle_iff h j d));lia|change (m=(h-j)/2);lia].
    + change (h=j+m*1) in q.
      assert (t:j<h) by lia. assert (eq:m=h-j) by lia. subst m.
      assert (g:x=c) by exact (locate_law _ _ c 0 x p (proj1 (b t)) e).
      subst x. left. split;[apply square_iff;exact (conj t (conj r e))|reflexivity].
    + change (h=j+m*2) in q.
      assert (t:j<h) by lia. assert (eq:m=(h-j)/2) by lia. subst m.
      assert (g:y=d) by exact (locate_law _ _ d 1 y p (proj2 (b t) q) e).
      subst y. right. split;[apply triangle_iff;exact (conj t (conj q (or_intror (conj r e))))|reflexivity].
  - intro ok. apply (proj2 k). destruct ok as [[e q]|[e q]].
    + destruct (proj1 (square_iff h j c) e) as [t [l r]].
      change (m=h-j) in q. subst m. exists (Span c 0). split;[change (0<h-j);lia|].
      right;left. exists c. split;[reflexivity|]. split;[exact l|]. split;[exact r|].
      change (h=j+(h-j)*1). lia.
    + destruct (proj1 (triangle_iff h j d) e) as [t [l r]].
      change (m=(h-j)/2) in q. subst m. assert (pos:0<(h-j)/2) by lia.
      destruct r as [q|[a k1]].
      * exists 2. split;[exact pos|]. left. split;[reflexivity|].
        split;[change (h=(h-j)/2*2);lia|exact q].
      * exists (Span d 1). split;[exact pos|]. right;right. exists d.
        exact (conj eq_refl (conj a (conj k1 l))).
Qed.

Theorem ask_law : AskLaw.
Proof.
  intros h j c d b. pose proof (Nat.div_mod (h-j) 2 ltac:(lia)). pose proof (Nat.mod_upper_bound (h-j) 2 ltac:(lia)). split.
  - intros [m [n [p [f g]]]].
    pose proof (proj1 (report_law h j c d m b) f) as a.
    pose proof (proj1 (report_law h j c d n b) g) as k.
    unfold Allows,either,both,eqN,Delta,minus,ratio,two in a,k. unfold ltN in p.
    destruct a as [[l z]|[l z]];destruct k as [[r t]|[r t]];[lia|exact (conj l r)|lia|lia].
  - intros [l r]. pose proof (proj1 (proj1 (square_iff h j c) l)) as p.
    exists (h-j),((h-j)/2). split;[change ((h-j)/2<h-j);lia|].
    split;[apply (proj2 (report_law h j c d _ b));left;split;[exact l|reflexivity]|
      apply (proj2 (report_law h j c d _ b));right;split;[exact r|reflexivity]].
Qed.

Theorem direction_law : DirectionLaw.
Proof.
  intros h j r s v w [o [q a]].
  destruct (proj1 (tie_law h j) w) as [c [d [n [t [k [x y]]]]]].
  assert (b:6<=c) by exact (proj1 (fundamental_law _ _ t)).
  change (0<n) in k. change (h=n*2*(c*c)) in x. change (h=j+n*2) in y.
  assert (z:n*2*(6*6)<=n*2*(c*c)) by (apply Nat.mul_le_mono_l;nia).
  assert (t0:(h<=?3*(h-j))=false) by (apply Nat.leb_gt;lia).
  pose proof (proj1 (necessity_law _ _ _ o)) as e. unfold eqN in q,a,e.
  unfold ReadScale,Formula in e. rewrite a,q in e.
  unfold choose,orB,atLeast,times,three,ratio,two,minus in e.
  pose proof (Nat.div_mod (h-j) 2 ltac:(lia)). pose proof (Nat.mod_upper_bound (h-j) 2 ltac:(lia)).
  rewrite t0 in e. unfold both,iffP,eqB,eqN,off,lit,Delta,minus,ratio,two.
  destruct (Twin v);cbn [orb] in e;repeat split;try discriminate;try reflexivity;lia.
Qed.
