From Stdlib Require Import Arith Lia Bool List Sorting.Permutation.
Import ListNotations.
Require Import RunNames LineItems.

Definition Row := list nat.
Definition allRows (p:Row -> Prop) := forall r, p r.
Definition someRow (p:Row -> Prop) := exists r, p r.
Definition total (r:Row) := length r.
Definition blank : Row := [].
Definition push (x:nat) (s:Row) := x::s.
Definition unite (s t:Row) := s++t.
Definition sameBag (s t:Row) := Permutation.Permutation s t.
Definition has (v:nat) (s:Row) := In v s.
Definition useAll (f:nat -> Row) (s:Row) := flat_map f s.
Definition emit (n:nat) (f:nat -> Row) := useAll f (seq 0 n).
Definition minus (x y:nat) := x-y.
Definition times (x y:nat) := x*y.
Definition ratio (x y:nat) := x/y.
Fixpoint timesAll (r:Row) : nat :=
  match r with [] => 1 | x::s => x*timesAll s end.
Definition chooseRow (q:bool) (s t:Row) := if q then s else t.
Definition longEnough (r:Row) := forallb (fun a => 2<=?a) r.
Definition atLeast (a b:nat) := b<=?a.
Definition oddN (a:nat) := a mod 2 =? 1.
Definition low (r:Row) :=
  match r with []=>0 | x::s=>fold_right Nat.min x s end.
Definition high (s:Row) := fold_right Nat.max 0 s.
Fixpoint eraseOne (x:nat) (s:Row) :=
  match s with []=>[] | y::t=> if x=?y then t else y::eraseOne x t end.
Fixpoint bagTest (r s:Row) :=
  match r with
  | []=>match s with []=>true | _=>false end
  | x::t=>existsb (Nat.eqb x) s && bagTest t (eraseOne x s)
  end.
Fixpoint cut (r s:Row) :=
  match r with []=>s | x::t=>cut t (eraseOne x s) end.
Fixpoint rounds (read:nat -> nat) (part:nat -> Row) (fuel:nat) (s:Row) :=
  match fuel,s with
  | S n,x::r =>
    let a := read (low (x::r)) in
    if (2<=?a) && (a<=?length (x::r)) then
      a::rounds read part n (cut (part a) (x::r))
    else []
  | _,_=>[]
  end.
Fixpoint mass (r:Row) := match r with []=>0 | x::t=>x+mass t end.

Definition Base : bool -> nat -> nat -> nat :=
fun q m a => choose q (times m a) (ratio m a)
.

Definition AtIndex : bool -> nat -> nat -> nat -> Row :=
fun q m a i => chooseRow q
  (push (times m (times (successor i) (minus a i))) blank)
  (push (times (successor i) (ratio m a))
    (push (minus m (times (successor i) (ratio m a))) blank))
.

Definition Strip : bool -> nat -> nat -> Row :=
fun q m a => emit (choose q a (minus a one)) (AtIndex q m a)
.

Definition Sheet : bool -> nat -> Row -> Row :=
fun q m r => useAll (Strip q m) r
.

Definition SoundPart : bool -> nat -> nat -> Prop :=
fun q m a => both (leN two a) (implies (eqB q off)
  (eqN (times a (ratio m a)) m))
.

Definition RangeOK : bool -> nat -> Row -> Prop :=
fun q m r => both (ltN zero m) (allN (fun a =>
  implies (has a r) (SoundPart q m a)))
.

Definition MinimumCount : Row -> nat :=
fun u => choose (sameN (total u) zero) one (addN (low u) (high u))
.

Definition ReadPart : bool -> nat -> nat -> nat :=
fun q m x => choose q (ratio x m) (ratio m x)
.

Definition Decode : bool -> nat -> Row -> Row :=
fun q m u => rounds (ReadPart q m) (Strip q m) (total u) u
.

Definition EvenList : Row -> Row :=
fun u => Decode off (MinimumCount u) u
.

Definition OddList : Row -> Row -> Row :=
fun u v => Decode lit (MinimumCount u) v
.

Definition Valid : Row -> Row -> Prop :=
fun r s => both (allN (fun a => implies (has a r) (leN two a)))
  (both (allN (fun a => implies (has a s) (leN two a)))
    (both (leN three (total s)) (eqB (oddN (total s)) lit)))
.

Definition Explains : Row -> Row -> Row -> Row -> Prop :=
fun r s u v => both (Valid r s)
  (both (sameBag u (Sheet off (timesAll r) r))
    (sameBag v (Sheet lit (timesAll r) s)))
.

Definition Possible : Row -> Row -> Prop :=
fun u v => someRow (fun r => someRow (fun s => Explains r s u v))
.

Definition Check : Row -> Row -> Row -> Row -> bool :=
fun r s u v => andB (andB (longEnough r) (longEnough s))
  (andB (andB (atLeast (total s) three) (oddN (total s)))
    (andB (bagTest u (Sheet off (timesAll r) r))
      (bagTest v (Sheet lit (timesAll r) s))))
.

Definition Accept : Row -> Row -> bool :=
fun u v => Check (EvenList u) (OddList u v) u v
.

Definition Drawers : Row -> Row -> nat :=
fun r s => addN (times two (minus (mass r) (total r)))
  (minus (times two (mass s)) (total s))
.

Definition Side : bool -> Row -> Row -> Row :=
fun q r s => Sheet q (timesAll r) (chooseRow q s r)
.

Definition SameStory : bool -> Row -> Row -> Row -> Row -> Prop :=
fun q r s t w => both (Valid r s) (both (Valid t w)
  (both (eqN (Drawers r s) (Drawers t w))
  (both (eqN (timesAll r) (timesAll t))
  (both (sameBag (Side q r s) (Side q t w))
    (eqN (total (Side (notB q) r s)) (total (Side (notB q) t w)))))))
.

Definition West : Row :=
push two (push two (push four blank))
.

Definition East : Row :=
push two (push three (push three blank))
.

Definition Wings : Row :=
push two (push two (push two blank))
.

Definition North : Row :=
push two (push two (push two (push six blank)))
.

Definition South : Row :=
push three (push four (push four blank))
.

Definition RemoveLaw : Prop :=
allRows (fun u => allRows (fun v => allRows (fun w =>
  implies (sameBag u (unite v w)) (sameBag (cut v u) w))))
.

Definition EqualityLaw : Prop :=
allRows (fun r => allRows (fun s =>
  iffP (eqB (bagTest r s) lit) (sameBag r s)))
.

Definition LengthLaw : Prop :=
allB (fun q => allN (fun m => allN (fun a =>
  eqN (total (Strip q m a)) (choose q a (times two (minus a one))))))
.

Definition FootLaw : Prop :=
allB (fun q => allN (fun m => allN (fun a =>
  implies (leN two a) (has (Base q m a) (Strip q m a)))))
.

Definition LeastLaw : Prop :=
allB (fun q => allN (fun m => allN (fun a => allN (fun x =>
  implies (SoundPart q m a) (implies (has x (Strip q m a)) (leN (Base q m a) x))))))
.

Definition PairLaw : Prop :=
allN (fun m => allN (fun a => allN (fun x =>
  implies (SoundPart off m a) (implies (has x (Strip off m a))
    (both (leN x m) (has (minus m x) (Strip off m a)))))))
.

Definition RatioLaw : Prop :=
allB (fun q => allN (fun m => allN (fun a =>
  implies (ltN zero m) (implies (SoundPart q m a)
    (eqN (ReadPart q m (Base q m a)) a)))))
.

Definition WidthLaw : Prop :=
allRows (fun r => allRows (fun s =>
  implies (Valid r s) (both (RangeOK off (timesAll r) r) (RangeOK lit (timesAll r) s))))
.

Definition ScaleLaw : Prop :=
allRows (fun r => allRows (fun u =>
  implies (allN (fun a => implies (has a r) (leN two a)))
    (implies (sameBag u (Sheet off (timesAll r) r))
      (eqN (MinimumCount u) (timesAll r)))))
.

Definition HeadLaw : Prop :=
allB (fun q => allN (fun m => allRows (fun r => allRows (fun u =>
  implies (RangeOK q m r) (implies (sameBag u (Sheet q m r))
    (implies (ltN zero (total u)) (has (ReadPart q m (low u)) r)))))))
.

Definition PeelLaw : Prop :=
allB (fun q => allN (fun m => allRows (fun r => allRows (fun u => allN (fun a =>
  implies (has a r) (implies (sameBag u (Sheet q m r))
    (someRow (fun t => both (sameBag r (push a t))
      (sameBag (cut (Strip q m a) u) (Sheet q m t))))))))))
.

Definition RecoverLaw : Prop :=
allB (fun q => allN (fun m => allRows (fun r => allRows (fun u =>
  implies (RangeOK q m r) (implies (sameBag u (Sheet q m r))
    (sameBag (Decode q m u) r))))))
.

Definition BothLaw : Prop :=
allRows (fun r => allRows (fun s => allRows (fun u => allRows (fun v =>
  implies (Explains r s u v) (both (sameBag (EvenList u) r) (sameBag (OddList u v) s))))))
.

Definition OnlyLaw : Prop :=
allRows (fun r => allRows (fun s => allRows (fun t => allRows (fun w => allRows (fun u => allRows (fun v =>
  implies (Explains r s u v) (implies (Explains t w u v)
    (both (sameBag r t) (sameBag s w)))))))))
.

Definition TransportLaw : Prop :=
allRows (fun r => allRows (fun s => allRows (fun t => allRows (fun w => allRows (fun u => allRows (fun v =>
  implies (Explains r s u v) (implies (sameBag r t)
    (implies (sameBag s w) (Explains t w u v)))))))))
.

Definition TestLaw : Prop :=
allRows (fun r => allRows (fun s => allRows (fun u => allRows (fun v =>
  iffP (eqB (Check r s u v) lit) (Explains r s u v)))))
.

Definition ExactLaw : Prop :=
allRows (fun u => allRows (fun v =>
  iffP (eqB (Accept u v) lit) (Possible u v)))
.

Definition RefuseLaw : Prop :=
allRows (fun u => allRows (fun v =>
  iffP (eqB (Accept u v) off) (deny (Possible u v))))
.

Definition ShuffleLaw : Prop :=
allRows (fun u => allRows (fun v => allRows (fun w => allRows (fun t =>
  implies (sameBag u w) (implies (sameBag v t) (eqB (Accept u v) (Accept w t)))))))
.

Definition QuotaLaw : Prop :=
allRows (fun u => allRows (fun v =>
  implies (Possible u v) (eqN (timesAll (EvenList u)) (MinimumCount u))))
.

Definition DoubleLaw : Prop :=
allN (fun x => allRows (fun v =>
  implies (ltN one x) (deny (Possible (push x (push x blank)) v))))
.

Definition EmptyLaw : Prop :=
allRows (fun r => allRows (fun s => allRows (fun u => allRows (fun v =>
  implies (Explains r s u v) (iffP (eqN (total u) zero) (eqN (total r) zero))))))
.

Definition SideLaw : Prop :=
allB (fun q => allRows (fun r => allRows (fun s => allRows (fun t => allRows (fun w =>
  implies (SameStory q r s t w) (implies (sameBag (Side (notB q) r s) (Side (notB q) t w))
     (both (sameBag r t) (sameBag s w))))))))
.

Definition WestLaw : Prop :=
both (SameStory off blank West blank East)
  (deny (sameBag (Side lit blank West) (Side lit blank East)))
.

Definition NorthLaw : Prop :=
both (SameStory lit North Wings South Wings)
  (deny (sameBag (Side off North Wings) (Side off South Wings)))
.



Lemma cut_step (x:nat) (s:Row) :
    In x s -> sameBag s (x::eraseOne x s).
Proof.
  unfold sameBag. induction s as [|y t ih];[contradiction|].
  cbn [eraseOne]. destruct (x=?y) eqn:e.
  - apply Nat.eqb_eq in e. subst. intro. apply Permutation_refl.
  - apply Nat.eqb_neq in e. intros [h|h];[lia|].
    eapply Permutation_trans;[apply perm_skip,ih,h|apply perm_swap].
Qed.

Lemma drop_head x r s : sameBag s (x::r) -> sameBag (eraseOne x s) r.
Proof.
  intro h. apply Permutation_cons_inv with (a:=x).
  eapply Permutation_trans;[apply Permutation_sym,cut_step|exact h].
  eapply Permutation_in;[apply Permutation_sym;exact h|left;reflexivity].
Qed.

Theorem remove_law : RemoveLaw.
Proof.
  intros u v w. revert u. induction v as [|x r ih];intros u h;[exact h|].
  apply ih,drop_head. exact h.
Qed.

Theorem equality_law : EqualityLaw.
Proof.
  intros r s. unfold eqB,lit,sameBag. revert s.
  induction r as [|x r ih];intros s.
  - destruct s as [|x s].
    + split;[intros;apply Permutation_refl|reflexivity].
    + split;[discriminate|intro h;apply Permutation_nil in h;discriminate].
  - cbn [bagTest]. rewrite andb_true_iff,existsb_exists,ih.
    split.
    + intros [[v [hv e]] p]. apply Nat.eqb_eq in e. subst v.
      eapply Permutation_trans;[apply perm_skip;exact p|apply Permutation_sym,cut_step,hv].
    + intro h. split.
      * exists x. split;[eapply Permutation_in;[exact h|left;reflexivity]|apply Nat.eqb_refl].
      * apply Permutation_sym,drop_head,Permutation_sym,h.
Qed.

Lemma emit_length (k:nat) (f:nat->Row) (h:forall i,length (f i)=k)
    (s:Row) : length (flat_map f s)=k*length s.
Proof.
  induction s as [|x t ih];[cbn;lia|].
  cbn [flat_map length]. rewrite length_app,h,ih. lia.
Qed.

Theorem length_law : LengthLaw.
Proof.
  intros q m a. unfold eqN,total,Strip,emit,useAll.
  destruct q;[rewrite (emit_length 1 (AtIndex true m a) (fun i=>eq_refl)),length_seq|
    rewrite (emit_length 2 (AtIndex false m a) (fun i=>eq_refl)),length_seq];
    unfold choose,times,minus,one,two;cbn;lia.
Qed.

Lemma strip_mem (q:bool) (m a x:nat) :
    In x (Strip q m a) <-> exists i, i < (if q then a else a-1) /\ In x (AtIndex q m a i).
Proof.
  unfold Strip,emit,useAll,choose,minus,one. rewrite in_flat_map.
  split;intros [i [h y]];exists i;split;auto;rewrite in_seq in *;lia.
Qed.

Theorem foot_law : FootLaw.
Proof.
  intros q m a h. unfold leN,two in h.
  apply strip_mem. exists 0. split;[destruct q;lia|].
  destruct q; unfold Base,AtIndex,choose,chooseRow,push,blank,successor,times,minus;
    left;cbn [Nat.mul];rewrite ?Nat.add_0_r, ?Nat.sub_0_r;reflexivity.
Qed.

Theorem least_law : LeastLaw.
Proof.
  intros q m a x [h e] hx. apply strip_mem in hx. destruct hx as [i [p v]].
  unfold Base,leN,choose,times,ratio. unfold AtIndex,chooseRow,push,blank,successor,times,minus,ratio in v.
  destruct q.
  - destruct v as [<-|[]]. apply Nat.mul_le_mono_l. nia.
  - specialize (e eq_refl). unfold eqN,times,ratio in e.
    destruct v as [<-|[<-|[]]];nia.
Qed.

Theorem pair_law : PairLaw.
Proof.
  intros m a x [h e] hx. apply strip_mem in hx. destruct hx as [i [p v]].
  specialize (e eq_refl). unfold eqN,times,ratio in e.
  split;[unfold leN|apply strip_mem;exists i;split;[exact p|]];
   unfold off,AtIndex,chooseRow,push,blank,successor,times,minus,ratio in *;
   destruct v as [<-|[<-|[]]];try nia;[right;left;reflexivity|left;nia].
Qed.

Theorem ratio_law : RatioLaw.
Proof.
  intros q m a hp [h e]. unfold ReadPart,Base,choose,times,ratio,eqN.
  unfold ltN,zero in hp. destruct q.
  - rewrite Nat.mul_comm,Nat.div_mul;lia.
  - specialize (e eq_refl). unfold eqN,times,ratio in e.
    rewrite <- e at 1. apply Nat.div_mul. nia.
Qed.

Lemma product_pos (r:Row) : (forall a,In a r -> 2<=a) -> 0<timesAll r.
Proof.
  induction r as [|x t ih];intros h;[cbn;lia|].
  cbn [timesAll]. specialize (ih (fun a p=>h a (or_intror p))).
  specialize (h x (or_introl eq_refl)). nia.
Qed.

Lemma divisor a (r:Row) : In a r -> exists b, timesAll r=b*a.
Proof.
  induction r as [|x t ih];[contradiction|].
  intros [<-|p];cbn [timesAll].
  - exists (timesAll t). apply Nat.mul_comm.
  - destruct (ih p) as [b h]. exists (x*b). nia.
Qed.

Lemma range_first (r:Row) (hr:forall a,In a r -> 2<=a) :
    RangeOK false (timesAll r) r.
Proof.
  split;[apply product_pos,hr|]. intros a h. specialize (hr a h).
  split;[exact hr|intros _]. destruct (divisor a r h) as [b hb].
  unfold eqN,times,ratio. rewrite hb,Nat.div_mul;nia.
Qed.

Theorem width_law : WidthLaw.
Proof.
  intros r s [hr [hs p]]. split;[apply range_first,hr|].
  split;[apply product_pos,hr|]. intros a h. split;[apply hs,h|discriminate].
Qed.

Lemma minimum_aux x (r:Row) : In (fold_right Nat.min x r) (x::r) /\
    (forall y,In y (x::r) -> fold_right Nat.min x r<=y).
Proof.
  induction r as [|z r [e b]].
  - split;[left;reflexivity|intros y [<-|[]];apply Nat.le_refl].
  - cbn [fold_right]. split.
    + destruct (Nat.le_ge_cases z (fold_right Nat.min x r)) as [t|t].
      * rewrite Nat.min_l by lia. right;left;reflexivity.
      * rewrite Nat.min_r by lia. destruct e as [e|e];[left|right;right];exact e.
    + intros y [<-|[<-|h]].
      * specialize (b x (or_introl eq_refl)). lia.
      * lia.
      * specialize (b y (or_intror h)). lia.
Qed.

Lemma two_ends (u:Row) : 0<length u -> In (low u) u /\ (forall y,In y u -> low u<=y).
Proof. destruct u;[cbn;lia|intros;apply minimum_aux]. Qed.

Lemma high_iff (u:Row) (z:nat) : high u<=z <-> (forall y,In y u -> y<=z).
Proof.
  unfold high. induction u as [|x r ih];cbn [fold_right].
  - split;[intros y p h;contradiction|lia].
  - split.
    + intros p y [<-|h];[lia|]. exact (proj1 ih ltac:(lia) y h).
    + intro h. specialize (proj2 ih (fun y h0=>h y (or_intror h0))) as b.
      specialize (h x (or_introl eq_refl)). lia.
Qed.

Lemma size_floor q m a (h:2<=a) : a<=length (Strip q m a).
Proof.
  pose proof (length_law q m a) as s.
  unfold eqN,total,choose,times,two,minus,one in s. destruct q;lia.
Qed.

Lemma more q m (r:Row) (p:RangeOK q m r) a (ha:In a r) : 0<length (Sheet q m r).
Proof.
  assert (e:In (Base q m a) (Sheet q m r)).
  { unfold Sheet,useAll. apply in_flat_map. exists a.
    split;[exact ha|apply foot_law;exact (proj1 (proj2 p a ha))]. }
  destruct (Sheet q m r);[contradiction|cbn;lia].
Qed.

Lemma pair_table (r u:Row) m (p:RangeOK false m r)
    (h:sameBag u (Sheet false m r)) x (hx:In x u) : x<=m /\ In (m-x) u.
Proof.
  pose proof (Permutation_in x h hx) as e.
  unfold Sheet,useAll in e. apply in_flat_map in e. destruct e as [a [ha v]].
  destruct (pair_law m a x (proj2 p a ha) v) as [s y].
  split;[exact s|]. eapply Permutation_in;[apply Permutation_sym;exact h|].
  unfold Sheet,useAll. apply in_flat_map. exists a. split;assumption.
Qed.

Lemma balance m (u:Row) (p:0<length u)
    (h:forall x,In x u -> x<=m /\ In (m-x) u) : MinimumCount u=m.
Proof.
  destruct (two_ends u p) as [l j]. destruct (h _ l) as [w z].
  assert (top:high u<=m-low u).
  { apply high_iff. intros y hy. destruct (h y hy) as [a b]. specialize (j _ b). lia. }
  pose proof (proj1 (high_iff u (high u)) (Nat.le_refl _) _ z) as bot.
  unfold MinimumCount,choose,sameN,total,zero,addN.
  destruct (length u=?0) eqn:e;[apply Nat.eqb_eq in e|];lia.
Qed.

Theorem scale_law : ScaleLaw.
Proof.
  intros r u hr h. destruct r as [|a t].
  - assert (u=[]). { apply Permutation_nil,Permutation_sym,h. } subst. reflexivity.
  - pose proof (range_first (a::t) hr) as p.
    apply balance;[rewrite (Permutation_length h);apply (more _ _ _ p a);left;reflexivity|
    apply (pair_table _ _ _ p h)].
Qed.

Theorem head_law : HeadLaw.
Proof.
  intros q m r u p h hp.
  destruct (two_ends _ hp) as [l j].
  pose proof (Permutation_in _ h l) as z.
  unfold Sheet,useAll in z. apply in_flat_map in z. destruct z as [a [ha z]].
  pose proof (proj2 p _ ha) as w.
  pose proof (least_law q m a _ w z) as b.
  assert (f:low u<=Base q m a).
  { apply j. eapply Permutation_in;[apply Permutation_sym;exact h|].
    unfold Sheet,useAll. apply in_flat_map. exists a.
    split;[exact ha|apply foot_law;exact (proj1 w)]. }
  assert (idn:ReadPart q m (low u)=a).
  { rewrite (Nat.le_antisymm _ _ f b). apply ratio_law;[exact (proj1 p)|exact w]. }
  rewrite idn. exact ha.
Qed.

Lemma sheet_perm q m r t (h:sameBag r t) :
    sameBag (Sheet q m r) (Sheet q m t).
Proof. exact (Permutation_flat_map (Strip q m) h). Qed.

Lemma with_part q m a r t u (p:sameBag u (Sheet q m r)) (h:sameBag r (a::t)) :
    sameBag u (Strip q m a ++ Sheet q m t).
Proof. exact (Permutation_trans p (sheet_perm q m _ _ h)). Qed.

Theorem peel_law : PeelLaw.
Proof.
  intros q m r u a h p.
  pose proof (cut_step a r h) as f.
  exists (eraseOne a r). split;[exact f|].
  apply remove_law. exact (with_part q m _ _ _ _ p f).
Qed.

Lemma stable q m a r t (p:RangeOK q m r) (h:sameBag r (a::t)) : RangeOK q m t.
Proof.
  split;[exact (proj1 p)|]. intros x hx. apply (proj2 p).
  eapply Permutation_in;[apply Permutation_sym;exact h|right;exact hx].
Qed.

Lemma iterate q m n : forall u r, RangeOK q m r -> sameBag u (Sheet q m r) ->
    length u<=n -> sameBag (rounds (ReadPart q m) (Strip q m) n u) r.
Proof.
  induction n as [|n ih];intros u r p h fuel.
  - destruct r as [|x t];[apply Permutation_refl|].
    pose proof (more _ _ _ p x (or_introl eq_refl)) as le.
    rewrite <- (Permutation_length h) in le. lia.
  - destruct u as [|x u].
    + destruct r as [|x t];[apply Permutation_refl|].
      pose proof (more _ _ _ p x (or_introl eq_refl)) as le.
      rewrite <- (Permutation_length h) in le. cbn in le. lia.
    + set (a:=ReadPart q m (low (x::u))).
      assert (ha:In a r) by (apply (head_law q m r _ p h);unfold ltN,zero,total;cbn;lia).
      destruct (peel_law q m r (x::u) a ha h) as [t [f c]].
      pose proof (Permutation_length (with_part _ _ _ _ _ _ h f)) as j.
      rewrite length_app in j.
      assert (k:2<=a) by exact (proj1 (proj2 p _ ha)).
      pose proof (size_floor q m a k) as b.
      assert (ok:((2<=?a) && (a<=?length (x::u)))=true)
        by (rewrite andb_true_iff,!Nat.leb_le;lia).
      assert (next:length (cut (Strip q m a) (x::u))<=n)
        by (rewrite (Permutation_length c);lia).
      cbn [rounds]. fold a. rewrite ok.
      eapply Permutation_trans;[apply perm_skip|apply Permutation_sym;exact f].
      exact (ih _ t (stable _ _ _ _ _ p f) c next).
Qed.

Theorem recover_law : RecoverLaw.
Proof.
  intros q m r u p h. exact (iterate q m (length u) u r p h (Nat.le_refl _)).
Qed.

Theorem both_law : BothLaw.
Proof.
  intros r s u v [h [a b]]. destruct (width_law r s h) as [w z].
  pose proof (scale_law r u (proj1 h) a) as c.
  unfold EvenList,OddList. unfold eqN in c. rewrite c.
  split;[exact (recover_law _ _ _ _ w a)|exact (recover_law _ _ _ _ z b)].
Qed.

Theorem only_law : OnlyLaw.
Proof.
  intros r s t w u v f g.
  destruct (both_law _ _ _ _ f) as [p q]. destruct (both_law _ _ _ _ g) as [a b].
  split;[exact (Permutation_trans (Permutation_sym p) a)|exact (Permutation_trans (Permutation_sym q) b)].
Qed.

Lemma same_product r t (h:sameBag r t) : timesAll r=timesAll t.
Proof. induction h;cbn [timesAll];nia. Qed.

Theorem transport_law : TransportLaw.
Proof.
  intros r s t w u v [[ar [bs [le od]]] [a b]] p q.
  split.
  - split;[intros i hi;apply ar;eapply Permutation_in;[apply Permutation_sym;exact p|exact hi]|].
    split;[intros i hi;apply bs;eapply Permutation_in;[apply Permutation_sym;exact q|exact hi]|].
    unfold total. rewrite <- (Permutation_length q). split;assumption.
  - rewrite <- (same_product _ _ p).
    split;[exact (Permutation_trans a (sheet_perm _ _ _ _ p))|
           exact (Permutation_trans b (sheet_perm _ _ _ _ q))].
Qed.

Theorem test_law : TestLaw.
Proof.
  intros r s u v. unfold Check,Explains,Valid,atLeast,longEnough,eqB,andB,lit,total,iffP,both,
    allN,implies,has,leN,two,three.
  assert (hh:forall w,forallb (fun a=>2<=?a) w=true <-> (forall a,In a w -> 2<=a)).
  { intro w. rewrite forallb_forall. split;intros h x p;[apply Nat.leb_le,h,p|apply Nat.leb_le,h,p]. }
  pose proof (equality_law u (Sheet off (timesAll r) r)) as p.
  pose proof (equality_law v (Sheet lit (timesAll r) s)) as q.
  unfold iffP,eqB,lit in p,q. rewrite !andb_true_iff,!hh,Nat.leb_le,p,q. tauto.
Qed.

Theorem exact_law : ExactLaw.
Proof.
  intros u v. unfold Accept. split.
  - intro ok. exists (EvenList u),(OddList u v). apply test_law,ok.
  - intros [r [s h]]. destruct (both_law _ _ _ _ h) as [p q].
    apply test_law. eapply transport_law;[exact h|apply Permutation_sym,p|apply Permutation_sym,q].
Qed.

Theorem refuse_law : RefuseLaw.
Proof.
  intros u v. pose proof (exact_law u v) as h.
  unfold eqB,iffP,deny,lit,off in *. destruct (Accept u v);split;
    try discriminate;try reflexivity;intros z;[exfalso;apply z,h;reflexivity|intro p;apply h in p;discriminate].
Qed.

Lemma reorder u v w t (p:sameBag u w) (q:sameBag v t)
    (h:Possible u v) : Possible w t.
Proof.
  destruct h as [r [s [f [x y]]]].
  exists r,s. split;[exact f|].
  split;[exact (Permutation_trans (Permutation_sym p) x)|exact (Permutation_trans (Permutation_sym q) y)].
Qed.

Theorem shuffle_law : ShuffleLaw.
Proof.
  intros u v w t p q. unfold eqB. symmetry. destruct (Accept u v) eqn:e.
  - apply exact_law. exact (reorder _ _ _ _ p q (proj1 (exact_law _ _) e)).
  - apply refuse_law. intro h. apply (proj1 (refuse_law _ _) e).
    exact (reorder _ _ _ _ (Permutation_sym p) (Permutation_sym q) h).
Qed.

Theorem quota_law : QuotaLaw.
Proof.
  intros u v [r [s e]]. destruct (both_law _ _ _ _ e) as [a b].
  unfold eqN. rewrite (same_product _ _ a).
  symmetry. exact (scale_law r u (proj1 (proj1 e)) (proj1 (proj2 e))).
Qed.

Lemma twin x : MinimumCount [x;x]=2*x.
Proof. unfold MinimumCount,low,high,choose,sameN,total,zero,addN.
  change (Nat.min x x+Nat.max x (Nat.max x 0)=2*x). lia.
Qed.

Lemma twin_read x (hp:0<x) : EvenList [x;x]=[2].
Proof.
  assert (a:ReadPart off (2*x) (low [x;x])=2).
  { change (2*x/Nat.min x x=2). rewrite Nat.min_id,Nat.div_mul;lia. }
  assert (b:Strip off (2*x) 2=[x;x]).
  { change ([1*(2*x/2);2*x-1*(2*x/2)]=[x;x]).
    rewrite (Nat.mul_comm 2 x),Nat.div_mul by lia. f_equal;[lia|f_equal;lia]. }
  unfold EvenList,Decode. rewrite twin.
  change (rounds (ReadPart off (2*x)) (Strip off (2*x)) 2 [x;x]=[2]).
  cbn [rounds]. rewrite a. cbn [length]. rewrite b.
  cbn [cut eraseOne]. rewrite Nat.eqb_refl. cbn [eraseOne]. rewrite ?Nat.eqb_refl. reflexivity.
Qed.

Theorem double_law : DoubleLaw.
Proof.
  intros x v hx p. unfold ltN,one in hx.
  assert (a:timesAll (EvenList [x;x])=MinimumCount [x;x]) by exact (quota_law _ _ p).
  rewrite twin,twin_read in a by lia. cbn [timesAll] in a. lia.
Qed.

Theorem empty_law : EmptyLaw.
Proof.
  intros r s u v h. unfold iffP,total,eqN,zero.
  destruct (width_law _ _ (proj1 h)) as [p _].
  rewrite (Permutation_length (proj1 (proj2 h))).
  destruct r as [|a r];[reflexivity|].
  pose proof (more _ _ _ p a (or_introl eq_refl)) as h0.
  change (0<length (Sheet off (timesAll (a::r)) (a::r))) in h0.
  cbn [length]. lia.
Qed.

Theorem side_law : SideLaw.
Proof.
  intros q r s t w [f [g [_ [_ [b _]]]]] p.
  apply (only_law r s t w (Side off r s) (Side lit r s)).
  - split;[exact f|split;apply Permutation_refl].
  - split;[exact g|]. destruct q;split;assumption.
Qed.

Lemma valid_rows r s : longEnough r=true -> longEnough s=true ->
    3<=total s -> oddN (total s)=true -> Valid r s.
Proof.
  unfold longEnough. rewrite !forallb_forall. intros p q l o.
  split;[intros a ha;apply Nat.leb_le,p,ha|].
  split;[intros a ha;apply Nat.leb_le,q,ha|]. split;assumption.
Qed.

Theorem west_law : WestLaw.
Proof.
  assert (h:SameStory off blank West blank East).
  { unfold SameStory. split;[apply valid_rows;try reflexivity;cbn;lia|].
    split;[apply valid_rows;try reflexivity;cbn;lia|].
    split;[reflexivity|]. split;[reflexivity|]. split;[apply Permutation_refl|reflexivity]. }
  split;[exact h|]. intro p.
  pose proof (proj2 (side_law _ _ _ _ _ h p)) as t.
  assert (e:In 4 West) by (cbn;auto).
  pose proof (Permutation_in _ t e) as z. cbn in z. intuition discriminate.
Qed.

Theorem north_law : NorthLaw.
Proof.
  assert (h:SameStory lit North Wings South Wings).
  { unfold SameStory. split;[apply valid_rows;try reflexivity;cbn;lia|].
    split;[apply valid_rows;try reflexivity;cbn;lia|].
    split;[reflexivity|]. split;[reflexivity|]. split;[apply Permutation_refl|reflexivity]. }
  split;[exact h|]. intro p.
  pose proof (Permutation_length (proj1 (side_law _ _ _ _ _ h p))) as t.
  discriminate.
Qed.
