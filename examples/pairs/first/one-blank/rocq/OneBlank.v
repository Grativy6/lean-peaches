From Stdlib Require Import Arith PeanoNat List Bool Lia NArith ClassicalDescription.
Import ListNotations.
Open Scope nat_scope.

Definition allN (p : nat -> Prop) := forall n, p n.
Definition allType (p : Type -> Prop) := forall A, p A.
Definition allLists (A : Type) (p : list A -> Prop) := forall r, p r.
Definition allFlag (A : Type) (p : (A->bool) -> Prop) := forall f, p f.
Definition both (a b : Prop) := a /\ b.
Definition either (a b : Prop) := a \/ b.
Definition iffP (a b : Prop) := a <-> b.
Definition implies (a b : Prop) := a -> b.
Definition deny (p : Prop) := ~p.
Definition leN (a b : nat) := a<=b.
Definition eqN (a b : nat) := a=b.
Definition fee (n : nat) := (n-6+8)/9.

(* Unicode scalar values. The word test uses only ASCII ranges. *)
Definition Code := {c:N | (c<55296 \/ 57343<c /\ c<=1114111)%N}.
Definition asciiCode (n:N) : Code.
Proof.
  destruct (N.ltb n 128) eqn:h.
  - exists n. left. apply N.ltb_lt in h. lia.
  - exists 32%N. left. exact eq_refl.
Defined.
Definition space := asciiCode 32.
Definition underscore := asciiCode 95.
Definition letter := asciiCode 120.
Definition punctuation := asciiCode 33.
Definition norm (c:Code) : N :=
  let i:=proj1_sig c in
  if ((48<=?i) && (i<=?57) || (65<=?i) && (i<=?90) ||
      (97<=?i) && (i<=?122) || (i=?95))%N then i else 32%N.
Definition blank c := norm c=32%N.
Definition pattern i := nth i [32%N;103%N;114%N;101%N;109%N;108%N;105%N;110%N;32%N] 32%N.
Definition Text := nat -> Code.
Definition cell n (a:Text) i := if (1<=?i) && (i<=?n) then norm (a i) else 32%N.
Definition occurs n (a:Text) s := s<n-6 /\ forall d, d<9 -> cell n a (s+d)=pattern d.
Definition noCert n (a:Text) seen :=
  forall b:Text, (forall i, In i seen -> b i=a i) -> ~exists s, occurs n b s.
Definition possibleNo n k := exists a seen, (forall i, In i seen -> 1<=i /\ i<=n) /\
  length seen<=k /\ noCert n a seen.

Definition distinct (A:Type) (r:list A) := NoDup r.
Definition containsCore (A:Type) (r:list A) (a b:A->bool) :=
  forall i, In i r -> a i=true -> b i=true.
Fixpoint gain (A:Type) (r:list A) (a b:A->bool) : nat :=
  match r with
  | [] => 0
  | i::t => (if negb (a i) && b i then 1 else 0) + gain A t a b
  end.
Definition attainable (A:Type) (r:list A) (k c:A->bool) n :=
  exists a, containsCore A r k a /\ containsCore A r a c /\ gain A r a c=n.
Definition allText (p:Text->Prop) := forall a, p a.
Definition allChar (p:Code->Prop) := forall c, p c.
Definition solo a i := noCert 15 a [i].
Definition mismatch (c:Code) := forall d, d<9 -> norm c <> pattern d.
Definition page (c:Code) i :=
  if Nat.eqb i 8 then c else asciiCode (pattern (if i <? 8 then i else i-8)).
Definition hit c := occurs 15 (page c).
Definition independent n := attainable bool [false;true] (fun _ => false) (fun _ => true) n.
Definition joined n :=
  exists (c:Code) (a:bool -> bool), (forall i, a i =true <-> hit c (if i then 8 else 0)) /\
    gain bool [false;true] a (fun _ => true) = n.

Definition BestLaw : Prop :=
allN (fun n => allN (fun k =>
  iffP (possibleNo n k) (leN (fee n) k)))
.

Definition RangeLaw : Prop :=
allType (fun A => allLists A (fun r => allFlag A (fun k => allFlag A (fun c =>
  implies (distinct A r) (implies (containsCore A r k c) (allN (fun n =>
    iffP (attainable A r k c n) (leN n (gain A r k c)))))))))
.

Definition SingleLaw : Prop :=
allText (fun a => allN (fun i =>
  iffP (solo a i) (both (eqN i 8) (mismatch (a 8)))))
.

Definition WindowLaw : Prop :=
allChar (fun c => allN (fun s =>
  iffP (hit c s) (both (blank c) (either (eqN s 0) (eqN s 8)))))
.

Definition IndependentLaw : Prop :=
allN (fun n => iffP (independent n) (leN n 2))
.

Definition JoinedLaw : Prop :=
allN (fun n => iffP (joined n) (either (eqN n 0) (eqN n 2)))
.

Definition GapLaw : Prop :=
both (independent 1) (deny (joined 1))
.

Definition BoundaryLaw : Prop :=
both (hit space 0) (both (hit punctuation 8)
  (both (deny (hit underscore 0)) (deny (hit letter 8))))
.

Lemma normalized d : d<9 ->
   norm (asciiCode (pattern d)) = pattern d /\ norm letter <> pattern d.
Proof.
  intro bound. do 9 (destruct d as [|d]; [split; [reflexivity|discriminate]|]). lia.
Qed.

Definition block n (a:Text) seen s d :=
  In (s+d) seen /\ 1<=s+d /\ s+d<=n /\ norm (a (s+d)) <> pattern d.

Lemma some_block n a seen s m :
  (exists d, d<m /\ block n a seen s d) \/
  (forall d, d<m -> ~block n a seen s d).
Proof.
  induction m as [|m ih]; [right; intros; lia|].
  destruct ih as [[i [lt b]]|free].
  - left. exists i. split; [lia|assumption].
  - assert (step : block n a seen s m \/ ~ block n a seen s m).
    { unfold block. destruct (in_dec Nat.eq_dec (s+m) seen);
        destruct (le_dec 1 (s+m)), (le_dec (s+m) n);
        destruct (N.eq_dec (norm (a (s+m))) (pattern m)); tauto. }
    destruct step as [ok|miss].
    + left. exists m. split; [lia|assumption].
    + right. intros d small. destruct (Nat.eq_dec d m) as [->|diff]; [exact miss|apply free;lia].
Qed.

Lemma internal n (b:Text) i : 1<=i -> i<=n -> cell n b i=norm (b i).
Proof.
  intros l h. unfold cell. now rewrite (proj2 (Nat.leb_le _ _) l),(proj2 (Nat.leb_le _ _) h).
Qed.

Lemma no_iff n a seen :
  noCert n a seen <-> forall s, s<n-6 -> exists d, d<9 /\ block n a seen s d.
Proof.
  split.
  - intros cert s start. destruct (some_block n a seen s 9) as [ok|none]; [exact ok|].
    exfalso.
    set (b:=fun i => if in_dec Nat.eq_dec i seen then a i else asciiCode (pattern (i-s))).
    assert (agree : forall i, In i seen -> b i=a i).
    { intros i mem. unfold b. destruct (in_dec Nat.eq_dec i seen); tauto. }
    apply (cert b agree). exists s. split; [assumption|].
    intros d hd. unfold cell.
    destruct ((1<=?s+d) && (s+d<=?n)) eqn:range.
    + rewrite andb_true_iff,!Nat.leb_le in range. unfold b.
      destruct (in_dec Nat.eq_dec (s+d) seen) as [known|unknown].
      * destruct (N.eq_dec (norm (a (s+d))) (pattern d)) as [eq|ne]; [assumption|].
        exfalso. apply (none d hd). unfold block. tauto.
      * replace (s+d-s) with d by lia. exact (proj1 (normalized d hd)).
    + rewrite andb_false_iff,!Nat.leb_gt in range.
      assert (d=0 \/ d=8) by lia. destruct H as [-> | ->]; reflexivity.
  - intros every b agree [s [start hit]].
    destruct (every s start) as [d [hd [mem [lo [hi wrong]]]]].
    apply wrong. rewrite <- (agree _ mem), <- (internal n b _ lo hi). exact (hit d hd).
Qed.

Lemma quotient n : n=9*(n/9)+n mod 9 /\ n mod 9 < 9.
Proof. split; [apply Nat.div_mod;lia|apply Nat.mod_upper_bound;lia]. Qed.

Lemma no_lower n a seen : noCert n a seen -> fee n<=length seen.
Proof.
  intro cert.
  assert (inc : incl (seq 0 (fee n)) (map (fun i=>i/9) seen)).
  { intros j hj. apply in_seq in hj. unfold fee in hj.
    destruct (quotient (n-6+8)).
    destruct (proj1 (no_iff n a seen) cert (9*j) ltac:(lia)) as [d [small [mem _]]].
    apply in_map_iff. exists (9*j+d). split; [symmetry;apply (Nat.div_unique _ _ _ d);lia|exact mem]. }
  pose proof (NoDup_incl_length (seq_NoDup _ _) inc) as h.
  now rewrite length_seq, length_map in h.
Qed.

Definition stops n := map (fun j=>Nat.min n (9*j+8)) (seq 0 (fee n)).
Lemma stops_ok n i : In i (stops n) -> 1<=i /\ i<=n.
Proof.
  intro h. apply in_map_iff in h as [j [<- h]]. apply in_seq in h.
  unfold fee in h. destruct (quotient (n-6+8)). lia.
Qed.

Theorem best_law : BestLaw.
Proof.
  intros n k. split.
  - intros [a [seen [_ [cost cert]]]]. unfold leN. pose proof (no_lower n a seen cert). lia.
  - intro enough. exists (fun _ => letter), (stops n).
    split; [apply stops_ok|]. split.
    + unfold stops. rewrite length_map,length_seq. exact enough.
    + apply (proj2 (no_iff _ _ _)). intros s start.
      set (j:=s/9). set (i:=Nat.min n (9*j+8)).
      destruct (quotient s) as [eq small]. fold j in eq.
      destruct (quotient (n-6+8)) as [eq2 small2].
      assert (mem : In i (stops n)).
      { apply in_map_iff. exists j. split; [reflexivity|]. apply in_seq. unfold fee. lia. }
      assert (range : s<=i /\ i-s<9) by (unfold i;lia).
      exists (i-s). split; [lia|]. unfold block.
      replace (s+(i-s)) with i by lia. pose proof (stops_ok n i mem).
      split; [assumption|split; [lia|split; [lia|]]]. exact (proj2 (normalized _ (proj2 range))).
Qed.

Theorem single_law : SingleLaw.
Proof.
  intros a i. split.
  - intro h. pose proof (proj1 (no_iff 15 a [i]) h) as ok.
    destruct (ok 0 ltac:(lia)) as [u [lu [mu _]]].
    destruct (ok 8 ltac:(lia)) as [v [lv [mv _]]].
    cbn in mu,mv. assert (same : i=8) by lia. split; [exact same|].
    intros d hd. destruct (ok (8-d) ltac:(lia)) as [j [hj [mem [_ [_ ne]]]]].
    destruct mem as [atI|bad]; [|contradiction].
    replace (8-d+j) with 8 in ne by lia. replace j with d in ne by lia. exact ne.
  - intros [e miss]. unfold eqN in e. subst i. apply (proj2 (no_iff 15 _ _)).
    intros s hs. exists (8-s). split; [lia|]. unfold block.
    replace (s+(8-s)) with 8 by lia. split; [now left|].
    split; [lia|split; [lia|apply miss; lia]].
Qed.

Lemma gain_agrees A (c a b:A->bool) r :
  (forall i, In i r -> a i = b i) -> gain A r a c = gain A r b c.
Proof.
  induction r as [|i r ih]; [reflexivity|].
  intro eq. cbn [gain]. rewrite (eq i ltac:(now left)), ih; [reflexivity|].
  intros j mem. apply eq. now right.
Qed.

Lemma bound A r k c n : attainable A r k c n -> n<=gain A r k c.
Proof.
  intros [a [ka [ac <-]]]. clear ac. induction r as [|x r ih]; [cbn;lia|].
  assert (smaller : containsCore A r k a) by (intros i mem; apply ka; now right).
  specialize (ih smaller). specialize (ka x ltac:(now left)).
  cbn [gain]. destruct (k x),(a x),(c x); cbn in *; intuition congruence || lia.
Qed.

Lemma interval A (dec : forall i j:A, {i=j}+{i<>j}) (r:list A) (k c:A->bool) :
    NoDup r -> containsCore A r k c ->
    forall n, n<=gain A r k c -> attainable A r k c n.
Proof.
  intro distinct'. induction distinct' as [|x r absent' unique ih].
  - intros _ n tiny. exists k. unfold containsCore. cbn in *. intuition lia.
  - intros kc n lim.
    assert (old : containsCore A r k c) by (intros i mem; apply kc; now right).
    set (cap:=gain A r k c).
    destruct (ih old (Nat.min n cap) (Nat.le_min_r _ _)) as [a [ka [ac count]]].
    set (new := if n <=? cap then c x else k x).
    set (b := fun j => if dec j x then new else a j).
    assert (eq : b x = new) by (unfold b;destruct (dec x x);congruence).
    assert (same : forall i, In i r -> b i=a i).
    { intros i mem. unfold b. destruct (dec i x) as [->|]; [contradiction|reflexivity]. }
    specialize (kc x ltac:(now left)).
    exists b. split.
    + intros i [<-|mem].
      * rewrite eq. unfold new. destruct (n<=?cap); auto.
      * rewrite (same i mem). exact (ka i mem).
    + split.
      * intros i [<-|mem].
        -- rewrite eq. unfold new. destruct (n<=?cap); auto.
        -- rewrite (same i mem). exact (ac i mem).
      * cbn [gain]. rewrite eq, (gain_agrees A c b a r same),count.
        cbn [gain] in lim. fold cap in lim. unfold new.
        destruct (Nat.leb_spec0 n cap);destruct (c x),(k x); cbn in *; lia.
Qed.

Theorem range_law : RangeLaw.
Proof.
  intros A r k c uniq kc n. split; [exact (bound A r k c n)|].
  apply (interval A (fun i j=>excluded_middle_informative (i=j)) r k c uniq kc n).
Qed.

Theorem independent_law : IndependentLaw.
Proof.
  intro n. split; [apply (bound bool [false;true] (fun _=>false) (fun _=>true) n)|].
  apply (interval bool Bool.bool_dec [false;true] (fun _=>false) (fun _=>true)).
  - repeat constructor; cbn; intuition discriminate.
  - intros i _ _. reflexivity.
Qed.

Theorem window_law : WindowLaw.
Proof.
  intros ch s. split.
  - intros [valid all].
    assert (one:=all 1 ltac:(lia)). assert (two:=all 2 ltac:(lia)).
    destruct s as [|[|[|[|[|[|[|[|[|s]]]]]]]]].
    + split; [exact (all 8 ltac:(lia))|now left].
    + discriminate one.
    + discriminate one.
    + discriminate one.
    + discriminate one.
    + discriminate one.
    + discriminate one.
    + discriminate two.
    + split; [exact (all 0 ltac:(lia))|now right].
    + lia.
  - intros [yes [atZero|atEight]];unfold eqN in *; subst s;
      split; [lia| |lia|];intros d hd;
      do 9 (destruct d as [|d]; [first [reflexivity|exact yes]|]); lia.
Qed.

Theorem joined_law : JoinedLaw.
Proof.
  intro n. split.
  - intros [ch [a [ok count]]].
    assert (l : a false = true <-> blank ch).
    { rewrite ok. change (hit ch 0 <-> blank ch).
      rewrite (window_law ch 0). unfold both,either,eqN. intuition. }
    assert (h : a true = true <-> blank ch).
    { rewrite ok. change (hit ch 8 <-> blank ch).
      rewrite (window_law ch 8). unfold both,either,eqN. intuition. }
    cbn [gain] in count. unfold either,eqN. destruct (a false),(a true);cbn in *;intuition congruence.
  - intros [z|b];unfold eqN in *; subst n.
    + exists space,(fun _=>true). split; [|reflexivity].
      intros i. split; [|reflexivity]. intros _. apply (proj2 (window_law _ _)).
      split; [reflexivity|destruct i;[right|left];reflexivity].
    + exists letter,(fun _=>false). split; [|reflexivity].
      intro i. split; [discriminate|]. intro yes.
      pose proof (proj1 (proj1 (window_law _ _) yes)) as bad.
      unfold blank in bad. discriminate bad.
Qed.

Theorem gap_law : GapLaw.
Proof.
  split; [apply (proj2 (independent_law 1));unfold leN;lia|].
  intro h. apply (proj1 (joined_law 1)) in h. unfold either,eqN in h. lia.
Qed.

Theorem boundary_law : BoundaryLaw.
Proof.
  split; [apply (proj2 (window_law _ _));split; [reflexivity|now left]|].
  split; [apply (proj2 (window_law _ _));split; [reflexivity|now right]|].
  split; intro h;pose proof (proj1 (proj1 (window_law _ _) h)) as bad;
    unfold blank in bad;discriminate bad.
Qed.
