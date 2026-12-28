From Stdlib Require Import Arith PeanoNat Lia List Bool ZArith.
Require RowScale OddArithmetic ShortPrice.
Require Import CheckPascal PolynomialRows CertifiedRows ProofRows5.
Import ListNotations.
Open Scope nat_scope.

Definition Panel := list nat.
Definition bound (k:nat) : Z := if Nat.eqb k 11 then 332640%Z else 360360%Z.
Definition target (k:nat) := 2*k+1.
Definition allowed (k:nat) := k=11 \/ k=13.
Definition candidate (k n:nat) := target k <= n /\ (Z.of_nat n + 1 | bound k)%Z.
Definition amount (k:nat) (n:Z) := (poly k n / fact k)%Z.
Definition sample (k n:nat) := amount k (Z.of_nat n).
Definition lampList (k:nat) (n:Z) :=
  filter (fun i=>Z.testbit (amount k n) (Z.of_nat i)) (seq 0 18).
Definition lamps k n := lampList k (Z.of_nat n).
Definition sees (xs ys:Panel) := exists i, In i xs /\ In i ys.
Definition valid (p:Panel) := forall i, In i p -> i<18.
Definition widthCost n k :=
  Nat.log2_up (RowScale.ways n k + (if Nat.ltb k n then 1 else 0)) =
  S (Nat.log2_up (RowScale.ways n k)).
Definition full := RowScale.hit.
Definition works (p:Panel) := valid p /\ forall k n, allowed k -> candidate k n ->
  (~sees p (lamps k n) <-> widthCost n k).
Definition rows (k:nat) := flat_map (fun a =>
  let d:=Z.of_nat a in let m:=bound k in
  if (0 <? d)%Z && (m mod d =? 0)%Z && (d <=? m/d)%Z then
    filter (fun x => (Z.of_nat (target k) <? x)%Z) [d;(m/d)%Z]
  else []) (seq 0 601).
Definition roster (k total:nat) :=
  length (rows k)=total /\ NoDup (rows k) /\
  forall n, candidate k n <-> In (Z.of_nat n+1)%Z (rows k).
Definition identifies (b:nat) := forall n, candidate 13 n ->
  (sample 13 n mod bits b = bits 26 mod bits b)%Z -> n=27.
Definition shared (b:nat) := forall k n, allowed k -> candidate k n ->
  (sample k n mod bits b = bits 22 mod bits b \/
   sample k n mod bits b = bits 26 mod bits b)%Z -> n=target k.
Definition allN (p:nat->Prop) := forall n,p n.
Definition allPanels (p:Panel->Prop) := forall x,p x.
Definition both (p q:Prop) := p /\ q.
Definition iffP (p q:Prop) := p <-> q.
Definition given (p q:Prop) := p -> q.
Definition eqN (n m:nat) := n=m.
Definition leN (n m:nat) := n<=m.
Definition panel : Panel := [3;5;8;9;11;13;17].
Definition lengthP (p:Panel) := length p.
Definition subsetP (p q:Panel) := incl p q.
Definition shortlist : list (nat * Z) := [
  (11,4619%Z);(11,791%Z);(13,461%Z);(13,359%Z);(11,10079%Z);(11,3695%Z);(13,2573%Z);(11,87%Z);
  (11,263%Z);(13,1539%Z);(13,923%Z);(13,71%Z);(13,615%Z);(13,5004%Z);(11,12319%Z);(13,29%Z);
  (11,659%Z);(11,6929%Z);(13,2001%Z);(13,285%Z);(11,1583%Z);(13,139%Z);(11,188%Z);(13,89%Z)].

Definition readAt (k n i:nat) := Z.testbit (sample k n) (Z.of_nat i).
Definition label k n := if Nat.eqb n (target k) then k else 0.
Definition fits23 (p:Panel) := forall i, In i p -> i<23.
Definition resolves (p:Panel) := fits23 p /\
  forall k n j, allowed k -> candidate k n -> allowed j ->
    (forall i, In i p -> readAt k n i = readAt j (target j) i) -> k=j /\ n=target k.
Definition eight := 22 :: panel.

Inductive Tree := leaf (answer:nat) | ask (i:nat) (low high:Tree).
Fixpoint legal t := match t with leaf _ => True | ask i l r => i<23 /\ legal l /\ legal r end.
Fixpoint depth t := match t with leaf _=>0 | ask _ l r=>S (Nat.max (depth l) (depth r)) end.
Fixpoint eval (t:Tree) (f:nat->bool) :=
  match t with leaf z=>z | ask i l r=>if f i then eval r f else eval l f end.
Definition solves t := legal t /\
  forall k n, allowed k -> candidate k n -> eval t (readAt k n)=label k n.
Fixpoint path (p:Panel) (k:nat) :=
  match p with []=>leaf k | i::is'=>ask i (path is' k) (leaf 0) end.
Definition smart := ask 22 (path [12;13;15;19;20] 13) (path [12;18;19;20;21] 11).
Definition allTrees (p:Tree->Prop) := forall t,p t.
Definition falseAlarm (k n:nat) :=
  ~candidate k n /\ ~widthCost n k /\ ~sees panel (lamps k n).

Definition PowerLaw : Prop :=
  allN (fun n => allN (fun k => iffP (widthCost n k) (full n k)))
.

Definition OddLaw : Prop :=
  allN (fun n =>
    both (iffP (widthCost n 5) (eqN n 11))
      (both (iffP (widthCost n 7) (eqN n 15)) (iffP (widthCost n 9) (eqN n 19))))
.

Definition ElevenLaw : Prop :=
  allN (fun n => iffP (widthCost n 11) (eqN n 23))
.

Definition ThirteenLaw : Prop :=
  allN (fun n => iffP (widthCost n 13) (eqN n 27))
.

Definition GateLaw : Prop :=
  allN (fun k => allN (fun n => given (allowed k)
    (given (widthCost n k) (candidate k n))))
.

Definition RosterLaw : Prop :=
  both (roster 11 173) (roster 13 171)
.

Definition TwelveLaw : Prop :=
  allN (fun b => iffP (identifies b) (leN 12 b))
.

Definition SharedLaw : Prop :=
  allN (fun b => iffP (shared b) (leN 18 b))
.

Definition PanelLaw : Prop :=
  works panel
.

Definition UniqueLaw : Prop :=
  allPanels (fun p => given (works p) (given (leN (lengthP p) 7)
    (both (eqN (lengthP p) 7) (both (subsetP panel p) (subsetP p panel)))))
.

Definition EightLaw : Prop :=
  both (resolves eight) (both (eqN (lengthP eight) 8)
    (allPanels (fun p => given (resolves p) (leN 8 (lengthP p)))))
.

Definition SixLaw : Prop :=
  both (solves smart) (both (eqN (depth smart) 6)
    (allTrees (fun t => given (solves t) (leN 6 (depth t)))))
.

Definition OutsideLaw : Prop :=
  both (falseAlarm 11 91) (falseAlarm 13 74)
.

Lemma width_edge m (h : 0<m) :
  Nat.log2_up (S m)=S (Nat.log2_up m) <-> exists b,m=2^b.
Proof.
  split.
  - intro e. exists (Nat.log2_up m).
    destruct (Nat.eq_dec m 1) as [E|E];[now subst m|].
    pose proof (Nat.log2_up_spec m ltac:(lia)) as A.
    assert (high : ~S m<=2^(Nat.log2_up m)).
    { intro L. apply (proj1 (Nat.log2_up_le_pow2 (S m) (Nat.log2_up m) ltac:(lia))) in L. lia. }
    lia.
  - intros [b E]. subst m. rewrite Nat.log2_up_succ_pow2,Nat.log2_up_pow2;lia.
Qed.

Theorem power_law : PowerLaw.
Proof.
  intros n k. unfold iffP,widthCost,full,RowScale.hit,OddArithmetic.power.
  pose proof (RowScale.larger n 0 k (Nat.le_0_l _)) as p.
  change (1<=RowScale.ways n k) in p.
  destruct (Nat.ltb_spec k n).
  - rewrite Nat.add_1_r,width_edge by lia. tauto.
  - rewrite Nat.add_0_r. split;[lia|intros [L Q];lia].
Qed.

(* Room B's certified row checker and the five corresponding sample lists.
   The check covers arbitrary n. It does not assume n is on either roster. *)
Lemma odd5 : unique 5.
Proof.
  apply (certify 5 3 1 10 0 1 60 rows5).
  - lia.
  - exists 2. reflexivity.
  - exact deep5.
  - vm_compute; reflexivity.
Qed.

Lemma odd7 : unique 7.
Proof.
  apply (certify 7 4 1 10 0 1 420 rows7).
  - lia.
  - exists 3. reflexivity.
  - exact deep7.
  - vm_compute; reflexivity.
Qed.

Lemma odd9 : unique 9.
Proof.
  apply (certify 9 7 1 18 0 1 2520 rows9).
  - lia.
  - exists 4. reflexivity.
  - exact deep9.
  - vm_compute; reflexivity.
Qed.

Lemma odd11 : unique 11.
Proof.
  apply (certify 11 8 1 15 0 2 27720 rows11).
  - lia.
  - exists 5. reflexivity.
  - exact deep11.
  - vm_compute; reflexivity.
Qed.

Lemma odd13 : unique 13.
Proof.
  apply (certify 13 10 1 25 0 1 360360 rows13).
  - lia.
  - exists 6. reflexivity.
  - exact deep13.
  - vm_compute; reflexivity.
Qed.

Theorem odd_law : OddLaw.
Proof.
  intro n. split; [exact (iff_trans (power_law n 5) (odd5 n))|].
  split; [exact (iff_trans (power_law n 7) (odd7 n))|exact (iff_trans (power_law n 9) (odd9 n))].
Qed.

Theorem eleven_law : ElevenLaw.
Proof.
  intro n. exact (iff_trans (power_law n 11) (odd11 n)).
Qed.

Theorem thirteen_law : ThirteenLaw.
Proof.
  intro n. exact (iff_trans (power_law n 13) (odd13 n)).
Qed.

Lemma common_Z k n (M:Z) (check:multiple k M=true)
    (j:nat) (H : Nat.divide (S n) (RowScale.common k*j)) :
    (Z.of_nat n + 1 | M * Z.of_nat j)%Z.
Proof.
  destruct (multiple_ok _ _ check) as [p v].
  assert (least: Nat.divide (RowScale.common k) (Z.to_nat M)).
  { apply RowScale.least. intros i hi. apply uncast. rewrite Z2Nat.id by lia. exact (v i hi). }
  assert (g : Nat.divide (S n) (Z.to_nat M * j)).
  { eapply Nat.divide_trans;[exact H|]. now apply Nat.mul_divide_mono_r. }
  apply cast_div in g. rewrite Nat2Z.inj_succ,Nat2Z.inj_mul,Z2Nat.id in g by lia.
  now replace (Z.of_nat n + 1)%Z with (Z.succ (Z.of_nat n)) by lia.
Qed.

Theorem gate_law : GateLaw.
Proof.
  intros k n a h. pose proof (proj1 (power_law n k) h) as H.
  split;[exact (proj1 (ShortPrice.half_count _ _ H))|].
  destruct a as [a|a];subst k.
  - assert (G:RowScale.covers 11 12).
    { apply (RowScale.limit 5); [lia|]. intro. exists 3. reflexivity. }
    apply (common_Z 11 n 27720 eq_refl 12 (G n H)).
  - assert (G:RowScale.covers 13 1).
    { apply (RowScale.limit 6); [lia|]. intros [u E]. exfalso.
      change (14=2^u) in E. destruct (le_dec 4 u).
      - assert (Q : 16<=2^u) by exact (Nat.pow_le_mono_r 2 4 u ltac:(lia) l). lia.
      - assert (Q : 2^u<=8) by exact (Nat.pow_le_mono_r 2 u 3 ltac:(lia) ltac:(lia)). lia. }
    apply (common_Z 13 n 360360 eq_refl 1 (G n H)).
Qed.

Lemma pos_bound k : (0<bound k<=360360)%Z.
Proof.
  unfold bound. destruct (k=?11); lia.
Qed.

Lemma small_pair k (x y:Z) (hx : (Z.of_nat (target k)<x)%Z)
    (p : (0<y)%Z) (e : bound k=(x*y)%Z) : In x (rows k).
Proof.
  assert (take : forall i j:Z, (0<i<=j)%Z -> bound k=(i*j)%Z ->
       x=i \/ x=j -> In x (rows k)).
  { intros i j lower eq name. unfold rows. apply in_flat_map.
    exists (Z.to_nat i). split.
    - apply in_seq. pose proof (pos_bound k).
      assert (L:(i<601)%Z).
      { destruct (Z_lt_ge_dec i 601); [assumption|]. nia. }
      lia.
    - rewrite Z2Nat.id by lia.
      assert (v: (bound k / i)%Z=j) by (rewrite eq,Z.mul_comm,Z.div_mul;lia).
      assert (div: (bound k mod i)%Z=0%Z).
      { apply Z.mod_divide;[lia|]. exists j. nia. }
      rewrite v,div,(proj2 (Z.ltb_lt 0 i) ltac:(lia)),(proj2 (Z.leb_le i j) ltac:(lia)).
      apply filter_In. split;[cbn;intuition congruence|now apply Z.ltb_lt]. }
  destruct (Z_le_dec x y);[apply (take x y)|apply (take y x)]; intuition nia.
Qed.

Lemma rows_iff k n : candidate k n <-> In (Z.of_nat n+1)%Z (rows k).
Proof.
  split.
  - intros [l [y E]]. apply (small_pair _ _ y);pose proof (pos_bound k);nia.
  - intro H. unfold rows in H. apply in_flat_map in H.
    destruct H as [d [_ H]].
    set (i:=Z.of_nat d) in *.
    destruct (((0 <? i)%Z && (bound k mod i =? 0)%Z && (i <=? bound k/i)%Z)%bool)
      eqn:ok; [|contradiction].
    rewrite !andb_true_iff, Z.ltb_lt,Z.eqb_eq,Z.leb_le in ok.
    destruct ok as [[pos div] _].
    apply filter_In in H. destruct H as [member low]. apply Z.ltb_lt in low.
    split; [lia|]. cbn in member. destruct member as [E|[E|[]]].
    + rewrite <- E. apply Z.mod_divide; lia.
    + exists i. rewrite <- E. now apply Z.div_exact;[lia|].
Qed.

Theorem roster_law : RosterLaw.
Proof.
  split.
  - split;[vm_compute;reflexivity|]. split;[apply distinct_ok;vm_compute;reflexivity|exact (rows_iff 11)].
  - split;[vm_compute;reflexivity|]. split;[apply distinct_ok;vm_compute;reflexivity|exact (rows_iff 13)].
Qed.

Lemma read_count k n : sample k n=Z.of_nat (RowScale.ways n k).
Proof.
  unfold sample,amount. rewrite poly_eq,Z.mul_comm,Z.div_mul;[reflexivity|].
  induction k;[discriminate|]. cbn [fact]. nia.
Qed.

Lemma answer k n (h : allowed k) : widthCost n k <-> n=target k.
Proof.
  destruct h as [e|e];subst k;[exact (eleven_law n)|exact (thirteen_law n)].
Qed.

Definition touched (p r : Panel) :=
  existsb (fun i => existsb (Nat.eqb i) r) p.
Lemma touches p r : touched p r=true <-> sees p r.
Proof.
  unfold touched, sees. rewrite existsb_exists. split.
  - intros [i [m e]]. rewrite existsb_exists in e.
    destruct e as [j [q t]]. apply Nat.eqb_eq in t. subst. now exists j.
  - intros [i [m r']]. exists i. split; [exact m|].
    rewrite existsb_exists. exists i. split;[exact r'|apply Nat.eqb_refl].
Qed.

Definition finds k x :=
  (Z.eqb x (Z.of_nat (target k)+1) || touched panel (lampList k (x-1)))%bool.

Lemma checked k (h : allowed k) : forallb (finds k) (rows k)=true.
Proof.
  destruct h as [e|e];subst k;vm_compute;reflexivity.
Qed.

Theorem panel_law : PanelLaw.
Proof.
  split.
  - intros i hi. unfold panel in hi. cbn in hi. lia.
  - intros k n a c. rewrite (answer _ _ a). split.
    + intro no. pose proof (checked _ a) as T. rewrite forallb_forall in T.
      specialize (T _ (proj1 (rows_iff _ _) c)). unfold finds in T.
      rewrite orb_true_iff,Z.eqb_eq,touches in T.
      replace (Z.of_nat n+1-1)%Z with (Z.of_nat n) in T by ring.
      destruct T; [lia|contradiction].
    + intros E [i [_ m]]. subst n.
      assert (lamps k (target k)=[]) as z by (destruct a as [e|e];subst k;vm_compute;reflexivity).
      now rewrite z in m.
Qed.

Lemma reduce b c (l:c<=b) (x y:Z) (same : (x mod bits b=y mod bits b)%Z) :
    (x mod bits c=y mod bits c)%Z.
Proof.
  assert (d : (bits c | bits b)%Z).
  { exists (bits (b-c)). rewrite Z.mul_comm,<-concat. f_equal. lia. }
  pose proof (f_equal (fun z=> (z mod bits c)%Z) same) as h.
  cbn beta in h. now rewrite !Z.mod_mod_divide in h by exact d.
Qed.

Lemma mask18 k n (a : allowed k) (c : candidate k n)
    (z : (sample k n mod bits 18 = 0)%Z) : n=target k.
Proof.
  apply (proj1 (answer _ _ a)).
  apply (proj1 (proj2 panel_law k n a c)).
  intros [i [m h]]. apply filter_In in h. destruct h as [_ hit].
  pose proof (proj1 panel_law i m).
  pose proof (f_equal (fun x=>Z.testbit x (Z.of_nat i)) z) as V.
  cbn beta in V. unfold bits in V. rewrite Z.testbit_mod_pow2, Z.testbit_0_l in V by lia.
  rewrite (proj2 (Z.ltb_lt (Z.of_nat i) (Z.of_nat 18)) ltac:(lia)) in V. cbn [andb] in V.
  unfold sample in V. congruence.
Qed.

Theorem shared_law : SharedLaw.
Proof.
  intro b. unfold iffP,leN. split.
  - intro S. destruct (le_dec 18 b);[assumption|].
    assert (m : candidate 11 791).
    { split;[unfold target;lia|]. exists 420%Z. vm_compute;reflexivity. }
    assert (v : (sample 11 791 mod bits 17=bits 22 mod bits 17)%Z) by (vm_compute;reflexivity).
    pose proof (S 11 791 (or_introl eq_refl) m (or_introl (reduce 17 b ltac:(lia) _ _ v))) as A.
    unfold target in A. lia.
  - intros lo k n a c [e|e];apply (mask18 k n a c).
    + rewrite (reduce b 18 lo _ _ e). vm_compute;reflexivity.
    + rewrite (reduce b 18 lo _ _ e). vm_compute;reflexivity.
Qed.

Definition finds12 (x:Z) :=
  (Z.eqb x 28 || negb (Z.eqb (amount 13 (x-1) mod bits 12) 0))%bool.
Lemma enough12 n (c:candidate 13 n) (z : (sample 13 n mod bits 12=0)%Z) : n=27.
Proof.
  assert (T:forallb finds12 (rows 13)=true) by (vm_compute;reflexivity).
  rewrite forallb_forall in T.
  specialize (T _ (proj1 (rows_iff _ _) c)). unfold finds12 in T.
  rewrite orb_true_iff,Z.eqb_eq,negb_true_iff,Z.eqb_neq in T.
  replace (Z.of_nat n+1-1)%Z with (Z.of_nat n) in T by ring.
  unfold sample in z. lia.
Qed.

Theorem twelve_law : TwelveLaw.
Proof.
  intro b. unfold iffP,leN. split.
  - intro S. destruct (le_dec 12 b) as [room|bad];[assumption|].
    set (n:=Z.to_nat 5147).
    assert (lo:27<=n /\ n<>27) by (unfold n;lia).
    assert (m:candidate 13 n).
    { split;[exact (proj1 lo)|]. exists 70%Z. unfold n. rewrite Z2Nat.id by lia. vm_compute;reflexivity. }
    assert (v:(sample 13 n mod bits 11=bits 26 mod bits 11)%Z).
    { unfold sample,n. rewrite Z2Nat.id by lia. vm_compute;reflexivity. }
    exact (False_rect _ (proj2 lo (S n m (reduce 11 b ltac:(lia) _ _ v)))).
  - intros lo n c v. apply (enough12 n c).
    rewrite (reduce b 12 lo _ _ v). vm_compute;reflexivity.
Qed.

Definition covers (p:Panel) (cs:list Panel) := forall c, In c cs -> sees p c.
Definition missed (i:nat) (c:Panel) := negb (existsb (Nat.eqb i) c).

Fixpoint audit (fuel:nat) (need:Panel) (cs:list Panel) : bool :=
  match cs with
  | [] => match need with []=>true | _=>false end
  | c::tail =>
    match fuel with
    | O => true
    | S k => forallb (fun i => audit k (remove Nat.eq_dec i need)
                                     (filter (missed i) tail)) c
    end
  end.

Lemma not_hit i c : missed i c=true -> ~ In i c.
Proof.
  unfold missed. rewrite negb_true_iff. intros H m.
  assert (existsb (Nat.eqb i) c=true).
  { apply existsb_exists. exists i. now rewrite Nat.eqb_refl. }
  congruence.
Qed.

Lemma audit_sound fuel : forall need cs p,
  audit fuel need cs=true -> length p<=fuel -> covers p cs -> incl need p.
Proof.
  induction fuel as [|k ih];intros need [|c cs] p T len G.
  - destruct need;[apply incl_nil_l|discriminate].
  - destruct (G c ltac:(now left)) as [i [v _]]. destruct p;[inversion v|cbn in len;lia].
  - destruct need;[apply incl_nil_l|discriminate].
  - destruct (G c ltac:(now left)) as [i [u v]].
    cbn [audit] in T. rewrite forallb_forall in T. specialize (T i v).
    assert (size : length (remove Nat.eq_dec i p)<=k).
    { pose proof (remove_length_lt Nat.eq_dec p i u). lia. }
    assert (rest : covers (remove Nat.eq_dec i p) (filter (missed i) cs)).
    { intros r h. apply filter_In in h. destruct h as [m w].
      destruct (G r (or_intror m)) as [x [xx yy]]. exists x.
      split; [|exact yy]. apply in_in_remove; [|exact xx].
      intro e. subst x. exact (not_hit i r w yy). }
    specialize (ih _ _ _ T size rest).
    intros x hx. destruct (Nat.eq_dec x i) as [e|e]; [now subst x|].
    pose proof (ih x (in_in_remove Nat.eq_dec need e hx)) as mem.
    exact (proj1 (in_remove Nat.eq_dec p x i mem)).
Qed.

Definition checkRow (p : nat * Z) :=
  let k:=fst p in let n:=snd p in
  ((k=?11)||(k=?13)) && (Z.of_nat (target k) <? n)%Z &&
      (bound k mod (n+1) =? 0)%Z.
Definition clauses := map (fun p=>lampList (fst p) (snd p)) shortlist.

Lemma live_rivals p (ok : works p) : covers p clauses.
Proof.
  assert (T:forallb checkRow shortlist=true) by (vm_compute;reflexivity).
  rewrite forallb_forall in T.
  intros c m. unfold clauses in m. apply in_map_iff in m.
  destruct m as [[k z] [E member]]. subst c. cbn [fst snd].
  specialize (T _ member). unfold checkRow in T. cbn [fst snd] in T.
  rewrite !andb_true_iff,orb_true_iff,!Nat.eqb_eq,Z.ltb_lt,Z.eqb_eq in T.
  destruct T as [[a lo] M].
  set (n:=Z.to_nat z).
  assert (eq : Z.of_nat n=z) by (unfold n;rewrite Z2Nat.id by lia;reflexivity).
  assert (validN : candidate k n).
  { split;[lia|]. rewrite eq. apply Z.mod_divide;lia. }
  assert (no : ~(~sees p (lamps k n))).
  { intro H. pose proof (proj1 (answer k n a) (proj1 (proj2 ok k n a validN) H)). lia. }
  unfold lamps in no. rewrite eq in no.
  apply touches. destruct (touched p (lampList k z)) eqn:w;[reflexivity|].
  exfalso. apply no. intro h. rewrite (proj2 (touches _ _) h) in w. discriminate.
Qed.

Lemma forced : audit 7 panel clauses = true.
Proof.
  vm_compute; reflexivity.
Qed.

Theorem unique_law : UniqueLaw.
Proof.
  intros p h small.
  pose proof (audit_sound 7 panel clauses p forced small (live_rivals p h)) as inc.
  assert (nd:NoDup panel).
  { unfold panel. repeat constructor;cbn;intuition lia. }
  pose proof (NoDup_incl_length nd inc) as lower.
  change (7<=length p) in lower. change (length p<=7) in small.
  split; [unfold eqN,lengthP;lia|].
  split;[exact inc|exact (NoDup_length_incl nd small inc)].
Qed.

Definition wideLamp (k:nat) (n:Z) :=
  filter (fun i => Z.testbit (amount k n) (Z.of_nat i)) (seq 0 22).
Definition mixed : list (nat * Z) := [
    (11,791%Z);(11,9239%Z);(11,10079%Z);(13,125%Z);(13,5004%Z);(11,83159%Z);(13,40039%Z);
  (13,1539%Z);(11,839%Z);(11,6929%Z);(13,155%Z);(13,8007%Z);(11,71%Z);(11,1119%Z);
  (13,2573%Z);(11,69%Z);(13,923%Z);(13,12011%Z);(11,3695%Z);(11,263%Z);(11,503%Z);
  (13,461%Z);(13,51479%Z);(13,263%Z);(13,1364%Z);(11,287%Z);(13,615%Z);(11,12319%Z);
  (11,239%Z);(13,29%Z);(13,2771%Z);(13,2001%Z);(13,1286%Z);(13,59%Z);(13,90089%Z);
  (13,1091%Z);(11,188%Z);(13,209%Z);(11,26%Z);(13,116%Z)].
Definition cold : list (nat * Z) := [
    (11,9239%Z);(13,5004%Z);(11,83159%Z);(13,40039%Z);(13,1539%Z);(11,87%Z);(11,71%Z);
  (11,69%Z);(11,263%Z);(13,263%Z);(11,59%Z);(13,1979%Z);(13,395%Z);(13,615%Z);
  (11,12319%Z);(13,2771%Z);(11,110879%Z);(11,395%Z);(13,90089%Z);(11,5543%Z);(13,43%Z)].
Definition obligations (xs:list (nat*Z)) :=
  [22] :: map (fun r=>wideLamp (fst r) (snd r)) xs.
Definition coldOK (p:nat*Z) :=
  checkRow p && negb (Z.testbit (amount (fst p) (snd p)) 22).

Lemma fixed_tests :
  audit 7 [23] (obligations mixed)=true /\ forallb checkRow mixed=true.
Proof.
  vm_compute;split;reflexivity.
Qed.

Lemma branch_tests :
  audit 5 [23] (obligations cold)=true /\ forallb coldOK cold=true.
Proof.
  vm_compute;split;reflexivity.
Qed.

Lemma record_bit k (a:allowed k) i (lo:i<23) :
    readAt k (target k) i=((k=?11) && (i=?22)).
Proof.
  assert (T:forallb (fun j=>Bool.eqb (readAt k (target k) j) ((k=?11)&&(j=?22)))
      (seq 0 23)=true).
  { destruct a as [E|E];subst k;vm_compute;reflexivity. }
  rewrite forallb_forall in T. specialize (T i ltac:(apply in_seq;lia)).
  now rewrite Bool.eqb_true_iff in T.
Qed.

Lemma in_gate k (a:allowed k) : candidate k (target k).
Proof.
  apply gate_law;[exact a|].
  apply (proj2 (answer _ _ a)). reflexivity.
Qed.

Lemma requirements (p:Panel) rows (head:In 22 p)
    (ok : forall k z, In (k,z) rows -> sees p (wideLamp k z)) :
   covers p (obligations rows).
Proof.
  intros q [E|m].
  - subst q. exists 22. split; [exact head|now left].
  - apply in_map_iff in m. destruct m as [[k z] [E mem]]. subst q. exact (ok k z mem).
Qed.

Lemma rival k z (check:checkRow (k,z)=true) :
    allowed k /\ Z.of_nat (Z.to_nat z)=z /\
    candidate k (Z.to_nat z) /\ Z.to_nat z<>target k.
Proof.
  unfold checkRow in check. cbn [fst snd] in check.
  rewrite !andb_true_iff,orb_true_iff,!Nat.eqb_eq,Z.ltb_lt,Z.eqb_eq in check.
  destruct check as [[A H] E]. split;[exact A|].
  assert (N:Z.of_nat (Z.to_nat z)=z) by (rewrite Z2Nat.id;lia).
  split; [exact N|]. split; [|lia].
  split; [lia|]. rewrite N. apply Z.mod_divide;lia.
Qed.

Lemma fixed_cover p (h:resolves p) : covers p (obligations mixed).
Proof.
  assert (start:In 22 p).
  { destruct (in_dec Nat.eq_dec 22 p) as [yes|no]; [exact yes|].
    assert (a:allowed 11) by (now left).
    assert (b:allowed 13) by (now right).
    assert (same:forall i,In i p -> readAt 11 (target 11) i = readAt 13 (target 13) i).
    { intros i m. pose proof (proj1 h _ m) as hi.
      rewrite (record_bit _ a _ hi),(record_bit _ b _ hi).
      rewrite (proj2 (Nat.eqb_neq i 22) ltac:(congruence)). reflexivity. }
    pose proof (proj2 h _ _ _ a (in_gate _ a) b same). lia. }
  apply requirements; [exact start|].
  intros k z member. pose proof (proj2 fixed_tests) as T.
  rewrite forallb_forall in T.
  destruct (rival k z (T _ member)) as [A [E [C late]]].
  set (n:=Z.to_nat z) in *.
  apply touches. destruct (touched p (wideLamp k z)) eqn:m;[reflexivity|].
  exfalso. set (j:=if readAt k n 22 then 11 else 13).
  assert (a:allowed j) by (unfold j,allowed;destruct (readAt k n 22);tauto).
  apply late. refine (proj2 (proj2 h k n j A C a _)).
  intros i hI. pose proof (proj1 h i hI) as lo.
  rewrite (record_bit j a i lo).
  destruct (Nat.eq_dec i 22) as [yes|ne].
  - subst i. unfold j. destruct (readAt k n 22);reflexivity.
  - rewrite (proj2 (Nat.eqb_neq i 22) ne),Bool.andb_false_r.
    destruct (readAt k n i) eqn:o; [|reflexivity]. exfalso.
    assert (X:sees p (wideLamp k z)).
    { exists i. split;[assumption|]. apply filter_In. split;[apply in_seq;lia|].
      unfold readAt,sample in o. now rewrite E in o. }
    rewrite (proj2 (touches _ _) X) in m. discriminate.
Qed.

Lemma fixed_plan : resolves eight.
Proof.
  split.
  - intros i m. unfold eight,panel in m. cbn in m. lia.
  - intros k n j a c b eq.
    assert (no : ~sees panel (lamps k n)).
    { intros [i [hi z]].
      apply filter_In in z. destruct z as [_ Z].
      pose proof (proj1 panel_law i hi) as lo.
      specialize (eq i (or_intror hi)).
      rewrite (record_bit _ b i ltac:(lia)), (proj2 (Nat.eqb_neq i 22) ltac:(lia)),Bool.andb_false_r in eq.
      change (readAt k n i=true) in Z. congruence. }
    pose proof (proj1 (answer _ _ a) (proj1 (proj2 panel_law k n a c) no)) as X.
    subst n. split; [|reflexivity].
    specialize (eq 22 (or_introl eq_refl)).
    rewrite (record_bit _ a 22 ltac:(lia)),(record_bit _ b 22 ltac:(lia)) in eq.
    destruct a as [e|e],b as [g|g]; subst;try reflexivity;discriminate.
Qed.

Theorem eight_law : EightLaw.
Proof.
  split; [exact fixed_plan|]. split;[reflexivity|]. intros p h.
  unfold leN,lengthP. destruct (le_dec 8 (length p)) as [ok|l];[assumption|].
  pose proof (audit_sound 7 [23] _ p (proj1 fixed_tests) ltac:(lia) (fixed_cover p h)) as inc.
  pose proof (proj1 h 23 (inc 23 (or_introl eq_refl))). lia.
Qed.

Fixpoint zeroPath t :=
  match t with leaf _=>[] | ask i l _=>i::zeroPath l end.
Lemma zeros t (l:legal t) : fits23 (zeroPath t) /\ length (zeroPath t)<=depth t.
Proof.
  induction t as [a|i a low b high].
  - split;[intros j m;inversion m|reflexivity].
  - destruct l as [hi [A B]]. destruct (low A) as [fit bound].
    split; [|cbn;lia]. intros j [e|m];[congruence|exact (fit j m)].
Qed.

Lemma replay t (f:nat->bool) (H:forall i,In i (zeroPath t)->f i=false) :
   eval t f=eval t (fun _=>false).
Proof.
  induction t as [a|i a L b B];[reflexivity|].
  cbn [eval]. rewrite (H i (or_introl eq_refl)). apply L. intros j m. apply H. now right.
Qed.

Lemma rejection t k n (h:solves t) (a:allowed k) (c:candidate k n)
    (bad:label k n<>13) : exists i, In i (zeroPath t) /\ readAt k n i=true.
Proof.
  destruct (existsb (readAt k n) (zeroPath t)) eqn:e;[now apply existsb_exists|].
  assert (quiet : forall i, In i (zeroPath t) -> readAt k n i=false).
  { intros i m. destruct (readAt k n i) eqn:f;[|reflexivity].
    assert (E:existsb (readAt k n) (zeroPath t)=true) by (apply existsb_exists;now exists i).
    congruence. }
  assert (thir:allowed 13) by (now right).
  assert (win:forall i, In i (zeroPath t)->readAt 13 (target 13) i=false).
  { intros i m. rewrite (record_bit _ thir _ (proj1 (zeros _ (proj1 h)) _ m)). reflexivity. }
  exfalso. apply bad.
  rewrite <- (proj2 h k n a c), (replay t _ quiet), <- (replay t _ win),
     (proj2 h _ _ thir (in_gate _ thir)).
  reflexivity.
Qed.

Lemma branch_cover t (h:solves t) : covers (zeroPath t) (obligations cold).
Proof.
  pose proof (proj1 (zeros _ (proj1 h))) as fit.
  assert (start:In 22 (zeroPath t)).
  { assert (a:allowed 11) by (now left).
    destruct (rejection t 11 _ h a (in_gate _ a) ltac:(discriminate)) as [i [m v]].
    rewrite (record_bit _ a _ (fit i m)) in v. cbn [andb Nat.eqb] in v.
    assert (i=22) by (apply Nat.eqb_eq; exact v). now subst i. }
  apply requirements;[exact start|].
  intros k z m. pose proof (proj2 branch_tests) as H.
  rewrite forallb_forall in H. specialize (H (k,z) m).
  unfold coldOK in H. rewrite andb_true_iff,negb_true_iff in H.
  destruct H as [ok off]. destruct (rival k z ok) as [a [e [c ne]]].
  assert (price:label k (Z.to_nat z)<>13) by
    (unfold label;rewrite (proj2 (Nat.eqb_neq _ _) ne);discriminate).
  destruct (rejection _ _ _ h a c price) as [i [member hit]].
  specialize (fit i member). unfold readAt,sample in hit. rewrite e in hit.
  assert (i<>22).
  { intro E. subst i. change (Z.testbit (amount k z) 22=false) in off.
    change (Z.testbit (amount k z) 22=true) in hit. congruence. }
  exists i. split; [exact member|]. apply filter_In. split; [apply in_seq;lia|exact hit].
Qed.

Definition fresh (k:nat) (x:Z) :=
  let y:=amount k (x-1) in
  let r:=eval smart (fun i=>Z.testbit y (Z.of_nat i)) in
  Nat.eqb r (if Z.eqb x (Z.of_nat (target k)+1) then k else 0).

Lemma smart_run : solves smart.
Proof.
  split; [cbn [smart path legal];lia|].
  intros k n a c.
  assert (T : forallb (fresh k) (rows k)=true).
  { destruct a as [X|X];subst;vm_compute;reflexivity. }
  rewrite forallb_forall in T. specialize (T _ (proj1 (rows_iff _ _) c)).
  unfold fresh in T. apply Nat.eqb_eq in T.
  replace (Z.of_nat n+1-1)%Z with (Z.of_nat n) in T by ring.
  unfold readAt,sample,label.
  rewrite T.
  destruct (Z.eqb_spec (Z.of_nat n+1) (Z.of_nat (target k)+1)), (Nat.eqb_spec n (target k));lia.
Qed.

Theorem six_law : SixLaw.
Proof.
  split;[exact smart_run|]. split; [reflexivity|].
  intros t h. unfold leN.
  destruct (le_dec 6 (depth t)) as [ok|less];[exact ok|].
  destruct (zeros t (proj1 h)) as [fit l].
  pose proof (audit_sound 5 [23] _ (zeroPath t) (proj1 branch_tests) ltac:(lia) (branch_cover t h)) as inc.
  pose proof (fit 23 (inc 23 (or_introl eq_refl))). lia.
Qed.

Theorem outside_law : OutsideLaw.
Proof.
  assert (bad : forall n k, allowed k -> n <> target k ->
      (bound k mod (Z.of_nat n+1))%Z=60%Z ->
      touched panel (lamps k n)=false -> falseAlarm k n).
  { intros n k A neq rem off.
    split.
    - intros [_ divides]. apply Z.mod_divide in divides; lia.
    - split.
      + intro H. apply neq. exact (proj1 (answer _ _ A) H).
      + intro H. rewrite (proj2 (touches _ _) H) in off. discriminate. }
  split.
  - apply bad;[now left|unfold target;lia|vm_compute;reflexivity|vm_compute;reflexivity].
  - apply bad;[now right|unfold target;lia|vm_compute;reflexivity|vm_compute;reflexivity].
Qed.
