From Stdlib Require Import List Bool Arith PeanoNat Lia.
Import ListNotations.
Open Scope nat_scope.

Definition Reading := nat->nat.
Definition preserves (f:Reading) B u := forall b,b<=B -> f (b+u)=f b.
Fixpoint value (xs:list nat) := match xs with
 | [] => 0
 | i::l => 2^i + value l
 end.
Definition accepts f B m w (bad:list nat) :=
  forall t,t<2^w -> ~ In t bad -> preserves f B (2^m*t).
Definition cover (f:Reading) :=
  exists (cost threshold:nat->nat) (bad:nat->nat->list nat),
   forall B m,threshold B<=m ->
    length (bad B m)<=cost B /\ accepts f B m (m/3) (bad B m).
Definition good f B m (keys:list nat) :=
  forall xs,NoDup xs->incl xs keys->preserves f B (2^m*value xs).
Definition block f B m w := forall t,t<2^w -> preserves f B (2^m*t).

Lemma value_app s t : value (s++t)=value s+value t.
Proof.
  induction s;[reflexivity|]. simpl. rewrite IHs. lia.
Qed.

Lemma term s i (m:In i s) : 2^i<=value s.
Proof.
  destruct (in_split _ _ m) as [l [r ->]].
  rewrite value_app. change (2^i<=value l+(2^i+value r)). lia.
Qed.

Lemma short w s (nd:NoDup s) (size:forall i,In i s->i<w) : value s<2^w.
Proof.
  revert s nd size. induction w as [|w ih]; intros s nd size.
  - destruct s as [|i l];[cbn;lia|]. pose proof (size i (or_introl eq_refl));lia.
  - rewrite Nat.pow_succ_r' by lia.
    destruct (in_dec Nat.eq_dec w s) as [m|out].
    + destruct (in_split _ _ m) as [l [r ->]].
      destruct (NoDup_remove _ _ _ nd) as [dist free].
      assert (u:forall i, In i (l++r)->i<w).
      { intros i h. assert (i<>w) by (intro e;subst;tauto).
        assert (In i (l++w::r)) by (rewrite in_app_iff in *;simpl;tauto).
        specialize (size i ltac:(auto));lia. }
      specialize (ih _ dist u).
      rewrite value_app in ih|-*. change (value l+(2^w+value r)<2*2^w). lia.
    + assert (u:forall i,In i s->i<w).
      { intros i h. assert (i<>w) by (intro e;subst;tauto). specialize (size i h);lia. }
      specialize (ih s nd u). lia.
Qed.

Lemma leading s (nd:NoDup s) (p:0<value s) : In (Nat.log2 (value s)) s.
Proof.
  destruct (in_dec Nat.eq_dec (Nat.log2 (value s)) s) as [m|no];[assumption|].
  pose proof (Nat.log2_spec _ p) as bound.
  assert (u:forall i,In i s->i<Nat.log2 (value s)).
  { intros i h. pose proof (term _ _ h).
    assert (i<S (Nat.log2 (value s))) by
      (apply (proj2 (Nat.pow_lt_mono_r_iff 2 _ _ ltac:(lia)));lia).
    assert (i<>Nat.log2 (value s)) by (intro e;subst;tauto). lia. }
  pose proof (short _ _ nd u). lia.
Qed.

Definition skip (bad:list nat) (x:nat) :=
  if in_dec Nat.eq_dec x bad then false else true.
Definition removeMarks (bad:list nat) w := filter (skip bad) (seq 0 w).

Lemma outside i bad w : In i (removeMarks bad w) <-> i<w /\ ~In i bad.
Proof.
  unfold removeMarks,skip. rewrite filter_In,in_seq.
  destruct (in_dec Nat.eq_dec i bad) as [h|h].
  - split;intros [_ t];[discriminate|tauto].
  - split;intros [a b];split;auto;lia.
Qed.

Lemma pieces (s:list nat) (p:nat->bool) :
    length s=length (filter p s)+length (filter (fun i=>negb (p i)) s).
Proof. induction s;[reflexivity|]. cbn. destruct (p a);cbn;lia. Qed.

Lemma many w bad : w<=length (removeMarks bad w)+length bad.
Proof.
  pose proof (pieces (seq 0 w) (skip bad)) as h.
  rewrite length_seq in h. unfold removeMarks. rewrite h at 1.
  apply Nat.add_le_mono_l. apply NoDup_incl_length.
  - apply NoDup_filter,seq_NoDup.
  - intros i q. apply filter_In in q. unfold skip in q.
    destruct (in_dec Nat.eq_dec i bad);[assumption|simpl in q;tauto || intuition discriminate].
Qed.

Lemma zero_shift f B : preserves f B 0.
Proof. intros i h;rewrite Nat.add_0_r;auto. Qed.

Theorem simultaneous f B m w fail (cal:accepts f B m w fail) :
    exists keys,NoDup keys /\ incl keys (seq 0 w) /\ w<=length keys+length fail /\ good f B m keys.
Proof.
  exists (removeMarks (map Nat.log2 fail) w).
  split;[apply NoDup_filter,seq_NoDup|]. split.
  - intros i q. apply outside in q. apply in_seq;lia.
  - split;[pose proof (many w (map Nat.log2 fail));rewrite length_map in *;lia|].
    intros xs nd sub. destruct (Nat.eq_dec (value xs) 0) as [->|nz].
    + rewrite Nat.mul_0_r. apply zero_shift.
    + apply cal.
      * apply short;[assumption|]. intros i u. exact (proj1 (proj1 (outside _ _ _) (sub _ u))).
      * intro mbr.
        apply (proj2 (proj1 (outside _ _ _) (sub _ (leading _ nd ltac:(lia))))).
        apply in_map;exact mbr.
Qed.

Theorem optimal C w (le:C<=w) : exists fail:list nat,
   length fail=C /\ (forall i, In i fail -> i<2^w) /\
   forall keys, NoDup keys -> incl keys (seq 0 w) ->
    (forall xs, NoDup xs -> incl xs keys -> ~In (value xs) fail) -> length keys+C<=w.
Proof.
  exists (map (fun i=>2^i) (seq 0 C)).
  split;[rewrite length_map,length_seq;auto|]. split.
  - intros i h. apply in_map_iff in h. destruct h as [j [<- m]]. apply in_seq in m.
    apply Nat.pow_lt_mono_r;lia.
  - intros keys nd sub ok.
    assert (p:incl keys (seq C (w-C))).
    { intros i m. pose proof (sub i m) as r. apply in_seq in r. apply in_seq.
      destruct (le_dec C i);[lia|]. exfalso.
      apply (ok [i]);[constructor;[auto|constructor]|intros z [<-|[]];auto|].
      cbn [value]. rewrite Nat.add_0_r. apply in_map_iff. exists i. split;[reflexivity|apply in_seq;lia]. }
    pose proof (NoDup_incl_length nd p). rewrite length_seq in *. lia.
Qed.

Definition gap (bad:list nat) := hd 0 (removeMarks bad (S (length bad))).
Lemma gap_ok bad : gap bad<=length bad /\ ~In (gap bad) bad.
Proof.
  assert (m:In (gap bad) (removeMarks bad (S (length bad)))).
  { pose proof (many (S (length bad)) bad). unfold gap.
    destruct (removeMarks bad (S (length bad)));[cbn in *;lia|left;reflexivity]. }
  apply outside in m. split;[lia|tauto].
Qed.

Definition tile m L fail := m+gap (map (fun t=>Nat.log2 t/L) fail)*L.

Lemma stretch f B m w fail L (cal:accepts f B m w fail) (budget:(length fail+1)*L<=w) :
   m<=tile m L fail /\ tile m L fail+L<=m+w /\ block f B (tile m L fail) L.
Proof.
  set (marks:=map (fun t=>Nat.log2 t/L) fail).
  pose proof (gap_ok marks) as [fit miss].
  unfold tile. fold marks. set (j:=gap marks) in *.
  assert (len:length marks=length fail) by (unfold marks;apply length_map).
  assert (size:j*L+L<=w) by nia. split;[lia|split;[lia|]].
  intros t small.
  destruct (Nat.eq_dec t 0) as [->|nz];[rewrite Nat.mul_0_r;apply zero_shift|].
  assert (bound:0<L) by (destruct L;[cbn in small;lia|lia]).
  rewrite Nat.pow_add_r,<-Nat.mul_assoc.
  assert (top:2^(j*L)*t<2^(j*L+L)) by
    (rewrite Nat.pow_add_r;apply Nat.mul_lt_mono_pos_l;[pose proof (Nat.pow_nonzero 2 (j*L) ltac:(lia));lia|assumption]).
  apply cal.
  - eapply Nat.lt_le_trans;[exact top|apply Nat.pow_le_mono_r;lia].
  - intro mbr. apply miss. unfold marks.
    apply in_map_iff. exists (2^(j*L)*t). split;[|assumption].
    pose proof (Nat.pow_nonzero 2 (j*L) ltac:(lia)).
    assert (lo:j*L<=Nat.log2 (2^(j*L)*t)).
    { apply (proj1 (Nat.log2_le_pow2 (2^(j*L)*t) _ ltac:(nia)));nia. }
    assert (hi:Nat.log2 (2^(j*L)*t)<j*L+L).
    { apply (proj1 (Nat.log2_lt_pow2 (2^(j*L)*t) _ ltac:(nia)));lia. }
    symmetry. apply (Nat.div_unique _ _ _ (Nat.log2 (2^(j*L)*t)-j*L));nia.
Qed.
