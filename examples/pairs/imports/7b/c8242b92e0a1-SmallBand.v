From Stdlib Require Import Arith Bool PeanoNat ZArith Lia List.
Require Import OddArithmetic RowScale ShortPrice.
Import ListNotations.
Open Scope nat_scope.

(* Positive binary words have a single one exactly for powers of two. *)
Fixpoint single (x:BinNums.positive) : bool :=
  match x with xH=>true | xO y=>single y | xI _=>false end.
Definition flag x := match x with Z.pos u=>single u | _=>false end.
Lemma power_flag b : flag (Z.of_nat (power b))=true.
Proof.
 induction b as [|b ih];[reflexivity|].
 rewrite du,Nat2Z.inj_mul. change (Z.of_nat 2) with 2%Z.
 destruct (Z.of_nat (power b)); [discriminate|exact ih|discriminate].
Qed.

Definition limit k := 3*k+13+(k+14)/18.
Definition stop k := if k=?1 then 6 else limit k.
Definition eligible n k := 1<=k /\ 2*k+1<n /\ n<=stop k.
Definition gate n k := (1<=?k) && (2*k+1<?n) && (n<=?stop k).
Lemma gate_spec n k : gate n k=true <-> eligible n k.
Proof. unfold gate,eligible. rewrite !andb_true_iff,!Nat.leb_le,Nat.ltb_lt. tauto. Qed.

Definition clip (x:Z) := Z.land x (Z.ones 30).
Definition pass (x:Z) := match x with Z.pos p=>negb (single p) | _=>false end.
Definition visible w (x:nat) := pass (Z.of_nat x mod 2^Z.of_nat w)%Z=true.
Lemma clipping x : clip x=(x mod (2^30))%Z.
Proof. apply Z.land_ones. lia. Qed.
Lemma visible30 x : pass (clip (Z.of_nat x))=true <-> visible 30 x.
Proof. unfold visible. rewrite clipping. tauto. Qed.
Lemma no_power x : visible 30 x -> forall b,x<>power b.
Proof.
 intros h b e. subst x. unfold visible in h.
 destruct (lt_dec b 30) as [l|l].
 - rewrite Z.mod_small in h.
   + pose proof (power_flag b) as p. destruct (Z.of_nat (power b));[discriminate| |discriminate].
     cbn in *. rewrite p in h. discriminate.
   + split;[lia|]. unfold power. rewrite Nat2Z.inj_pow. apply Z.pow_lt_mono_r;lia.
 - unfold power in h. rewrite Nat2Z.inj_pow in h.
   change (Z.of_nat 2) with 2%Z in h.
   replace (Z.of_nat b) with (Z.of_nat (b-30)+Z.of_nat 30)%Z in h by lia.
   rewrite Z.pow_add_r,Z.mod_mul in h by (try lia;discriminate). discriminate.
Qed.

(* Use only the low thirty bits after each Pascal addition. *)
Fixpoint next (prev:Z) (xs:list Z) :=
  match xs with []=>[] | x::tail=>clip (prev+x)%Z::next x tail end.
Fixpoint clean fuel n k (xs:list Z) :=
  match fuel with 0=>true | S left0=>
    match xs with []=>true | x::tail=>
      if pass x then clean left0 n (S k) tail else
      if gate n k then false else clean left0 n (S k) tail
    end
  end.
Fixpoint scan fuel n xs :=
  match fuel with 0=>true
    | S r=>clean (n/2) n 0 xs && scan r (S n) (next 0%Z xs) end.

Lemma next_size xs prev : length (next prev xs)=length xs.
Proof. revert prev. induction xs;intros;cbn;auto. Qed.
Lemma start xs prev : 0<length xs -> nth 0 (next prev xs) 0%Z=clip (prev+nth 0 xs 0%Z)%Z.
Proof. destruct xs;cbn;intro h;[lia|auto]. Qed.
Lemma step xs i prev : S i<length xs ->
    nth (S i) (next prev xs) 0%Z=clip (nth i xs 0%Z+nth (S i) xs 0%Z)%Z.
Proof.
 revert xs prev. induction i as [|i ih];intros [|a t] prev hi;cbn in hi;try lia.
 - apply start. lia.
 - apply ih. lia.
Qed.
Definition row n (xs:list Z) :=
  forall k,k<length xs -> nth k xs 0%Z=clip (Z.of_nat (ways n k)).
Lemma top n : row 0 (repeat 1%Z n).
Proof.
 intros k l. rewrite repeat_length in l.
 rewrite (nth_error_nth _ _ 0%Z (nth_error_repeat 1%Z l)).
 induction k;[reflexivity|].
 change (1=clip (Z.of_nat (ways 0 k+F.bin 0 (S k))))%Z. rewrite F.out,Nat.add_0_r by lia. apply IHk. lia.
Qed.
Lemma advance n xs : row n xs -> row (S n) (next 0%Z xs).
Proof.
 intros h [|k] l;rewrite next_size in l.
 - rewrite start,h by auto. reflexivity.
 - rewrite step,h,h,legal,Nat2Z.inj_add by lia.
   rewrite !clipping. symmetry. apply Z.add_mod. discriminate.
Qed.

Lemma clear_at fuel n k xs : clean fuel n k xs=true -> forall j,j<fuel -> j<length xs ->
   eligible n (k+j) -> pass (nth j xs 0%Z)=true.
Proof.
 revert xs k. induction fuel as [|r ih];intros [|x xs] k h j hi l e;try (cbn in l;lia).
 cbn [clean] in h. cbn in l. destruct (pass x) eqn:f.
 - destruct j as [|j];[exact f|]. apply (ih xs (S k) h j ltac:(lia) ltac:(lia)).
   replace (S k+j) with (k+S j) by lia. auto.
 - destruct (gate n k) eqn:g;[discriminate|]. destruct j as [|j].
   + rewrite Nat.add_0_r in e. apply gate_spec in e. rewrite e in g. discriminate.
   + apply (ih xs (S k) h j ltac:(lia) ltac:(lia)). replace (S k+j) with (k+S j) by lia. auto.
Qed.

Lemma scan_ok fuel n xs : row n xs -> scan fuel n xs=true ->
    forall m k,n<=m -> m<n+fuel -> k<length xs -> eligible m k -> visible 30 (ways m k).
Proof.
 revert n xs. induction fuel as [|r ih];intros n xs h ok m k lo hi bound e;[lia|].
 cbn [scan] in ok. apply andb_true_iff in ok. destruct ok as [a b].
 destruct (Nat.eq_dec m n) as [->|ne].
 - assert (u:k<n/2) by
     (unfold eligible in e;pose proof (Nat.div_mod n 2 ltac:(lia));
      pose proof (Nat.mod_upper_bound n 2 ltac:(lia));lia).
   pose proof (clear_at _ _ _ _ a k u bound e) as no. rewrite h in no by assumption.
   apply visible30. exact no.
 - apply (ih (S n) _ (advance _ _ h) b m k);[lia|lia|rewrite next_size;auto|exact e].
Qed.
