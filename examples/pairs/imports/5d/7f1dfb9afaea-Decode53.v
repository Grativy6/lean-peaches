(* Assemble the 12, 90 and 2520 branches. Only the omitted seed and the
   residue class of the candidate index which column to insert. *)
From Stdlib Require Import Arith ZArith List Lia.
Require Import LiftBits WordRows Reconstruction Readings53.
Import ListNotations.
Open Scope Z_scope.

Definition table := nat->nat->tag.
Definition order (t:tag) := fst (fst t).
Definition stamp (t:tag) := snd (fst t).
Definition unit (t:tag) := snd t.
Definition vals (t:table) : matrix := fun i j=>order (t i j).
Definition exps (t:table) : matrix := fun i j=>stamp (t i j).
Definition none : tag := (0,0,0).
Definition skip i k := if Nat.ltb k i then k else S k.
Definition fix_at (source:list (list tag)) j r := nth r (nth j source []) none.
Definition move_at (source:list (list (list tag))) i t k :=
  nth k (nth t (nth i source []) []) none.
Definition back (source:list (list (Z*Z))) : dual := fun k j=>nth j (nth k source []) (0,0).
Definition read4 i t : table := fun k j=>
  if Nat.eqb j 4 then move_at movingRead4 i t k else fix_at fixedRead4 j (skip i k).
Definition read6 i t : table := fun k j=>
  if Nat.eqb j 8 then move_at movingRead6 i t k else fix_at fixedRead6 j (skip i k).
Definition inv4 i t := back (nth t (nth i weights4 []) []).
Definition inv6 i t := back (nth t (nth i weights6 []) []).
Definition inv8 i := back (nth i weights8 []).
Definition add_tag (x y:tag) : tag := (order x+order y,stamp x+stamp y,0).
Definition combine i a b c k :=
  let patch := fun j=>fix_at corrRead8 j (skip i k) in
  add_tag (add_tag (add_tag (fix_at baseRead8 i k) (patch a)) (patch (9+b)%nat)) (patch (14+c)%nat).
Definition read8 i a b c : table := fun k j=>
  if Nat.ltb j 11 then fix_at fixRead8 j (skip i k) else combine i a b c k.

Definition each n p := forallb p (seq O n).
Lemma use_each n f (h:each n f = true) i (inside:(i<n)%nat) : f i=true.
Proof. unfold each in h. apply (proj1 (forallb_forall _ _) h);apply in_seq;lia. Qed.

Definition test n r p gain (t:table) (b:dual) :=
  each n (fun i=>each n (fun j=>
    Z.eqb (Z.land (score r (vals t) (exps t) b i j-diag gain i j) (Z.ones p)) 0)).

Lemma test_ok n r p gain t b (pos:0<=p) (raw:test n r p gain t b=true) :
    along n r p (vals t) (exps t) b gain.
Proof.
  intros i j hi hj. unfold test in raw.
  pose proof (use_each n _ (use_each n _ raw i hi) j hj) as h.
  apply Z.eqb_eq in h. rewrite Z.land_ones in h by lia.
  apply Z.mod_divide in h;[exact h|pose proof (Z.pow_pos_nonneg 2 p ltac:(lia) pos);lia].
Qed.

Lemma census4 : each 4 (fun i=>each 3 (fun t=>test 6 3 11 1024 (read4 i t) (inv4 i t)))=true.
Proof. vm_compute. reflexivity. Qed.
Lemma census6 : each 6 (fun i=>each 15 (fun t=>test 9 5 11 1024 (read6 i t) (inv6 i t)))=true.
Proof. vm_compute. reflexivity. Qed.

Theorem decode4 i t (hi:(i<4)%nat) (ht:(t<3)%nat) :
    recoverable 6 3 11 (vals (read4 i t)) (exps (read4 i t)).
Proof.
  apply (straight _ _ 10 _ _ (inv4 i t) ltac:(lia)). apply test_ok;[lia|].
  exact (use_each 3 _ (use_each 4 _ census4 i hi) t ht).
Qed.
Theorem decode6 i t (hi:(i<6)%nat) (ht:(t<15)%nat) :
    recoverable 9 5 11 (vals (read6 i t)) (exps (read6 i t)).
Proof.
  apply (straight _ _ 10 _ _ (inv6 i t) ltac:(lia)). apply test_ok;[lia|].
  exact (use_each 15 _ (use_each 6 _ census6 i hi) t ht).
Qed.

Definition fixedScore i k j :=
  score 7 (vals (read8 i 0 0 0)) (exps (read8 i 0 0 0)) (inv8 i) k j.
Definition endScore i a b c :=
  score 7 (vals (read8 i a b c)) (exps (read8 i a b c)) (inv8 i) 11 11.
Lemma bases : each 8 (fun i=>each 12 (fun k=>each 11 (fun j=>
    Z.eqb (Z.land (fixedScore i k j - diag 4 k j) (Z.ones 20)) 0)))=true.
Proof. vm_compute. reflexivity. Qed.
Lemma corners : each 8 (fun i=>each 9 (fun a=>each 5 (fun b=>each 7 (fun c=>
    negb (Z.eqb (Z.land (endScore i a b c) (Z.ones 18)) 0)))))=true.
Proof. vm_compute. reflexivity. Qed.

Theorem decode8 i a b c (hi:(i<8)%nat) (ha:(a<9)%nat) (hb:(b<5)%nat) (hc:(c<7)%nat) :
    recoverable 12 7 20 (vals (read8 i a b c)) (exps (read8 i a b c)).
Proof.
  apply (corner 11 _ _ _ (inv8 i)). split.
  - intros k j sk sj.
    pose proof (use_each 11 _ (use_each 12 _ (use_each 8 _ bases i hi) k ltac:(lia)) j sj) as ok.
    apply Z.eqb_eq in ok. rewrite Z.land_ones in ok by lia.
    apply Z.mod_divide in ok;[|discriminate].
    assert (pin:score 7 (vals (read8 i a b c)) (exps (read8 i a b c)) (inv8 i) k j=fixedScore i k j).
    { unfold fixedScore,score. apply sum_eq. intros q m.
      unfold vals,exps,read8. now rewrite (proj2 (Nat.ltb_lt j 11) sj). }
    rewrite pin. exact ok.
  - pose proof (use_each 7 _ (use_each 5 _ (use_each 9 _ (use_each 8 _ corners i hi) a ha) b hb) c hc) as ok.
    apply Bool.negb_true_iff,Z.eqb_neq in ok. rewrite Z.land_ones in ok by lia. exact ok.
Qed.
