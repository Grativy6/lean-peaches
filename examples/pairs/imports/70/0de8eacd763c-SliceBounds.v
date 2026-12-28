(* Room A, Christmas 2026. Integer enclosures and the finite event model
   from OtherBit. Times in ticks. Every list here is finite. *)
From Stdlib Require Import ZArith List Lia Bool Reals Psatz.
Import ListNotations.
Open Scope Z_scope.

Definition unitZ := 1000000000000000000.
Definition lowZ := 997116053334589197.
Definition highZ := 997116053334589198.
Definition interval := (Z*Z)%type.
Definition seed := (unitZ,unitZ).
Definition advance (p : interval) : interval :=
  ((fst p*lowZ)/unitZ, (snd p*highZ)/unitZ+1).

Fixpoint powerBand (n : nat) : interval :=
  match n with O => seed | S m => advance (powerBand m) end.
Fixpoint fill (n : nat) (start : interval) :=
  match n with O => [] | S m => start :: fill m (advance start) end.
Definition cache := fill 909 seed.
Definition fetch (xs : list interval) (j : nat) :=
  match nth_error xs j with Some p => p | None => powerBand j end.

Record Trace := trace {ends : list nat; middle : list nat}.
Definition ages (period site stop : Z) (outer : bool) :=
  flat_map (fun j =>
    let start := 80*Z.of_nat j in
    let ticks := seq 0 (if Nat.eqb j 11 then Z.to_nat stop else 28%nat) in
    map (fun w => Z.to_nat (880+stop-(start + Z.of_nat w + 1)))
      (filter (fun w => Bool.eqb (Nat.leb w 6 || Nat.leb 21 w) outer &&
        (period/6 <=? (site+5*period-(start+Z.of_nat w+1)) mod period)) ticks))
    (seq 0 12).
Definition atPoint p x u := trace (ages p x u true) (ages p x u false).
Definition times p x :=
  let u:=(x+5*p-(880+p/6)) mod p in
  if (0 <? u) && (u <? 28) && negb (u mod 7 =? 0) then [7;14;21;28;u] else [7;14;21;28].
Definition row (p : Z) (j : nat) :=
  flat_map (fun i =>
    let x := (80*Z.of_nat j + 7*Z.of_nat i) mod p in map (atPoint p x) (times p x))
    (seq 0 5).
Definition slow := flat_map (row 480) (seq 0 6).
Definition fast := flat_map (row 192) (seq 0 12).
Definition s := atPoint 480 80 28.
Definition f := atPoint 192 32 28.
Definition e := atPoint 192 37 21.
Definition m := atPoint 192 37 28.

Definition total (w : nat -> Z) (xs : list nat) :=
  fold_right (fun j v => w j + v) 0 xs.
Definition low i := fst (fetch cache i).
Definition high i := snd (fetch cache i).
Definition endpoint w c a b := a*total w (ends c) + b*total w (middle c).
Definition below c d a b := endpoint high c a b <? endpoint low d a b.
Fixpoint equalAges (x y : list nat) : bool :=
  match x,y with
  | [],[] => true
  | i::is0,j::js => Nat.eqb i j && equalAges is0 js
  | _,_ => false
  end.
Definition equalTrace c d := equalAges (ends c) (ends d) && equalAges (middle c) (middle d).
Definition covered c d :=
  (equalTrace c d || below c d 25 25) &&
  (equalAges (ends c) (ends d) || below c d 50 0).
Definition goodSlow c :=
  below c e 0 50 && below c e 8 42 &&
  below c m 8 42 && below c m 9 41 &&
  below c f 9 41 && below c f 25 25 && covered c s.
Definition goodFast c := covered c f.
Definition bracket :=
  below s f 2630476743 2369523257 && below f s 2630476744 2369523256.

Lemma numerical : bracket = true /\
  forallb goodSlow slow = true /\ forallb goodFast fast = true.
Proof. vm_compute. repeat split. Qed.
