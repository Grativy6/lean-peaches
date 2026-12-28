From Stdlib Require Import Arith List Bool Lia.
Require Import RunNames Printer Overlap ThirdChoice.
Import ListNotations.

Definition Cell := (nat * nat)%type.
Definition Block := list Cell.
Definition Pattern := list Block.
Definition axis := [0;1;2;3;4;5;6;7].
Definition board : Block :=
  [(1,6);(3,4);(2,5);(5,2);(4,3);(6,1);
   (1,2);(1,4);(2,1);(2,4);(4,1);(4,2);
   (0,7);(7,0);(0,3);(0,5);(0,6);(3,0);(5,0);(6,0);
   (0,1);(0,2);(0,4);(1,0);(2,0);(4,0);(0,0)].
Definition has (s : Block) (z : Cell) :=
  existsb (fun q => (fst z =? fst q) && (snd z =? snd q)) s.
Fixpoint picks (xs : list nat) : list (list nat) :=
  match xs with
  | [] => [[]]
  | x::ys => let r := picks ys in r ++ map (cons x) r
  end.
Definition options p available :=
  map (cons p) (picks (filter (fun x => negb (x =? p) && available x) axis)).
Definition tile (x y : list nat) := list_prod x y.
Definition here (s : Block) (p : Cell) : Pattern :=
  let rows := options (fst p) (fun i => has s (i,snd p)) in
  let cols := options (snd p) (fun j => has s (fst p,j)) in
  filter (fun t => (3 <=? length t) && forallb (has s) t)
      (flat_map (fun x => map (tile x) cols) rows).
Definition erase (s t : Block) := filter (fun z => negb (has t z)) s.
Fixpoint patterns (n : nat) (s : Block) {struct n} : list Pattern :=
  match n,s with
  | O,_ => [[]]
  | S _,[] => [[]]
  | S d,p::_ => flat_map (fun t => map (cons t) (patterns d (erase s t))) (here s p)
  end.

Definition comp i : Cell := (i,7-i).
Definition coord (a : bool) (z : Cell) := if a then fst z else snd z.
Definition say (a : bool) (m : list nat) (z : Cell) := existsb (Nat.eqb (coord a z)) m.
Definition same (q : Cell -> bool) (g : Block) :=
  match g with
  | [] => true
  | p::s => forallb (fun x => Bool.eqb (q x) (q p)) s
  end.
Definition belongs (q : Cell -> bool) (v : bool) (g : Block) :=
  match g with
  | [] => false
  | p::_ => Bool.eqb (q p) v
  end.
Definition part (q : Cell -> bool) v x := filter (fun i => Bool.eqb (q (comp i)) v) x.
Definition merge (a : bool) i (g : Block) :=
  match g with
  | [] => i
  | p::_ => if existsb (fun z => coord a z =? i) g then coord a p else i
  end.
Definition rep a groups i := fold_left (merge a) groups i.
Definition menus a groups :=
  let f := rep a groups in
  map (fun m => filter (fun i => existsb (Nat.eqb (f i)) m) axis)
    (picks (nodup Nat.eq_dec (map f axis))).

Fixpoint blocked (n : nat) (groups : Pattern) (x : list nat) {struct n} : bool :=
  match n with
  | O => 4 <? length x
  | S d =>
    (4 <? length x) && forallb (fun a =>
      forallb (fun m =>
        let q := say a m in
        negb (forallb (same q) groups) ||
        existsb (fun v => blocked d (filter (belongs q v) groups) (part q v x)) [true;false])
        (menus a groups)) [true;false]
  end.
