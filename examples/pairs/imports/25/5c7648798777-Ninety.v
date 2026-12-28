(* Join the disjoint position intervals. Slot 17 of the new block
   reuses the separate high control instead of introducing a second tree. *)
From Stdlib Require Import Arith ZArith Lia.
Require Import AllDigits WhyTwo Answers.
Require Tag0 Tag1 Tag2.
Require Prior00 Prior01 Prior02 Prior03 Prior04 Prior05 Prior06 Prior07 Prior08 Prior09 Prior10 Prior11 Prior12 Prior13 Prior14 Prior15 Prior16 Prior17 Prior18 Prior19 Prior20 Prior21 Prior22 Prior23 Prior24 Prior25 Prior26 Prior27 Prior28 Prior29 Prior30 Prior31 Prior32 Prior33 Prior34 Prior35 Prior36 Prior37 Prior38 Prior39 Prior40 Prior41 Prior42 Prior43.

Theorem prior_block : segment ref 0 44.
Proof.
  exact (append ref 0 22 44
  (append ref 0 11 22
  (append ref 0 5 11
  (append ref 0 2 5
  (append ref 0 1 2
  (one ref 0 _ Prior00.result)
  (one ref 1 _ Prior01.result))
  (append ref 2 3 5
  (one ref 2 _ Prior02.result)
  (append ref 3 4 5
  (one ref 3 _ Prior03.result)
  (one ref 4 _ Prior04.result))))
  (append ref 5 8 11
  (append ref 5 6 8
  (one ref 5 _ Prior05.result)
  (append ref 6 7 8
  (one ref 6 _ Prior06.result)
  (one ref 7 _ Prior07.result)))
  (append ref 8 9 11
  (one ref 8 _ Prior08.result)
  (append ref 9 10 11
  (one ref 9 _ Prior09.result)
  (one ref 10 _ Prior10.result)))))
  (append ref 11 16 22
  (append ref 11 13 16
  (append ref 11 12 13
  (one ref 11 _ Prior11.result)
  (one ref 12 _ Prior12.result))
  (append ref 13 14 16
  (one ref 13 _ Prior13.result)
  (append ref 14 15 16
  (one ref 14 _ Prior14.result)
  (one ref 15 _ Prior15.result))))
  (append ref 16 19 22
  (append ref 16 17 19
  (one ref 16 _ Prior16.result)
  (append ref 17 18 19
  (one ref 17 _ Prior17.result)
  (one ref 18 _ Prior18.result)))
  (append ref 19 20 22
  (one ref 19 _ Prior19.result)
  (append ref 20 21 22
  (one ref 20 _ Prior20.result)
  (one ref 21 _ Prior21.result))))))
  (append ref 22 33 44
  (append ref 22 27 33
  (append ref 22 24 27
  (append ref 22 23 24
  (one ref 22 _ Prior22.result)
  (one ref 23 _ Prior23.result))
  (append ref 24 25 27
  (one ref 24 _ Prior24.result)
  (append ref 25 26 27
  (one ref 25 _ Prior25.result)
  (one ref 26 _ Prior26.result))))
  (append ref 27 30 33
  (append ref 27 28 30
  (one ref 27 _ Prior27.result)
  (append ref 28 29 30
  (one ref 28 _ Prior28.result)
  (one ref 29 _ Prior29.result)))
  (append ref 30 31 33
  (one ref 30 _ Prior30.result)
  (append ref 31 32 33
  (one ref 31 _ Prior31.result)
  (one ref 32 _ Prior32.result)))))
  (append ref 33 38 44
  (append ref 33 35 38
  (append ref 33 34 35
  (one ref 33 _ Prior33.result)
  (one ref 34 _ Prior34.result))
  (append ref 35 36 38
  (one ref 35 _ Prior35.result)
  (append ref 36 37 38
  (one ref 36 _ Prior36.result)
  (one ref 37 _ Prior37.result))))
  (append ref 38 41 44
  (append ref 38 39 41
  (one ref 38 _ Prior38.result)
  (append ref 39 40 41
  (one ref 39 _ Prior39.result)
  (one ref 40 _ Prior40.result)))
  (append ref 41 42 44
  (one ref 41 _ Prior41.result)
  (append ref 42 43 44
  (one ref 42 _ Prior42.result)
  (one ref 43 _ Prior43.result))))))).
Qed.

Require Last00 Last01 Last02 Last03 Last04 Last05 Last06 Last07 Last08 Last09 Last10 Last11 Last12 Last13 Last14 Last15 Last16 Last18 Last19 Last20 Last21 Last22 Last23 Last24 Last25 Last26 Last27 Last28 Last29 Last30 Last31 Last32 Last33 Last34 Last35 Last36 Last37 Last38 Last39 Last40 Last41 Last42 Last43.

Theorem last_block : segment fifth 0 44.
Proof.
  exact (append fifth 0 22 44
  (append fifth 0 11 22
  (append fifth 0 5 11
  (append fifth 0 2 5
  (append fifth 0 1 2
  (one fifth 0 _ Last00.result)
  (one fifth 1 _ Last01.result))
  (append fifth 2 3 5
  (one fifth 2 _ Last02.result)
  (append fifth 3 4 5
  (one fifth 3 _ Last03.result)
  (one fifth 4 _ Last04.result))))
  (append fifth 5 8 11
  (append fifth 5 6 8
  (one fifth 5 _ Last05.result)
  (append fifth 6 7 8
  (one fifth 6 _ Last06.result)
  (one fifth 7 _ Last07.result)))
  (append fifth 8 9 11
  (one fifth 8 _ Last08.result)
  (append fifth 9 10 11
  (one fifth 9 _ Last09.result)
  (one fifth 10 _ Last10.result)))))
  (append fifth 11 16 22
  (append fifth 11 13 16
  (append fifth 11 12 13
  (one fifth 11 _ Last11.result)
  (one fifth 12 _ Last12.result))
  (append fifth 13 14 16
  (one fifth 13 _ Last13.result)
  (append fifth 14 15 16
  (one fifth 14 _ Last14.result)
  (one fifth 15 _ Last15.result))))
  (append fifth 16 19 22
  (append fifth 16 17 19
  (one fifth 16 _ Last16.result)
  (append fifth 17 18 19
  (one fifth 17 _ Tag2.result)
  (one fifth 18 _ Last18.result)))
  (append fifth 19 20 22
  (one fifth 19 _ Last19.result)
  (append fifth 20 21 22
  (one fifth 20 _ Last20.result)
  (one fifth 21 _ Last21.result))))))
  (append fifth 22 33 44
  (append fifth 22 27 33
  (append fifth 22 24 27
  (append fifth 22 23 24
  (one fifth 22 _ Last22.result)
  (one fifth 23 _ Last23.result))
  (append fifth 24 25 27
  (one fifth 24 _ Last24.result)
  (append fifth 25 26 27
  (one fifth 25 _ Last25.result)
  (one fifth 26 _ Last26.result))))
  (append fifth 27 30 33
  (append fifth 27 28 30
  (one fifth 27 _ Last27.result)
  (append fifth 28 29 30
  (one fifth 28 _ Last28.result)
  (one fifth 29 _ Last29.result)))
  (append fifth 30 31 33
  (one fifth 30 _ Last30.result)
  (append fifth 31 32 33
  (one fifth 31 _ Last31.result)
  (one fifth 32 _ Last32.result)))))
  (append fifth 33 38 44
  (append fifth 33 35 38
  (append fifth 33 34 35
  (one fifth 33 _ Last33.result)
  (one fifth 34 _ Last34.result))
  (append fifth 35 36 38
  (one fifth 35 _ Last35.result)
  (append fifth 36 37 38
  (one fifth 36 _ Last36.result)
  (one fifth 37 _ Last37.result))))
  (append fifth 38 41 44
  (append fifth 38 39 41
  (one fifth 38 _ Last38.result)
  (append fifth 39 40 41
  (one fifth 39 _ Last39.result)
  (one fifth 40 _ Last40.result)))
  (append fifth 41 42 44
  (one fifth 41 _ Last41.result)
  (append fifth 42 43 44
  (one fifth 42 _ Last42.result)
  (one fifth 43 _ Last43.result))))))).
Qed.

Theorem stopped : atIndex zero 17 2.
Proof. exact (apply_entry zero 17 2 _ Tag0.result). Qed.
Theorem lost_one : atIndex first 17 2.
Proof. exact (apply_entry first 17 2 _ Tag1.result). Qed.
