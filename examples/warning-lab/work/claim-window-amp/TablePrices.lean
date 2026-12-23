import Actual

/- Split computations at fixed offsets so individual checks stay small. -/
namespace Window.Amp

theorem part16_49 : (hard 16 49 768).length=120 ∧ exceptions 16 49 768=[] := by
  decide +kernel

theorem part16_817 : (hard 16 817 768).length=11 ∧ exceptions 16 817 768=[] := by
  decide +kernel

theorem part16_1585 : (hard 16 1585 768).length=4 ∧ exceptions 16 1585 768=[] := by
  decide +kernel

theorem part16_2353 : (hard 16 2353 768).length=1 ∧ exceptions 16 2353 768=[] := by
  decide +kernel

theorem part16_3121 : (hard 16 3121 16).length=1 ∧ exceptions 16 3121 16=[] := by
  decide +kernel

theorem table16 : (hard 16 49 3088).length=137 ∧ exceptions 16 49 3088=[] := by
  rw [show 3088=768+2320 by decide,hard_parts,exception_parts,List.length_append,
    show 49+768=817 by decide,part16_49.1,part16_49.2]
  rw [show 2320=768+1552 by decide,hard_parts,exception_parts,List.length_append,
    show 817+768=1585 by decide,part16_817.1,part16_817.2]
  rw [show 1552=768+784 by decide,hard_parts,exception_parts,List.length_append,
    show 1585+768=2353 by decide,part16_1585.1,part16_1585.2]
  rw [show 784=768+16 by decide,hard_parts,exception_parts,List.length_append,
    show 2353+768=3121 by decide,part16_2353.1,part16_2353.2]
  rw [part16_3121.1,part16_3121.2]
  decide

theorem part17_52 : (hard 17 52 768).length=318 ∧ exceptions 17 52 768=[83] := by
  decide +kernel

theorem part17_820 : (hard 17 820 768).length=89 ∧ exceptions 17 820 768=[] := by
  decide +kernel

theorem part17_1588 : (hard 17 1588 768).length=30 ∧ exceptions 17 1588 768=[] := by
  decide +kernel

theorem part17_2356 : (hard 17 2356 768).length=18 ∧ exceptions 17 2356 768=[] := by
  decide +kernel

theorem part17_3124 : (hard 17 3124 768).length=8 ∧ exceptions 17 3124 768=[] := by
  decide +kernel

theorem part17_3892 : (hard 17 3892 768).length=5 ∧ exceptions 17 3892 768=[] := by
  decide +kernel

theorem part17_4660 : (hard 17 4660 768).length=3 ∧ exceptions 17 4660 768=[] := by
  decide +kernel

theorem part17_5428 : (hard 17 5428 768).length=1 ∧ exceptions 17 5428 768=[] := by
  decide +kernel

theorem part17_6196 : (hard 17 6196 768).length=2 ∧ exceptions 17 6196 768=[] := by
  decide +kernel

theorem part17_6964 : (hard 17 6964 768).length=2 ∧ exceptions 17 6964 768=[] := by
  decide +kernel

theorem part17_7732 : (hard 17 7732 768).length=2 ∧ exceptions 17 7732 768=[] := by
  decide +kernel

theorem part17_8500 : (hard 17 8500 768).length=1 ∧ exceptions 17 8500 768=[] := by
  decide +kernel

theorem part17_9268 : (hard 17 9268 768).length=1 ∧ exceptions 17 9268 768=[] := by
  decide +kernel

theorem part17_10036 : (hard 17 10036 768).length=0 ∧ exceptions 17 10036 768=[] := by
  decide +kernel

theorem part17_10804 : (hard 17 10804 768).length=1 ∧ exceptions 17 10804 768=[] := by
  decide +kernel

theorem part17_11572 : (hard 17 11572 768).length=0 ∧ exceptions 17 11572 768=[] := by
  decide +kernel

theorem part17_12340 : (hard 17 12340 768).length=0 ∧ exceptions 17 12340 768=[] := by
  decide +kernel

theorem part17_13108 : (hard 17 13108 768).length=0 ∧ exceptions 17 13108 768=[] := by
  decide +kernel

theorem part17_13876 : (hard 17 13876 286).length=1 ∧ exceptions 17 13876 286=[] := by
  decide +kernel

theorem table17 : (hard 17 52 14110).length=482 ∧ exceptions 17 52 14110=[83] := by
  rw [show 14110=768+13342 by decide,hard_parts,exception_parts,List.length_append,
    show 52+768=820 by decide,part17_52.1,part17_52.2]
  rw [show 13342=768+12574 by decide,hard_parts,exception_parts,List.length_append,
    show 820+768=1588 by decide,part17_820.1,part17_820.2]
  rw [show 12574=768+11806 by decide,hard_parts,exception_parts,List.length_append,
    show 1588+768=2356 by decide,part17_1588.1,part17_1588.2]
  rw [show 11806=768+11038 by decide,hard_parts,exception_parts,List.length_append,
    show 2356+768=3124 by decide,part17_2356.1,part17_2356.2]
  rw [show 11038=768+10270 by decide,hard_parts,exception_parts,List.length_append,
    show 3124+768=3892 by decide,part17_3124.1,part17_3124.2]
  rw [show 10270=768+9502 by decide,hard_parts,exception_parts,List.length_append,
    show 3892+768=4660 by decide,part17_3892.1,part17_3892.2]
  rw [show 9502=768+8734 by decide,hard_parts,exception_parts,List.length_append,
    show 4660+768=5428 by decide,part17_4660.1,part17_4660.2]
  rw [show 8734=768+7966 by decide,hard_parts,exception_parts,List.length_append,
    show 5428+768=6196 by decide,part17_5428.1,part17_5428.2]
  rw [show 7966=768+7198 by decide,hard_parts,exception_parts,List.length_append,
    show 6196+768=6964 by decide,part17_6196.1,part17_6196.2]
  rw [show 7198=768+6430 by decide,hard_parts,exception_parts,List.length_append,
    show 6964+768=7732 by decide,part17_6964.1,part17_6964.2]
  rw [show 6430=768+5662 by decide,hard_parts,exception_parts,List.length_append,
    show 7732+768=8500 by decide,part17_7732.1,part17_7732.2]
  rw [show 5662=768+4894 by decide,hard_parts,exception_parts,List.length_append,
    show 8500+768=9268 by decide,part17_8500.1,part17_8500.2]
  rw [show 4894=768+4126 by decide,hard_parts,exception_parts,List.length_append,
    show 9268+768=10036 by decide,part17_9268.1,part17_9268.2]
  rw [show 4126=768+3358 by decide,hard_parts,exception_parts,List.length_append,
    show 10036+768=10804 by decide,part17_10036.1,part17_10036.2]
  rw [show 3358=768+2590 by decide,hard_parts,exception_parts,List.length_append,
    show 10804+768=11572 by decide,part17_10804.1,part17_10804.2]
  rw [show 2590=768+1822 by decide,hard_parts,exception_parts,List.length_append,
    show 11572+768=12340 by decide,part17_11572.1,part17_11572.2]
  rw [show 1822=768+1054 by decide,hard_parts,exception_parts,List.length_append,
    show 12340+768=13108 by decide,part17_12340.1,part17_12340.2]
  rw [show 1054=768+286 by decide,hard_parts,exception_parts,List.length_append,
    show 13108+768=13876 by decide,part17_13108.1,part17_13108.2]
  rw [part17_13876.1,part17_13876.2]
  decide

end Window.Amp
