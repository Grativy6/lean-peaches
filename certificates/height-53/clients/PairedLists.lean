import clients.TwoLists

/-! Integer inputs for the two simultaneous readings. Each block is
verified separately to bound the kernel's reduction cache. -/
namespace CleanPeaches.PairedLists
open SecondRow

def data : Lists where
  base := {
    positive := [(2,2500000057), (3,1666666667), (5,1000000001), (7,714285713),
      (11,454545446), (13,384615375), (17,271566028), (18,45167027),
      (19,238111550), (23,159707104), (28,42512093), (29,153264943),
      (30,167238664), (31,127159674), (32,5555444), (40,8058658),
      (41,65878016), (42,110823550), (43,64506183), (44,39806624),
      (45,2497282), (47,9435342), (65,64292), (66,20909504),
      (67,6902279), (68,8084772), (70,18965236), (71,10352),
      (72,729291), (73,4501683), (74,696), (75,163826),
      (76,1807685), (77,40531), (78,3352373), (96,881240)]
    negative := [(6,833333333), (10,499999995), (14,357142853), (15,333333333),
      (20,26478099), (21,200782221), (22,190325531), (24,559305),
      (25,7821418), (26,180252134), (27,1798659), (33,126486812),
      (34,147401569), (35,121306737), (38,72764225), (39,33281565),
      (46,8269779), (49,2422532), (50,8120225), (51,23943302),
      (53,3453305), (54,10039941), (55,28783773), (56,22949697),
      (57,22828031), (58,16081538), (62,3083670), (82,1485671),
      (83,722190), (84,8264109), (85,1894), (86,3934286),
      (87,320565), (90,42856)]
    den := 10000000000
    ceiling := 436336178058 }
  pos := [(2,59), (17,15671461), (19,17335740), (20,17223113),
    (23,36522021), (24,702), (25,4266054), (27,831501),
    (29,11090197), (31,17880188), (36,28489522), (37,17255269),
    (41,8812688), (42,15753807), (43,15749877), (48,2917158),
    (52,4785385), (53,4801049), (60,4354601), (66,2025556),
    (67,4090124), (68,24670), (69,1546003), (70,1475515),
    (71,1100022), (96,2245569)]
  neg := [(18,31350654), (21,24598844), (22,22872049), (26,7424997),
    (28,23609911), (32,3596095), (33,12020990), (34,2320730),
    (35,10170873), (38,20988103), (39,18850863), (40,8845402),
    (44,4792181), (45,9266476), (46,13983269), (55,4267570),
    (56,5325165), (57,3992228), (63,185179), (64,138868),
    (75,1093), (81,688569), (82,617281), (83,1242302),
    (84,1642664), (85,1089061), (86,2322173), (87,39822),
    (88,4379)]
  capQ := 79070549630

theorem normalized : data.ready := by decide +kernel

set_option maxRecDepth 16000
set_option maxHeartbeats 30000000

theorem b0 : data.block 10 1000000000000 0 512 = 1118128764 := by decide +kernel
theorem b1 : data.block 10 1000000000000 512 512 = 170102697 := by decide +kernel
theorem b2 : data.block 10 1000000000000 1024 512 = 87860566 := by decide +kernel
theorem b3 : data.block 10 1000000000000 1536 512 = 49776203 := by decide +kernel
theorem b4 : data.block 10 1000000000000 2048 512 = 28349551 := by decide +kernel
theorem b5 : data.block 10 1000000000000 2560 512 = 19996017 := by decide +kernel
theorem b6 : data.block 10 1000000000000 3072 512 = 15573817 := by decide +kernel
theorem b7 : data.block 10 1000000000000 3584 512 = 10897310 := by decide +kernel
theorem b8 : data.block 10 1000000000000 4096 512 = 7543613 := by decide +kernel
theorem b9 : data.block 10 1000000000000 4608 512 = 6692731 := by decide +kernel
theorem b10 : data.block 10 1000000000000 5120 512 = 5901029 := by decide +kernel
theorem b11 : data.block 10 1000000000000 5632 512 = 4517916 := by decide +kernel
theorem b12 : data.block 10 1000000000000 6144 512 = 4048078 := by decide +kernel
theorem b13 : data.block 10 1000000000000 6656 512 = 3848912 := by decide +kernel
theorem b14 : data.block 10 1000000000000 7168 512 = 2973954 := by decide +kernel
theorem b15 : data.block 10 1000000000000 7680 512 = 2500881 := by decide +kernel
theorem b16 : data.block 10 1000000000000 8192 512 = 2217782 := by decide +kernel
theorem b17 : data.block 10 1000000000000 8704 512 = 2245224 := by decide +kernel
theorem b18 : data.block 10 1000000000000 9216 512 = 1963755 := by decide +kernel
theorem b19 : data.block 10 1000000000000 9728 512 = 1484179 := by decide +kernel
theorem b20 : data.block 10 1000000000000 10240 512 = 1566501 := by decide +kernel
theorem b21 : data.block 10 1000000000000 10752 512 = 1271438 := by decide +kernel
theorem b22 : data.block 10 1000000000000 11264 512 = 1166719 := by decide +kernel
theorem b23 : data.block 10 1000000000000 11776 512 = 1334720 := by decide +kernel
theorem b24 : data.block 10 1000000000000 12288 512 = 1030170 := by decide +kernel
theorem b25 : data.block 10 1000000000000 12800 512 = 1074073 := by decide +kernel
theorem b26 : data.block 10 1000000000000 13312 512 = 845673 := by decide +kernel
theorem b27 : data.block 10 1000000000000 13824 512 = 921586 := by decide +kernel
theorem b28 : data.block 10 1000000000000 14336 512 = 772201 := by decide +kernel
theorem b29 : data.block 10 1000000000000 14848 512 = 703696 := by decide +kernel
theorem b30 : data.block 10 1000000000000 15360 512 = 794418 := by decide +kernel
theorem b31 : data.block 10 1000000000000 15872 512 = 573874 := by decide +kernel
theorem b32 : data.block 10 1000000000000 16384 512 = 653678 := by decide +kernel
theorem b33 : data.block 10 1000000000000 16896 512 = 471308 := by decide +kernel
theorem b34 : data.block 10 1000000000000 17408 512 = 595186 := by decide +kernel
theorem b35 : data.block 10 1000000000000 17920 512 = 456432 := by decide +kernel
theorem b36 : data.block 10 1000000000000 18432 512 = 504772 := by decide +kernel
theorem b37 : data.block 10 1000000000000 18944 512 = 532375 := by decide +kernel
theorem b38 : data.block 10 1000000000000 19456 512 = 328946 := by decide +kernel
theorem b39 : data.block 10 1000000000000 19968 512 = 482904 := by decide +kernel
theorem b40 : data.block 10 1000000000000 20480 512 = 315198 := by decide +kernel
theorem b41 : data.block 10 1000000000000 20992 512 = 400252 := by decide +kernel
theorem b42 : data.block 10 1000000000000 21504 512 = 357021 := by decide +kernel
theorem b43 : data.block 10 1000000000000 22016 512 = 349264 := by decide +kernel
theorem b44 : data.block 10 1000000000000 22528 512 = 344665 := by decide +kernel
theorem b45 : data.block 10 1000000000000 23040 512 = 286786 := by decide +kernel
theorem b46 : data.block 10 1000000000000 23552 512 = 342952 := by decide +kernel
theorem b47 : data.block 10 1000000000000 24064 512 = 264323 := by decide +kernel
theorem counted : data.block 10 1000000000000 0 24576 = 1565364110 := by
  have h := Lists.extend b0 b1
  have h := Lists.extend h b2
  have h := Lists.extend h b3
  have h := Lists.extend h b4
  have h := Lists.extend h b5
  have h := Lists.extend h b6
  have h := Lists.extend h b7
  have h := Lists.extend h b8
  have h := Lists.extend h b9
  have h := Lists.extend h b10
  have h := Lists.extend h b11
  have h := Lists.extend h b12
  have h := Lists.extend h b13
  have h := Lists.extend h b14
  have h := Lists.extend h b15
  have h := Lists.extend h b16
  have h := Lists.extend h b17
  have h := Lists.extend h b18
  have h := Lists.extend h b19
  have h := Lists.extend h b20
  have h := Lists.extend h b21
  have h := Lists.extend h b22
  have h := Lists.extend h b23
  have h := Lists.extend h b24
  have h := Lists.extend h b25
  have h := Lists.extend h b26
  have h := Lists.extend h b27
  have h := Lists.extend h b28
  have h := Lists.extend h b29
  have h := Lists.extend h b30
  have h := Lists.extend h b31
  have h := Lists.extend h b32
  have h := Lists.extend h b33
  have h := Lists.extend h b34
  have h := Lists.extend h b35
  have h := Lists.extend h b36
  have h := Lists.extend h b37
  have h := Lists.extend h b38
  have h := Lists.extend h b39
  have h := Lists.extend h b40
  have h := Lists.extend h b41
  have h := Lists.extend h b42
  have h := Lists.extend h b43
  have h := Lists.extend h b44
  have h := Lists.extend h b45
  have h := Lists.extend h b46
  have h := Lists.extend h b47
  exact h

end CleanPeaches.PairedLists
