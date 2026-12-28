import Meters06
noncomputable section
namespace Window.Exponents

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 2000000

def gate101 : Meter := ⟨101,100,0xb4a97587e6365aad9341dffff⟩
def support101 : ℕ := 0x14a97b47198b5a72e3fe7d6bde

theorem row101_0 : rowOK 16 101 support101 0 101=true := by decide +kernel
theorem column101_0 : columnOK 101 support101 gate101.mask 0 100=true := by decide +kernel

theorem safe101 : Honest 16 gate101 := by
  refine make (q:=101) (d:=100) (image:=support101) (mask:=gate101.mask) (by norm_num) (by decide) (by decide) (by decide +kernel) ?_ ?_
  · intro i hi
    exact row_part row101_0 (by omega) hi
  · intro i hi
    exact column_part column101_0 (by omega) hi

def gate251 : Meter := ⟨251,50,0x2e37f9ee1ffff⟩
def support251 : ℕ := 0x6db37fdd58b9035188dfabfa5176f71ce2af56fcbafd4e74e2397fffedfb7ff

theorem row251_0 : rowOK 16 251 support251 0 251=true := by decide +kernel
theorem column251_0 : columnOK 251 support251 gate251.mask 0 50=true := by decide +kernel

theorem safe251 : Honest 16 gate251 := by
  refine make (q:=251) (d:=50) (image:=support251) (mask:=gate251.mask) (by norm_num) (by decide) (by decide) (by decide +kernel) ?_ ?_
  · intro i hi
    exact row_part row251_0 (by omega) hi
  · intro i hi
    exact column_part column251_0 (by omega) hi

def gate401 : Meter := ⟨401,200,0xed2c4b3e64deec74d67f5559f1eede64e396bb6465ac7dffff⟩
def support401 : ℕ := 0x1afe73aa9fe2ffb58f5bcbfba738badeffd09e373e59be76f967396a8f86d57ff5b87d782d02bfcffdc3f9a207de37f672fbf

theorem row401_0 : rowOK 16 401 support401 0 401=true := by decide +kernel
theorem column401_0 : columnOK 401 support401 gate401.mask 0 200=true := by decide +kernel

theorem safe401 : Honest 16 gate401 := by
  refine make (q:=401) (d:=200) (image:=support401) (mask:=gate401.mask) (by norm_num) (by decide) (by decide) (by decide +kernel) ?_ ?_
  · intro i hi
    exact row_part row401_0 (by omega) hi
  · intro i hi
    exact column_part column401_0 (by omega) hi

def gate701 : Meter := ⟨701,700,0xfbfceddf28f639e899e55cde4642df374a9bffaefc45b2eebefdddf7e777611ff9b6e3a76efbcecdadd5a3fcf7ccf7ffaaf7dcf193e0720a0cdc4debedb81bf9aec8d31ead36de06ff4fb3051b2fff779b53bedde37ffff⟩
def support701 : ℕ := 0x1f6febd0be7f9ffcfda386fda6afb7757ed7d6c3477e7f47b84f2f3fcf617e2d4bec775539cbdfff33d9f268af94e33f5675bceed73f57f794abdb67dab3bc73c22714157666fc2bfd87b6ea9b27eca76dbddbddfb8f475f

theorem row701_0 : rowOK 16 701 support701 0 701=true := by decide +kernel
theorem column701_0 : columnOK 701 support701 gate701.mask 0 700=true := by decide +kernel

theorem safe701 : Honest 16 gate701 := by
  refine make (q:=701) (d:=700) (image:=support701) (mask:=gate701.mask) (by norm_num) (by decide) (by decide) (by decide +kernel) ?_ ?_
  · intro i hi
    exact row_part row701_0 (by omega) hi
  · intro i hi
    exact column_part column701_0 (by omega) hi

def gate1051 : Meter := ⟨1051,350,0x3ab78dffb7c4b12fe6fdeed6216fe77558fddf8aaf6ef39c2c4ce86bfa6345bccfce28c2ec97b69b2f71ffff⟩
def support1051 : ℕ := 0x5cc9f7be57fe131eede04e5623fcab59bf07f60b21b49cafbab267e57fa5eaa40f4f687917e0fd39b7bfa7f089faf6d5d77574dbd76ffcbf397def9ef4f9b786d2c6f3fecf5690dbbb77d69c77f7dbf5dfaffcd85cbe5f77cbd8f7fbdfe3edbbfbc27ff87141c6b8a6d75525d9ee859375ffc9db0d77c9bfdf77fbdb4d0df3bbd8b5717

theorem row1051_0 : rowOK 16 1051 support1051 0 1024=true := by decide +kernel
theorem row1051_1024 : rowOK 16 1051 support1051 1024 27=true := by decide +kernel
theorem column1051_0 : columnOK 1051 support1051 gate1051.mask 0 350=true := by decide +kernel

theorem safe1051 : Honest 16 gate1051 := by
  refine make (q:=1051) (d:=350) (image:=support1051) (mask:=gate1051.mask) (by norm_num) (by decide) (by decide) (by decide +kernel) ?_ ?_
  · intro i hi
    by_cases cut0 : i < 1024
    · exact row_part row1051_0 (by omega) cut0
    exact row_part row1051_1024 (by omega) hi
  · intro i hi
    exact column_part column1051_0 (by omega) hi

def gate2801 : Meter := ⟨2801,1400,0xe37577f4cdad572febb8cf7f9b8f9359ffd7dbf15ef7e5cf81ce7ddb2b4ee3fcea698be3f1ad4d57dff91f574e301ff3dc3f4b12f53fefd5b7af42f85ffbeb5b2dd7ad66fda7c7bb7effb7b948bc15fe87a62e2fd2e38d505813d74b7d7e19ead72fde9ec6ff5cbf3ebb43abe7672f7d5a251f5e9f779cb7c36cc87d90fb7eb9b4d6f6fd06dff57f4aae707f75fd2a3fceaeed17fd7a581d69fd7777ad5a47c27b667f57bf7bfafe3742d59e77ffff⟩
def support2801 : ℕ := 0x17c7ffced7b0ff6b2f2da2aa97ab963deeffbe1fb6eebffbdf77067ff2af6b2f88a1f41f6b6b351d652bdbfd967eef35fbb7e27e9bcdbc9ddfddbff1ff75cfefdf77e86d5ebc1c476a55cbf36db3eb22b5bf6fc6de9f1bdbd0f339be9d8ffd7eef7da47f7ef7cf79e4f296f9eb7cea668b8e77e0a0efa8bacc75a3710fd6cff2ca4df57d3be8bfbdf735c18dfa7fbf7bbebdf5f7fcef9cb964ff70c764fbc7bff83777dbaeefbabf51a36972f95848e95ab4cbccf5669fae9f9bdc6c4fdf7ff073f3595672a77fecdecd7dd56511d664aff93cbbe9fbef7bc5b846f09fb931a5be7995537f74bdbf97c8b7e71fff6b0fbad7bf4088de9cd6dbf62be8d56cbf5bbfffeb3adfba7ea3773ff8d48dec1abffd8adc0fa5b0eddd005bb52572fbf35cd4dbffbf8d533f5f9f7a3fd7e8df2524d9f7ebbc95487d37473fb1657b9fbffe62dedcbbf579e7cf350993cf91fe1ff3dbeedbbdffbffcda10fbd95b9dffe

theorem row2801_0 : rowOK 16 2801 support2801 0 1024=true := by decide +kernel
theorem row2801_1024 : rowOK 16 2801 support2801 1024 1024=true := by decide +kernel
theorem row2801_2048 : rowOK 16 2801 support2801 2048 753=true := by decide +kernel
theorem column2801_0 : columnOK 2801 support2801 gate2801.mask 0 1024=true := by decide +kernel
theorem column2801_1024 : columnOK 2801 support2801 gate2801.mask 1024 376=true := by decide +kernel

theorem safe2801 : Honest 16 gate2801 := by
  refine make (q:=2801) (d:=1400) (image:=support2801) (mask:=gate2801.mask) (by norm_num) (by decide) (by decide) (by decide +kernel) ?_ ?_
  · intro i hi
    by_cases cut0 : i < 1024
    · exact row_part row2801_0 (by omega) cut0
    by_cases cut1024 : i < 2048
    · exact row_part row2801_1024 (by omega) cut1024
    exact row_part row2801_2048 (by omega) hi
  · intro i hi
    by_cases cut0 : i < 1024
    · exact column_part column2801_0 (by omega) cut0
    exact column_part column2801_1024 (by omega) hi


end Window.Exponents
