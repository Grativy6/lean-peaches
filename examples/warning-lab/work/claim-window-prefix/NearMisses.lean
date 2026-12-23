import RecordRows
noncomputable section
namespace Window.Prefix
open Window.K Window.Warning Window.Exponents Finset

open Window.Hundred
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 32768
variable {Q L n k f d m b a r t x q p i j u w N z : ℕ}
variable {S : Finset ℕ}

def M97 : ℕ := 69720375229712477164533808935312303556800
def gap97 : ℕ := 40250938276947409497050446395644216486412
def batch97 : List Entry :=
  [⟨389,16,388⟩,
   ⟨971,16,194⟩,
   ⟨1553,16,194⟩,
   ⟨1747,199,1746⟩,
   ⟨3299,492,3298⟩,
   ⟨3881,16,388⟩,
   ⟨4463,806,2231⟩,
   ⟨4657,16,388⟩,
   ⟨5821,16,388⟩,
   ⟨6791,4174,679⟩,
   ⟨8537,1089,2134⟩,
   ⟨8731,2775,8730⟩,
   ⟨10477,1265,10476⟩,
   ⟨11059,7685,3686⟩,
   ⟨11447,16,97⟩]

theorem relevant97 : includesAll 12610 97 batch97 :=
  by apply cover_prime;unfold covered;decide +kernel
theorem cycles97 : consistent 16 M97 gap97 batch97 :=
  by unfold consistent;decide +kernel

theorem missing97 : Returns 12610 16 M97 gap97 :=
  recovered (m:=718766754945489455304472257065075294400) (r:=12) (i:=56) (by decide : Nat.Prime 97)
    (by decide) (by unfold original;decide) (by decide) (by decide) (by decide)
    relevant97 cycles97

theorem residue97 : gap97%718766754945489455304472257065075294400=12 ∧ gap97/ 718766754945489455304472257065075294400=56 ∧ ¬original gap97 :=
  by unfold original;decide +kernel

theorem short97 : ¬Forces 12610 M97 := missing missing97 residue97.2.2

def M101 : ℕ := 7041757898200960193617914702466542659236800
def gap101 : ℕ := 5507909643147285695998170905889671980987205
def batch101 : List Entry :=
  [⟨607,22,303⟩,
   ⟨809,46,404⟩,
   ⟨1213,782,1212⟩,
   ⟨3637,291,3636⟩,
   ⟨4243,802,4242⟩,
   ⟨5051,3544,5050⟩,
   ⟨5657,4030,2828⟩,
   ⟨6263,436,3131⟩,
   ⟨6869,348,6868⟩,
   ⟨7879,1689,3939⟩,
   ⟨8081,3957,1010⟩,
   ⟨9091,1415,1818⟩,
   ⟨9293,726,9292⟩,
   ⟨9697,3454,2424⟩,
   ⟨10303,5274,1717⟩,
   ⟨10909,6278,10908⟩]

theorem relevant101 : includesAll 11716 101 batch101 :=
  by apply cover_prime;unfold covered;decide +kernel
theorem cycles101 : consistent 16 M101 gap101 batch101 :=
  by unfold consistent;decide +kernel

theorem missing101 : Returns 11716 16 M101 gap101 :=
  recovered (m:=69720375229712477164533808935312303556800) (r:=5) (i:=79) (by decide : Nat.Prime 101)
    (by decide) (by unfold original;decide) (by decide) (by decide) (by decide)
    relevant101 cycles101

theorem residue101 : gap101%69720375229712477164533808935312303556800=5 ∧ gap101/ 69720375229712477164533808935312303556800=79 ∧ ¬original gap101 :=
  by unfold original;decide +kernel

theorem short101 : ¬Forces 11716 M101 := missing missing101 residue101.2.2

def M103 : ℕ := 725301063514698899942645214354053893901390400
def gap103 : ℕ := 119709884269416323291504549941931225207025609
def batch103 : List Entry :=
  [⟨619,294,618⟩,
   ⟨1031,665,515⟩,
   ⟨1237,571,1236⟩,
   ⟨2267,1929,2266⟩,
   ⟨2473,1454,618⟩,
   ⟨3709,1228,3708⟩,
   ⟨4327,4249,2163⟩,
   ⟨5563,496,5562⟩,
   ⟨7211,567,7210⟩,
   ⟨7417,1643,3708⟩,
   ⟨7829,3663,7828⟩,
   ⟨8447,3129,4223⟩,
   ⟨10301,6181,10300⟩,
   ⟨11743,3151,5871⟩,
   ⟨12979,10440,12978⟩,
   ⟨13597,7658,4532⟩,
   ⟨14009,428,7004⟩,
   ⟨14627,10431,14626⟩]

theorem relevant103 : includesAll 15450 103 batch103 :=
  by apply cover_prime;unfold covered;decide +kernel
theorem cycles103 : consistent 16 M103 gap103 batch103 :=
  by unfold consistent;decide +kernel

theorem missing103 : Returns 15450 16 M103 gap103 :=
  recovered (m:=7041757898200960193617914702466542659236800) (r:=9) (i:=17) (by decide : Nat.Prime 103)
    (by decide) (by unfold original;decide) (by decide) (by decide) (by decide)
    relevant103 cycles103

theorem residue103 : gap103%7041757898200960193617914702466542659236800=9 ∧ gap103/ 7041757898200960193617914702466542659236800=17 ∧ ¬original gap103 :=
  by unfold original;decide +kernel

theorem short103 : ¬Forces 15450 M103 := missing missing103 residue103.2.2

def M107 : ℕ := 77607213796072782293863037935883766647448772800
def gap107 : ℕ := 40616859556823138396788132003827018058477862415
def batch107 : List Entry :=
  [⟨643,229,214⟩,
   ⟨857,434,428⟩,
   ⟨1499,417,1498⟩,
   ⟨2141,428,2140⟩,
   ⟨3853,59,3852⟩,
   ⟨5351,497,2675⟩,
   ⟨5779,1714,5778⟩,
   ⟨6421,5026,2140⟩,
   ⟨7919,4244,3959⟩,
   ⟨9203,130,9202⟩,
   ⟨9631,5641,1605⟩,
   ⟨10273,3193,5136⟩,
   ⟨10487,1386,5243⟩,
   ⟨12413,1720,12412⟩,
   ⟨12841,11047,535⟩,
   ⟨13697,6751,6848⟩,
   ⟨14767,1889,2461⟩,
   ⟨16693,5236,16692⟩]

theorem relevant107 : includesAll 17976 107 batch107 :=
  by apply cover_prime;unfold covered;decide +kernel
theorem cycles107 : consistent 16 M107 gap107 batch107 :=
  by unfold consistent;decide +kernel

theorem missing107 : Returns 17976 16 M107 gap107 :=
  recovered (m:=725301063514698899942645214354053893901390400) (r:=15) (i:=56) (by decide : Nat.Prime 107)
    (by decide) (by unfold original;decide) (by decide) (by decide) (by decide)
    relevant107 cycles107

theorem residue107 : gap107%725301063514698899942645214354053893901390400=15 ∧ gap107/ 725301063514698899942645214354053893901390400=56 ∧ ¬original gap107 :=
  by unfold original;decide +kernel

theorem short107 : ¬Forces 17976 M107 := missing missing107 residue107.2.2

end Window.Prefix
