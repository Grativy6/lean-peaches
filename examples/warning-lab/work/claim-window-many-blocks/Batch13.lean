import DeepList
noncomputable section
namespace Window.OddSurvey
open Finset Polynomial Window.K Window.Warning Window.Block Window.High

set_option maxRecDepth 12000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 2048
set_option Elab.async false

def rows13 : List ℕ := [
  0x1b,
  0x170ec0b,
  0x18c5687,
  0x28a44c5,
  0x2e2bb52,
  0x3ffffff,
  0x7a2c00d,
  0x7fd4808,
  0x8d44206,
  0xa2a400c,
  0xc206809,
  0xe255b44,
  0xeb1700a]

theorem only_13 (n : ℕ) : Extra n 13 ↔ n=27 :=
  (show Pack 13 26 11 rows13 by decide +kernel).only (q:=25) (m:=2^20) (w:=10)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (by decide +kernel) (by decide) (by decide +kernel) n

def rows15 : List ℕ := [
  0x1f,
  0xb8940f,
  0xffffff,
  0x128800e,
  0x472a0d7,
  0x7e3400d,
  0xf8ec80b,
  0x1d98b186,
  0x21e92e7a,
  0x29cd640a,
  0x4b953045,
  0x7d98c00c,
  0x80aec809,
  0xd0535ec4,
  0x1d5bae808]

theorem only_15 (n : ℕ) : Extra n 15 ↔ n=31 :=
  (show Pack 15 30 17 rows15 by decide +kernel).only (q:=24) (m:=2^20) (w:=11)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (by decide +kernel) (by decide) (by decide +kernel) n

def rows17 : List ℕ := [
  0x23,
  0x8398dec2,
  0xa0f00010,
  0xe527800f,
  0x3ffffffff,
  0x6d4700011,
  0x72047bd07,
  0x91c86a00b,
  0xab13d000d,
  0xdf2468c06,
  0x13b6eb5008,
  0x14feb7000c,
  0x1590b6e504,
  0x1e8fb8b305,
  0x1f9d339009,
  0x203f24400a,
  0x318f24000e]

theorem only_17 (n : ℕ) : Extra n 17 ↔ n=35 :=
  (show Pack 17 34 15 rows17 by decide +kernel).only (q:=34) (m:=2^25) (w:=15)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (by decide +kernel) (by decide) (by decide +kernel) n

def rows19 : List ℕ := [
  0x27,
  0x4cf163617,
  0x5ddb8e00f,
  0xfffffffff,
  0x1e9af737aa,
  0x23ad05100b,
  0x2ab2f00013,
  0x35dc2a940a,
  0x49a6a3d009,
  0x77ca900012,
  0x849397000d,
  0x9805f00011,
  0xbd5a594d05,
  0x11dff4e1008,
  0x15f8651000c,
  0x1a36792000e,
  0x1be8b700010,
  0x1ca4f633a06,
  0x36d4f01a704]

theorem only_19 (n : ℕ) : Extra n 19 ↔ n=39 :=
  (show Pack 19 38 18 rows19 by decide +kernel).only (q:=36) (m:=2^29) (w:=16)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (by decide +kernel) (by decide) (by decide +kernel) n

def rows21 : List ℕ := [
  0x2b,
  0x11ec9bf5c0b,
  0x144eb4378b2,
  0x1ecd4480012,
  0x2237fd00013,
  0x3139eb1800f,
  0x3278869eb07,
  0x33417400015,
  0x3ffffffffff,
  0x44f74b75245,
  0x8145d5f21c4,
  0xa0c6cc00014,
  0xe297ab1800d,
  0x11d5e470800c,
  0x157261b00011,
  0x17cbb103b009,
  0x19157bf2e00a,
  0x1973ea08cc06,
  0x1de5d3d5f008,
  0x247b4bdc000e,
  0x338482300010]

theorem only_21 (n : ℕ) : Extra n 21 ↔ n=43 :=
  (show Pack 21 42 19 rows21 by decide +kernel).only (q:=41) (m:=2^29) (w:=18)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (by decide +kernel) (by decide) (by decide +kernel) n

def rows23 : List ℕ := [
  0x2f,
  0x5273ea06d7,
  0x10306b40017,
  0x10f8898e40f,
  0x3ffffffffff,
  0x1754c5c00015,
  0x26f1fa900012,
  0x294d0197815a,
  0x2d3249632ac5,
  0x306a62de700b,
  0x347aa4800016,
  0x42fe120f5a86,
  0x4d2c7b6c3644,
  0x6206ad46800d,
  0x6c9615b00013,
  0x6d76b8300011,
  0x75af80f7c80a,
  0xb5b36b400014,
  0xed72fb15000e,
  0x113e894b9800c,
  0x189c14741f009,
  0x3490e3885b008,
  0x3ce23e5b00010]

theorem only_23 (n : ℕ) : Extra n 23 ↔ n=47 :=
  (show Pack 23 46 24 rows23 by decide +kernel).only (q:=41) (m:=2^34) (w:=19)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (by decide +kernel) (by decide) (by decide +kernel) n

def rows25 : List ℕ := [
  0x33,
  0xb3a693be4887,
  0x12be4bce80013,
  0x17738a3800017,
  0x1dd38ee000016,
  0x1e7c046c4800f,
  0x2fd072a91d285,
  0x3ffffffffffff,
  0x47b5691a8c606,
  0x5ae18eb800014,
  0x6b60628000018,
  0x755c588100010,
  0xad9641b36c522,
  0xb144938fbe00b,
  0xd4820c4800015,
  0xd5ad288000019,
  0xd7632d9fd000d,
  0xdbdec1743e809,
  0xf36e96187000c,
  0x11b189b8900011,
  0x16da2272600012,
  0x1a6aacf1584808,
  0x1e72f9e24d8984,
  0x227cd7f66c000e,
  0x2ed02c96ce400a]

theorem only_25 (n : ℕ) : Extra n 25 ↔ n=51 :=
  (show Pack 25 50 22 rows25 by decide +kernel).only (q:=50) (m:=2^36) (w:=22)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (by decide +kernel) (by decide) (by decide +kernel) n

end Window.OddSurvey
