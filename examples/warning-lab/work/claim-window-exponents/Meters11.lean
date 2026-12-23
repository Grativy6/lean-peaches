import Meters10
noncomputable section
namespace Window.Exponents

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 2000000

def gate571 : Meter := ⟨571,114,0x56aa6813da37d473334fff3dffff⟩
def support571 : ℕ := 0x26b31afdfcbb7b15ee2552767c7af7fadf726d3c56ed2f935ddae8938cffbe67d97bfa89767b8f3e7ef9eb1f9f9cae77dff4aff9fbc7f9b5e9af89f6e7f1fbf9ae92b97258fcbbf

theorem row571_0 : rowOK 16 571 support571 0 571=true := by decide +kernel
theorem column571_0 : columnOK 571 support571 gate571.mask 0 114=true := by decide +kernel

theorem safe571 : Honest 16 gate571 := by
  refine make (q:=571) (d:=114) (image:=support571) (mask:=gate571.mask) (by norm_num) (by decide) (by decide) (by decide +kernel) ?_ ?_
  · intro i hi
    exact row_part row571_0 (by omega) hi
  · intro i hi
    exact column_part column571_0 (by omega) hi

def gate419 : Meter := ⟨419,418,0x1f413dfa9b7835fded1eff6b4b3af5ff7f27d63dadb53f3f956cef3679773fe5f6457c7dbba30fd53d4d423317bbca8ff8f9bffff⟩
def support419 : ℕ := 0x782f64eeb627ff719e995f2e7a67f5b33f3c806db5f6dc5d0dca0dd37feb69cffafffcdf9bdb8ffbaafd716f3a535dfafac7f7b3e

theorem row419_0 : rowOK 16 419 support419 0 419=true := by decide +kernel
theorem column419_0 : columnOK 419 support419 gate419.mask 0 418=true := by decide +kernel

theorem safe419 : Honest 16 gate419 := by
  refine make (q:=419) (d:=418) (image:=support419) (mask:=gate419.mask) (by norm_num) (by decide) (by decide) (by decide +kernel) ?_ ?_
  · intro i hi
    exact row_part row419_0 (by omega) hi
  · intro i hi
    exact column_part column419_0 (by omega) hi

def gate647 : Meter := ⟨647,323,0x7f4aefc1afe4dd03d8ffd7bf67ff2bbb96bf6dfa3d9cfa33c7f25b827c0d596db570bcdf51ac1ffff⟩
def support647 : ℕ := 0x720dcda1cdea972e3266adc29befefe0e9a2573785fcd6f65ef42f7a84f94049b73a373cdf7f6dfffcff9eeebbdec6e9ff74d0bc10e3dbffff3061cdfff3a8f5ab4d5add2efe93d4eff2bdbf8bde9d3b3e

theorem row647_0 : rowOK 16 647 support647 0 647=true := by decide +kernel
theorem column647_0 : columnOK 647 support647 gate647.mask 0 323=true := by decide +kernel

theorem safe647 : Honest 16 gate647 := by
  refine make (q:=647) (d:=323) (image:=support647) (mask:=gate647.mask) (by norm_num) (by decide) (by decide) (by decide +kernel) ?_ ?_
  · intro i hi
    exact row_part row647_0 (by omega) hi
  · intro i hi
    exact column_part column647_0 (by omega) hi

def gate761 : Meter := ⟨761,380,0x7daef631fdefae77bf8677603697ebfbbf857eccfffcdf9efbf6616d7ffbd354a467046c0e67a3eb7a84cb97909ffff⟩
def support761 : ℕ := 0x1b5e59667f746353ff6076fa497613f87fbb6ec3bdbae72ef8d6feb487f75a57efdbfbfe7f59bd7ff2dffcfdb8e90719c980abf30adef72d6c6e45cd4f191abaec7e1ebf1c5fe47ba4d5dfb48f3acf7e7ecfcedffbf2759dfdef37926f75fd6

theorem row761_0 : rowOK 16 761 support761 0 761=true := by decide +kernel
theorem column761_0 : columnOK 761 support761 gate761.mask 0 380=true := by decide +kernel

theorem safe761 : Honest 16 gate761 := by
  refine make (q:=761) (d:=380) (image:=support761) (mask:=gate761.mask) (by norm_num) (by decide) (by decide) (by decide +kernel) ?_ ?_
  · intro i hi
    exact row_part row761_0 (by omega) hi
  · intro i hi
    exact column_part column761_0 (by omega) hi

def gate1217 : Meter := ⟨1217,152,0x71ba3734cfb4bede957587cf6bc7b97bf9ffff⟩
def support1217 : ℕ := 0x1b5e7b49d36fbef66d7e2317ed6e3ad59fcad7ba1fb7f6fcf39ee73f6cc5fcddf976a48e95cdafef9371c77f7e396ef56eb467a5e997babcdf78e55deebcfd308bbfdbfd12f97f45793de5bbcb557e37faa7b45bdfaeb76995fcfadfb2d61cafef79b7ff4b7fdefdecbdf0a2757f8ccc6b61fd931bde267e3caaaecb6bce6ddb5ba7f6e65d46beb8d8f47234a1f7eff7bdf579ff398e7d7f6

theorem row1217_0 : rowOK 16 1217 support1217 0 1024=true := by decide +kernel
theorem row1217_1024 : rowOK 16 1217 support1217 1024 193=true := by decide +kernel
theorem column1217_0 : columnOK 1217 support1217 gate1217.mask 0 152=true := by decide +kernel

theorem safe1217 : Honest 16 gate1217 := by
  refine make (q:=1217) (d:=152) (image:=support1217) (mask:=gate1217.mask) (by norm_num) (by decide) (by decide) (by decide +kernel) ?_ ?_
  · intro i hi
    by_cases cut0 : i < 1024
    · exact row_part row1217_0 (by omega) cut0
    exact row_part row1217_1024 (by omega) hi
  · intro i hi
    exact column_part column1217_0 (by omega) hi

def gate1483 : Meter := ⟨1483,1482,0x6351ff733ff27cf9f9ed6d1b5e37bf76005ff0e95a9dd925695fcfe9f745052a1afb7771fb375968b7fa7ebe2b35dee7f77f3dec6c3eb13ee6fbdb5f717adaba907fd366ebedb54afea7f4efafc768efdef3a18fa25e49e989f58fafbc92ee6ff37ed67bfa6fd3eed0eb1a2f71ef9f3fba2e7cff606d8e3bd0f1fe6947f6e7a67dbfb86716df9fbb13cb638fdfb25775f33eaf35f7c7e5ffc7803ff7bc6f42dfabba627e77e67cc49b0a31dfba9ddcc7c767fdfdf39e75ffff⟩
def support1483 : ℕ := 0x5d90c26afdc7796bd7756a4e562ffd796a310b47fd21c67e75dabfe5e6facce7f4ee2b54f6eb4debfea5747ef7371962f8f2d2d8f3a6f39198b83594d257356c7ee47cb3ea95f665e0ff6d7f73f9a3fca9feeb35dfff4d4fbf49afd3e3fbb9fbf46fe5ded12d8fefd5cb9f8ffd5e55f815f7eeefafbd71f771d1f5fab6fdcebdefecb9f706d3fef2dfdbc225cbf5dbe7629fe06b1b7f236a7f7bf11deff7fcbfd6e53a75c73efb97093d6e9d7e5a3df3ce5ed5e2f51eb4ddf9f

theorem row1483_0 : rowOK 16 1483 support1483 0 1024=true := by decide +kernel
theorem row1483_1024 : rowOK 16 1483 support1483 1024 459=true := by decide +kernel
theorem column1483_0 : columnOK 1483 support1483 gate1483.mask 0 1024=true := by decide +kernel
theorem column1483_1024 : columnOK 1483 support1483 gate1483.mask 1024 458=true := by decide +kernel

theorem safe1483 : Honest 16 gate1483 := by
  refine make (q:=1483) (d:=1482) (image:=support1483) (mask:=gate1483.mask) (by norm_num) (by decide) (by decide) (by decide +kernel) ?_ ?_
  · intro i hi
    by_cases cut0 : i < 1024
    · exact row_part row1483_0 (by omega) cut0
    exact row_part row1483_1024 (by omega) hi
  · intro i hi
    by_cases cut0 : i < 1024
    · exact column_part column1483_0 (by omega) cut0
    exact column_part column1483_1024 (by omega) hi

def gate1901 : Meter := ⟨1901,1900,0xe883efbbce4afcbfffbb71d504baeb273eefeef3353cc3efddc7cfec77fff35f685735646ffe7dcb33bbcb95f4bbdd5ff7f64bcbd71600eefb7f2cfeeee0d7a9f08f3b7e3b5cff35b749b4948d346b7cfee6dddaa5ae2721787d0ac5d3c41f6fa99dd5afaafcf977b1d31bdecddf26ee5e07d6ff397dd79ff8ebd4378ebb797d3955c587ebdfeac4154f896938347ddf9d7ffe8e1aa57bffbbe8b9fa4d962191c749e7bf7bcfd5d5879fe6fc795b8b71ffee7f5eff3f3e2cbfa5f9cfdbfe367cdcf55fae8baee6eb1fac3abfe6cdf7bfb2e0f62e5692fb367f6de2d3af7edbe813c2f7eec1eff3e19c787ffffff⟩
def support1901 : ℕ := 0x120fbaeaf3ebbebdbd7dcecff8dbcbfb538cd794bfedb9dc5f578f7269cdb18bf3edc31030fdffd47be99dde8e5fb0d30fff7bba077efc193acdca754fc45839fed97a8399591c6db5dc03e7531f17fedf2edfbefdd9922bf53b73dfcaff377dcabc8a9becdafd6c74d17de95779b1ed7e7fbda9f22babdd4776e669cfc32a917545f4d5173fffef0bc9c3b7ea6ff3fdddffdfefe3acdd07abfde99fbf22db29db88a573dfa0f6362899c574a3c5fb6f9e26fbb93abf56fa4dafedcdd1bf0fbeea44bbdf9a8664ffad51a7cceba9b77f7bf57dfa76ec1edffbefb1df7dfbaebffe9b8bfbff3f79d091f35dbf9fbf

theorem row1901_0 : rowOK 16 1901 support1901 0 1024=true := by decide +kernel
theorem row1901_1024 : rowOK 16 1901 support1901 1024 877=true := by decide +kernel
theorem column1901_0 : columnOK 1901 support1901 gate1901.mask 0 1024=true := by decide +kernel
theorem column1901_1024 : columnOK 1901 support1901 gate1901.mask 1024 876=true := by decide +kernel

theorem safe1901 : Honest 16 gate1901 := by
  refine make (q:=1901) (d:=1900) (image:=support1901) (mask:=gate1901.mask) (by norm_num) (by decide) (by decide) (by decide +kernel) ?_ ?_
  · intro i hi
    by_cases cut0 : i < 1024
    · exact row_part row1901_0 (by omega) cut0
    exact row_part row1901_1024 (by omega) hi
  · intro i hi
    by_cases cut0 : i < 1024
    · exact column_part column1901_0 (by omega) cut0
    exact column_part column1901_1024 (by omega) hi


end Window.Exponents
