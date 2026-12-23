import StripeTable

/- Integer products proposed by side_rows.py. The kernel checks
   every row, including the precision for all higher input bits. -/
namespace Stripes.Share

set_option maxRecDepth 22000
set_option maxHeartbeats 6000000

def batch1 : List Stripes.Row := [
  ⟨391112,20,34,21,37,69,70,69⟩,
  ⟨657497,20,34,21,37,69,70,69⟩,
  ⟨172182,21,35,22,40,74,74,74⟩,
  ⟨1220758,21,35,22,40,74,74,74⟩,
  ⟨696470,22,35,22,41,75,75,76⟩]

theorem batch1_valid : batch1.all Stripes.Row.valid := by decide +kernel

def batch2 : List Stripes.Row := [
  ⟨2793622,22,35,22,41,75,75,76⟩,
  ⟨876428,21,35,22,40,74,74,74⟩,
  ⟨1925004,21,35,22,40,74,74,74⟩,
  ⟨1400716,22,35,22,41,75,75,76⟩,
  ⟨3497868,22,35,22,41,75,75,76⟩]

theorem batch2_valid : batch2.all Stripes.Row.valid := by decide +kernel

def batch3 : List Stripes.Row := [
  ⟨1701107,22,42,23,43,81,82,81⟩,
  ⟨2493238,22,42,23,43,81,82,81⟩,
  ⟨1745046,23,4194339,23,43,80,80,80⟩,
  ⟨5939350,23,4194339,23,43,80,80,80⟩,
  ⟨2449292,23,4194339,23,43,80,80,80⟩]

theorem batch3_valid : batch3.all Stripes.Row.valid := by decide +kernel

def batch4 : List Stripes.Row := [
  ⟨6643596,23,4194339,23,43,80,80,80⟩,
  ⟨8940448759,35,68,38,69,134,134,134⟩,
  ⟨16624275814,35,68,38,69,134,134,134⟩,
  ⟨17735462621,35,68,38,69,134,134,134⟩,
  ⟨25419289676,35,68,38,69,134,134,134⟩]

theorem batch4_valid : batch4.all Stripes.Row.valid := by decide +kernel

def batch5 : List Stripes.Row := [
  ⟨26120317943,36,68,38,70,135,135,136⟩,
  ⟨33804144998,36,68,38,70,135,135,136⟩,
  ⟨34915331805,36,68,38,70,135,135,136⟩,
  ⟨42599158860,36,68,38,70,135,135,136⟩,
  ⟨40417926696,38,67,39,73,140,141,140⟩]

theorem batch5_valid : batch5.all Stripes.Row.valid := by decide +kernel

def batch6 : List Stripes.Row := [
  ⟨177856880168,38,67,39,73,140,141,140⟩,
  ⟨97021026842,38,67,39,73,140,141,140⟩,
  ⟨234459980314,38,67,39,73,140,141,140⟩,
  ⟨16058516277,36,69,39,72,138,138,138⟩,
  ⟨50418254645,37,69,39,73,140,140,141⟩]

theorem batch6_valid : batch6.all Stripes.Row.valid := by decide +kernel

def batch7 : List Stripes.Row := [
  ⟨52660960527,36,69,39,72,138,138,138⟩,
  ⟨87020698895,37,69,39,73,140,140,141⟩,
  ⟨88185981611,38,74,39,75,145,146,145⟩,
  ⟨186691925406,38,74,39,75,145,146,145⟩,
  ⟨555593437,38,274877907012,39,73,139,140,139⟩]

theorem batch7_valid : batch7.all Stripes.Row.valid := by decide +kernel

def batch8 : List Stripes.Row := [
  ⟨60480056311,37,274877907012,39,72,139,139,139⟩,
  ⟨69275070173,38,274877907012,39,73,139,139,140⟩,
  ⟨76958897228,37,274877907012,39,72,139,139,139⟩,
  ⟨205602836838,38,274877907012,39,73,139,139,140⟩,
  ⟨274322313574,38,274877907012,39,73,139,140,139⟩]

theorem batch8_valid : batch8.all Stripes.Row.valid := by decide +kernel

def batch9 : List Stripes.Row := [
  ⟨136883360102,39,274877907012,40,75,142,142,142⟩,
  ⟨137994546909,39,274877907012,40,75,142,142,142⟩,
  ⟨18301222159,39,549755813957,40,76,143,144,143⟩,
  ⟨155740175631,39,549755813957,40,76,143,143,144⟩,
  ⟨394015638325,39,549755813957,40,76,143,143,144⟩]

theorem batch9_valid : batch9.all Stripes.Row.valid := by decide +kernel

def batch10 : List Stripes.Row := [
  ⟨531454591797,39,549755813957,40,76,143,144,143⟩,
  ⟨68163883366,39,824633720900,40,75,142,142,142⟩,
  ⟨206714023645,39,824633720900,40,75,142,142,142⟩,
  ⟨256576684853,40,549755813957,41,78,148,148,148⟩,
  ⟨293179129103,40,549755813957,41,78,148,148,148⟩]

theorem batch10_valid : batch10.all Stripes.Row.valid := by decide +kernel

def batch11 : List Stripes.Row := [
  ⟨119137731381,40,1649267441733,41,78,148,148,148⟩,
  ⟨430618082575,40,1649267441733,41,78,148,148,148⟩,
  ⟨7176344181380,44,82,45,86,167,168,167⟩,
  ⟨10415841863117,44,82,45,86,167,168,167⟩,
  ⟨195872096680023,51,90,51,100,192,192,193⟩]

theorem batch11_valid : batch11.all Stripes.Row.valid := by decide +kernel

def batch12 : List Stripes.Row := [
  ⟨367077856741378,50,90,51,99,191,191,191⟩,
  ⟨758822050101335,50,90,51,99,191,191,191⟩,
  ⟨2055927717005314,51,90,51,100,192,192,193⟩,
  ⟨930027810162690,52,2251799813685338,52,102,196,196,196⟩,
  ⟨1321772003522647,52,2251799813685338,52,102,196,196,196⟩]

theorem batch12_valid : batch12.all Stripes.Row.valid := by decide +kernel

def batch13 : List Stripes.Row := [
  ⟨3421571718955796,53,99,54,104,201,202,201⟩,
  ⟨7925171346326292,53,99,54,104,201,202,201⟩,
  ⟨6770831204835683,56,106,57,111,215,216,215⟩,
  ⟨65286762833092358,56,106,57,111,215,216,215⟩,
  ⟨1503528063828851946,63,122,64,125,242,243,242⟩]

theorem batch13_valid : batch13.all Stripes.Row.valid := by decide +kernel

def batch14 : List Stripes.Row := [
  ⟨7719843973025923983,63,122,64,125,242,243,242⟩,
  ⟨290212770910404951026,70,131,71,136,266,266,266⟩,
  ⟨880508581269110602738,70,131,71,136,266,266,266⟩,
  ⟨300083039448300700816,70,131,71,136,266,266,266⟩,
  ⟨890378849807006352528,70,131,71,136,266,266,266⟩]

theorem batch14_valid : batch14.all Stripes.Row.valid := by decide +kernel

def batch15 : List Stripes.Row := [
  ⟨585360676089757776882,71,131,71,137,267,267,268⟩,
  ⟨1765952296807169080306,71,131,71,137,267,267,268⟩,
  ⟨595230944627653526672,71,131,71,137,267,267,268⟩,
  ⟨1775822565345064830096,71,131,71,137,267,267,268⟩,
  ⟨77992021444652281273,68,133,71,135,265,265,265⟩]

theorem batch15_valid : batch15.all Stripes.Row.valid := by decide +kernel

def batch16 : List Stripes.Row := [
  ⟨217155883734700544715,68,133,71,135,265,265,265⟩,
  ⟨225565974034328694201,69,133,71,136,265,265,266⟩,
  ⟨364729836324376957643,69,133,71,136,265,265,266⟩,
  ⟨6817565417370190654,67,134,71,135,265,266,265⟩,
  ⟨140756387172306222407,67,134,71,135,265,266,265⟩]

theorem batch16_valid : batch16.all Stripes.Row.valid := by decide +kernel

def batch17 : List Stripes.Row := [
  ⟨47574274925641108889,69,135,71,138,269,269,269⟩,
  ⟨342722180104993934745,69,135,71,138,269,269,269⟩,
  ⟨99999677664035304173,70,135,71,139,271,271,272⟩,
  ⟨690295488022740955885,70,135,71,139,271,271,272⟩,
  ⟨247573630253711717101,69,135,71,138,269,269,269⟩]

theorem batch17_valid : batch17.all Stripes.Row.valid := by decide +kernel

def batch18 : List Stripes.Row := [
  ⟨542721535433064542957,69,135,71,138,269,269,269⟩,
  ⟨490296132694670347673,70,135,71,139,271,271,272⟩,
  ⟨1080591943053375999385,70,135,71,139,271,271,272⟩,
  ⟨204426449493796193377,71,130,72,137,268,269,268⟩,
  ⟨2156756791941026413600,71,130,72,137,268,269,268⟩]

theorem batch18_valid : batch18.all Stripes.Row.valid := by decide +kernel

def cells : List Stripes.Row :=
  batch1 ++ batch2 ++ batch3 ++ batch4 ++ batch5 ++ batch6 ++ batch7 ++ batch8 ++ batch9 ++ batch10 ++ batch11 ++ batch12 ++ batch13 ++ batch14 ++ batch15 ++ batch16 ++ batch17 ++ batch18

theorem cells_valid : cells.all Stripes.Row.valid := by
  simp only [cells,List.all_append,
    batch1_valid, batch2_valid, batch3_valid, batch4_valid, batch5_valid, batch6_valid, batch7_valid, batch8_valid, batch9_valid, batch10_valid, batch11_valid, batch12_valid, batch13_valid, batch14_valid, batch15_valid, batch16_valid, batch17_valid, batch18_valid,Bool.and_self]

end Stripes.Share
