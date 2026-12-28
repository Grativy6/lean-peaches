(* The input tree is proposed. The bounds and all equations are checked. *)
From Stdlib Require Import ZArith.
Require Import MixedTail BranchModel AllDigits.
Open Scope Z_scope.

Definition data : plan :=
  bundle 151 151 147 (fork (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 131 128 false 139 0))
    (finish (stop 263 259 true 139 128))) (fork
    (finish (stop 266 263 true 140 728825643892601769819259344339022039220288))
    (finish (stop 133 130 false 139 0)))) (fork (fork
    (finish (stop 271 266 true 142 2980618010371231929635058355006962212536352))
    (finish (stop 134 131 false 139 0))) (fork
    (finish (stop 267 263 true 140 1116589832689478337341255944649994902962272))
    (finish (stop 134 131 false 139 0))))) (fork (fork (fork (fork
    (finish (stop 279 279 true 146 44916829222414968886665543740727575198040080))
    (finish (stop 135 132 false 139 0)))
    (finish (stop 135 131 false 139 0))) (fork
    (finish (stop 268 265 true 140 1071433810050595212994553083149827910402128))
    (finish (stop 135 131 false 139 0)))) (fork (fork
    (finish (stop 274 272 true 143 5746217547999763281394959974377362032689200))
    (finish (stop 135 131 false 139 0))) (fork
    (finish (stop 272 271 true 142 3081150494229434993391024765729838727168112))
    (finish (stop 135 131 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 270 272 true 141 1513613110626774270899967870329735300401160))
    (finish (stop 136 139 false 139 0)))
    (finish (stop 267 267 true 139 136))) (fork
    (finish (stop 269 268 true 140 1102171312651129342397869818914713330778184))
    (finish (stop 136 137 false 139 0)))) (fork (fork
    (finish (stop 269 267 true 140 872863805347155090690406816067909631082536))
    (finish (stop 136 136 false 139 0))) (fork
    (finish (stop 269 267 true 140 919172270600546590644107637446002805309544))
    (finish (stop 136 136 false 139 0))))) (fork (fork (fork
    (finish (stop 271 267 true 141 1674925680163399234004920909958461668720664))
    (finish (stop 136 135 false 139 0))) (fork
    (finish (stop 273 270 true 142 3025111014041080858501760532396123113914456))
    (finish (stop 136 135 false 139 0)))) (fork (fork
    (finish (stop 269 266 true 140 818114634795981773644759326354093918650424))
    (finish (stop 136 135 false 139 0))) (fork
    (finish (stop 269 266 true 140 699620546389449480880698192879715442753656))
    (finish (stop 136 135 false 139 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 135 135 false 139 0))
    (finish (stop 267 266 true 139 132))) (fork (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 271 285 true 140 901434580578211025068058110397738442031172))
    (finish (stop 272 287 true 140 981150925436985480597122979575402782310468)))
    (finish (stop 144 157 false 139 0)))
    (finish (stop 143 153 false 139 0)))
    (finish (stop 142 151 false 139 0)))
    (finish (stop 141 148 false 139 0)))
    (finish (stop 140 146 false 139 0)))
    (finish (stop 139 141 false 139 0)))
    (finish (stop 138 139 false 139 0)))) (fork (fork
    (finish (stop 274 272 true 142 2937736487441116211888933197838286713782308))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 270 269 true 140 1093279871049475118657393354996075500404836))
    (finish (stop 137 136 false 139 0))))) (fork (fork (fork
    (finish (stop 268 267 true 139 472455278427998925944143524193080101044244))
    (finish (stop 137 135 false 139 0))) (fork
    (finish (stop 276 277 true 143 5768997940685158208863993586183299697475668))
    (finish (stop 137 135 false 139 0)))) (fork (fork
    (finish (stop 270 268 true 140 1136142619904944396222045922104773676367924))
    (finish (stop 137 135 false 139 0))) (fork
    (finish (stop 268 267 true 139 586221447613046737931528604953078686285940))
    (finish (stop 137 135 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 267 264 true 139 680417570434383872745682378207324466266124))
    (finish (stop 137 135 false 139 0)))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 274 273 true 142 2888514126441999743183732489573956268851276))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 272 271 true 141 1709368775916941072697798851137002021060652))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 268 268 true 139 676293758137920519112625169802973140746348))
    (finish (stop 137 134 false 139 0))))) (fork (fork (fork
    (finish (stop 276 274 true 143 5839629307251278939706642648311943214923804))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 274 271 true 142 3228861677553133972609834545307018002956380))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 268 267 true 139 461693354161313324421461425645032050786364))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 268 267 true 139 500895644107621418218087422139562807263356))
    (finish (stop 137 134 false 139 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 134 134 false 139 0))
    (finish (stop 266 266 true 139 130))) (fork
    (finish (stop 267 266 true 139 671161635528585924757931185696697797836866))
    (finish (stop 136 135 false 139 0)))) (fork (fork
    (finish (stop 272 270 true 141 1767183438285286335756835974931022377648162))
    (finish (stop 137 135 false 139 0))) (fork
    (finish (stop 268 267 true 139 555380811613746132005635213729281230241890))
    (finish (stop 137 135 false 139 0))))) (fork (fork (fork
    (finish (stop 272 271 true 140 1056277438033565745609526538594554010927122))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 278 280 true 143 6014962195746231656656670372743817835053138))
    (finish (stop 139 139 false 139 0)))) (fork (fork
    (finish (stop 275 277 true 141 1507318076952972074752387947908510297096242))
    (finish (stop 140 141 false 139 0))) (fork (fork
    (finish (stop 272 275 true 139 678901869619149997169746552231125711847538))
    (finish (stop 275 280 true 140 713521289099551138772914713995797915602290)))
    (finish (stop 141 142 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 274 278 true 142 2981271897839946044187170012307114952724490))
    (finish (stop 138 142 false 139 0)))
    (finish (stop 269 270 true 139 138))) (fork
    (finish (stop 285 284 true 147 89375012322634505571163506960963027114917962))
    (finish (stop 138 140 false 139 0)))) (fork (fork
    (finish (stop 269 268 true 139 686410610806845724726605574746860416925738))
    (finish (stop 138 139 false 139 0))) (fork
    (finish (stop 269 268 true 139 587592670905823483490291966667669762998378))
    (finish (stop 138 139 false 139 0))))) (fork (fork (fork
    (finish (stop 269 267 true 139 688585138394299913114245801576696800870426))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 273 270 true 141 1520949713078824913971365275416974673838170))
    (finish (stop 138 138 false 139 0)))) (fork (fork
    (finish (stop 269 267 true 139 516231320279362162975239992371848119582778))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 269 267 true 139 604341483651586711110953302798820343545978))
    (finish (stop 138 138 false 139 0))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 272 275 true 141 1775206659618501296272613254582546513116678))
    (finish (stop 138 141 false 139 0)))
    (finish (stop 269 269 true 139 134))) (fork
    (finish (stop 271 271 true 140 859048904390114739970466419203613625679942))
    (finish (stop 138 139 false 139 0)))) (fork (fork
    (finish (stop 269 267 true 139 480848686994320445355650838724966948536358))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 269 267 true 139 579732577113670319961050129854992710893670))
    (finish (stop 138 138 false 139 0))))) (fork (fork (fork
    (finish (stop 271 269 true 140 1101834186865452916776577712588883746619414))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 275 272 true 142 2941800693720779986579883649050325490335830))
    (finish (stop 138 137 false 139 0)))) (fork (fork
    (finish (stop 273 270 true 141 1817765819331698763496657625115318240149558))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 269 266 true 139 658106097625094988338166490773039720956022))
    (finish (stop 138 137 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 270 274 true 140 1004794481798113403035401134790209107394574))
    (finish (stop 138 137 false 139 0)))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 271 271 true 140 813995688690778435372694371376126522032206))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 273 271 true 141 1694556304743886648337986366350441085665326))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 269 265 true 139 614023580372884038329184633425902373437550))
    (finish (stop 138 136 false 139 0))))) (fork (fork (fork
    (finish (stop 271 269 true 140 756566871218286889623046779787387556855838))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 275 272 true 142 3051894205594451852948622261018218582769758))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 273 270 true 141 1510266587887056273211310050768229781995582))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 271 269 true 140 1045347431181122959759486794030391945592958))
    (finish (stop 138 136 false 139 0))))))))) (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 134 133 false 139 0))
    (finish (stop 266 265 true 139 129))) (fork
    (finish (stop 269 268 true 140 791692811961160637865156338805496845697089))
    (finish (stop 136 134 false 139 0)))) (fork (fork
    (finish (stop 270 268 true 140 1078075084694276762224517030849338335559713))
    (finish (stop 137 137 false 139 0))) (fork
    (finish (stop 270 268 true 140 849603440480077548950764632908553451995233))
    (finish (stop 137 137 false 139 0))))) (fork (fork (fork (fork
    (finish (stop 272 270 true 141 1499399378158181709490724091569453735608337))
    (finish (stop 138 138 false 139 0)))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 273 275 true 141 1526908374717411451839430090226902834872401))
    (finish (stop 138 137 false 139 0)))) (fork (fork
    (finish (stop 269 268 true 139 562185977344420915642226231397079027023921))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 269 268 true 139 644345929412729539221866280085017593905265))
    (finish (stop 138 137 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 270 275 true 139 491136046399680336446639621977472072696841))
    (finish (stop 140 144 false 139 0)))
    (finish (stop 271 274 true 139 137))) (fork
    (finish (stop 275 277 true 141 1655245210492721342309821761395090369019977))
    (finish (stop 140 142 false 139 0)))) (fork (fork
    (finish (stop 281 283 true 144 11307145620080640885465711684432670194925609))
    (finish (stop 140 141 false 139 0))) (fork
    (finish (stop 287 287 true 147 89438498280790117266172285187139474284347497))
    (finish (stop 140 141 false 139 0))))) (fork (fork (fork
    (finish (stop 278 280 true 141 1492966654867993880020995116106691112861721)) (fork (fork (fork (fork (fork (fork
    (finish (stop 149 158 false 139 0))
    (finish (stop 277 292 true 140 891093163984791061391943009127182008049817)))
    (finish (stop 148 155 false 139 0)))
    (finish (stop 147 154 false 139 0)))
    (finish (stop 146 152 false 139 0)))
    (finish (stop 145 151 false 139 0)))
    (finish (stop 144 147 false 139 0)))) (fork
    (finish (stop 273 276 true 139 528794799760285505101366138771840618725465))
    (finish (stop 142 144 false 139 0)))) (fork (fork
    (finish (stop 278 278 true 142 3078940329459150577148931840319761632198713))
    (finish (stop 141 143 false 139 0))) (fork
    (finish (stop 276 276 true 141 1473422648767663546796412050179556355604601))
    (finish (stop 141 143 false 139 0))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 138 141 false 139 0)) (fork (fork
    (finish (stop 141 147 false 139 0))
    (finish (stop 270 278 true 139 560217345545827766919516826495468652500229)))
    (finish (stop 140 143 false 139 0))))
    (finish (stop 270 272 true 139 133))) (fork
    (finish (stop 272 272 true 140 890184778875130846959362180263779068018757))
    (finish (stop 139 140 false 139 0)))) (fork (fork
    (finish (stop 270 270 true 139 528796715617997684565233690803812723327013))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 276 274 true 142 3056198566388004786656084168341765662703717))
    (finish (stop 139 139 false 139 0))))) (fork (fork (fork
    (finish (stop 272 270 true 140 1084202757362393783729811757885602771501077))
    (finish (stop 139 138 false 139 0))) (fork
    (finish (stop 278 279 true 143 5691817348316435673504173780748398330118229))
    (finish (stop 139 138 false 139 0)))) (fork (fork
    (finish (stop 270 269 true 139 466859182924982795226262738495318028976181))
    (finish (stop 139 138 false 139 0))) (fork
    (finish (stop 272 270 true 140 758489395866771835059861999965411343335541))
    (finish (stop 139 138 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 269 274 true 139 447017350217510895159949741201531292090381))
    (finish (stop 139 138 false 139 0)))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 270 271 true 139 629725147612499628808762154243351973462093))
    (finish (stop 139 137 false 139 0)))) (fork (fork
    (finish (stop 272 271 true 140 829766764483200588414321297624789405401133))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 272 271 true 140 737484935077378594436236040798861338345581))
    (finish (stop 139 137 false 139 0))))) (fork (fork (fork
    (finish (stop 270 269 true 139 664201921317881701492672616387048416215069))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 286 286 true 147 89265176192063089055473077463131332840259677))
    (finish (stop 139 137 false 139 0)))) (fork (fork
    (finish (stop 274 272 true 141 1518316788697255873389345577840513770324029))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 272 270 true 140 871122859317602466466238995025326621327485))
    (finish (stop 139 137 false 139 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 136 136 false 139 0))
    (finish (stop 268 268 true 139 131))) (fork
    (finish (stop 271 271 true 140 909803054218506925950589132003070730829891))
    (finish (stop 138 137 false 139 0)))) (fork (fork (fork (fork
    (finish (stop 274 278 true 140 782320149783556681730738681428385950859299))
    (finish (stop 275 282 true 140 924662770477354826126051541128573228023331)))
    (finish (stop 142 145 false 139 0)))
    (finish (stop 141 143 false 139 0))) (fork
    (finish (stop 279 280 true 143 5747076551288630833543828668334644997914723))
    (finish (stop 140 141 false 139 0))))) (fork (fork (fork
    (finish (stop 270 268 true 139 623211814456233087905795723846085383290899))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 274 271 true 141 1752188779626020897679901787116737537245267))
    (finish (stop 139 139 false 139 0)))) (fork (fork
    (finish (stop 274 271 true 141 1517061854088259610366649866484011025563699))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 270 268 true 139 593324842022521328356326549883216847700083))
    (finish (stop 139 139 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 269 273 true 139 660507801726883171839269946656192146513931))
    (finish (stop 139 143 false 139 0)))
    (finish (stop 270 271 true 139 139))) (fork
    (finish (stop 272 272 true 140 976981749222700003225617818215940756602955))
    (finish (stop 139 141 false 139 0)))) (fork (fork
    (finish (stop 284 283 true 146 44606427278111101977540556002090610233180203))
    (finish (stop 139 140 false 139 0))) (fork
    (finish (stop 270 269 true 139 583171783206967458132876989117089238220907))
    (finish (stop 139 140 false 139 0))))) (fork (fork (fork
    (finish (stop 274 271 true 141 1552883556252809190994980954304537243418651))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 276 274 true 142 2834324310377101102559017515005709515751515))
    (finish (stop 139 139 false 139 0)))) (fork (fork
    (finish (stop 274 271 true 141 1698882896662823800354334473734168145559611))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 276 274 true 142 3168709400767778971770944344404625585078395))
    (finish (stop 139 139 false 139 0))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 273 276 true 141 1758375886601028191494490442270433748657159))
    (finish (stop 139 142 false 139 0)))
    (finish (stop 270 270 true 139 135))) (fork
    (finish (stop 272 272 true 140 863526546538430381717819512796942371389511))
    (finish (stop 139 140 false 139 0)))) (fork (fork
    (finish (stop 274 272 true 141 1616542873005663021985270220734001175330855))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 282 280 true 145 22646474648316944736619355367864224643547239))
    (finish (stop 139 139 false 139 0))))) (fork (fork (fork
    (finish (stop 270 267 true 139 693247934929495662080831838591064551194647))
    (finish (stop 139 138 false 139 0))) (fork
    (finish (stop 270 267 true 139 509153179871071360147543302519855238873175))
    (finish (stop 139 138 false 139 0)))) (fork (fork
    (finish (stop 272 270 true 140 1019893603560076064653126862853928791310391))
    (finish (stop 139 138 false 139 0))) (fork
    (finish (stop 274 271 true 141 1395157704375847700199835890470249666969719))
    (finish (stop 139 138 false 139 0)))))) (fork (fork (fork (fork
    (finish (stop 270 266 true 139 692271308577675813425383982654060457099279))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 274 273 true 141 1503796198918899860084508867694348719882319))
    (finish (stop 139 137 false 139 0)))) (fork (fork
    (finish (stop 272 271 true 140 1032020972076029144435652495727893602631727))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 272 271 true 140 746356202721247122971996049119172358045807))
    (finish (stop 139 137 false 139 0))))) (fork (fork (fork
    (finish (stop 270 266 true 139 656566257251907751041333562270191435382815))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 276 273 true 142 3105510537710885177324599829990901077246047))
    (finish (stop 139 137 false 139 0)))) (fork (fork
    (finish (stop 272 270 true 140 1052712722454352874929930188635671673962559))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 270 266 true 139 127))
    (finish (stop 139 137 false 139 0)))))))))).

Theorem result : confirms 445546581992395530695971504563591004024908 0 data=true.
Proof. vm_compute;reflexivity. Qed.
