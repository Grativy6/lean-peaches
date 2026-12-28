(* The input tree is proposed. The bounds and all equations are checked. *)
From Stdlib Require Import ZArith.
Require Import MixedTail BranchModel AllDigits.
Open Scope Z_scope.

Definition data : plan :=
  bundle 152 152 147 (fork (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 131 128 false 139 0))
    (finish (stop 263 259 true 139 128))) (fork
    (finish (stop 264 262 true 139 522561225183327232313575941706531366502464))
    (finish (stop 133 130 false 139 0)))) (fork (fork
    (finish (stop 267 263 true 140 1043832399031570801192998253549328716005408))
    (finish (stop 134 131 false 139 0))) (fork
    (finish (stop 265 262 true 139 445772053035736526652286125017922829025376))
    (finish (stop 134 131 false 139 0))))) (fork (fork (fork (fork
    (finish (stop 275 276 true 144 11292781242999253966311424188832875478515728))
    (finish (stop 135 132 false 139 0)))
    (finish (stop 135 131 false 139 0))) (fork
    (finish (stop 268 265 true 140 1127274593031736175259926735440532169818192))
    (finish (stop 135 131 false 139 0)))) (fork (fork
    (finish (stop 266 263 true 139 684743021846153097561524767711824978116656))
    (finish (stop 135 131 false 139 0))) (fork
    (finish (stop 266 263 true 139 643170891864455673590219314643729769300080))
    (finish (stop 135 131 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 268 271 true 140 1114075049893072384733861079499918708461576))
    (finish (stop 136 139 false 139 0)))
    (finish (stop 267 267 true 139 136))) (fork
    (finish (stop 271 269 true 141 1538321203122910881077987103173693283500104))
    (finish (stop 136 137 false 139 0)))) (fork (fork
    (finish (stop 269 267 true 140 1070195118695075140277180669168311376805928))
    (finish (stop 136 136 false 139 0))) (fork
    (finish (stop 273 271 true 142 3013896687632014482631789116610026561077352))
    (finish (stop 136 136 false 139 0))))) (fork (fork (fork
    (finish (stop 269 266 true 140 1015893007454070735839326343805739678564376))
    (finish (stop 136 135 false 139 0))) (fork
    (finish (stop 269 266 true 140 968945823132598432271543476410917882691672))
    (finish (stop 136 135 false 139 0)))) (fork (fork
    (finish (stop 267 264 true 139 474106538176476812810993714982068720500792))
    (finish (stop 136 135 false 139 0))) (fork
    (finish (stop 267 264 true 139 517229197719826464464329403296287681413240))
    (finish (stop 136 135 false 139 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 135 135 false 139 0))
    (finish (stop 267 266 true 139 132))) (fork
    (finish (stop 273 273 true 141 1651879415433838100820879410734974889885764)) (fork
    (finish (stop 139 140 false 139 0))
    (finish (stop 270 273 true 139 538957448212113523640931701883262746096580))))) (fork (fork
    (finish (stop 270 269 true 140 845758272620885576130734063670655606325284))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 276 276 true 143 5945747230576624493830728058493209598230628))
    (finish (stop 137 136 false 139 0))))) (fork (fork (fork
    (finish (stop 268 267 true 139 470000719307931474731605122407957778137108))
    (finish (stop 137 135 false 139 0))) (fork
    (finish (stop 280 280 true 145 22664619910473698342758661726077543153401940))
    (finish (stop 137 135 false 139 0)))) (fork (fork
    (finish (stop 270 268 true 140 767926421315833122055594649030883639558196))
    (finish (stop 137 135 false 139 0))) (fork
    (finish (stop 268 267 true 139 488496605362939722955640709881267753058420))
    (finish (stop 137 135 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 269 272 true 140 954122478737249220441510942324986894450700))
    (finish (stop 137 135 false 139 0)))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 270 270 true 140 794149991081215937557788407068264302116940))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 278 276 true 144 11426973143200785211466523768923402281156652))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 268 268 true 139 690796632492930789972910382685926910328940))
    (finish (stop 137 134 false 139 0))))) (fork (fork (fork
    (finish (stop 272 270 true 141 1692055657357114014659761303193977582780444))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 274 271 true 142 3132903259714196882896961155013352439677020))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 274 271 true 142 2917066290406400358567018854625301376270396))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 268 267 true 139 479117572624681356556431447263929641730172))
    (finish (stop 137 134 false 139 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 134 134 false 139 0))
    (finish (stop 266 266 true 139 130))) (fork
    (finish (stop 269 267 true 140 929829669307925268766680477840639482921026))
    (finish (stop 136 135 false 139 0)))) (fork (fork
    (finish (stop 272 270 true 141 1825079677823624228878053701838605115195426))
    (finish (stop 137 135 false 139 0))) (fork
    (finish (stop 270 269 true 140 840759165153687390545644903764987893252194))
    (finish (stop 137 135 false 139 0))))) (fork (fork (fork (fork
    (finish (stop 275 280 true 142 3070836553441881323029327430565151024611346))
    (finish (stop 139 140 false 139 0)))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 272 271 true 140 869897948121494540511499043271012928979026))
    (finish (stop 139 139 false 139 0)))) (fork (fork (fork (fork
    (finish (stop 274 282 true 140 710897682663271753663680841521703585579058))
    (finish (stop 275 282 true 140 905790104816938883797771592593563875660338)))
    (finish (stop 142 146 false 139 0)))
    (finish (stop 141 142 false 139 0))) (fork
    (finish (stop 273 272 true 140 1085286744770472326992627484770635459068018))
    (finish (stop 140 141 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 274 278 true 142 2844270004118915653270158137253044496015370))
    (finish (stop 138 142 false 139 0)))
    (finish (stop 269 270 true 139 138))) (fork
    (finish (stop 269 269 true 139 670715350624617939115219382769324077875274))
    (finish (stop 138 140 false 139 0)))) (fork (fork
    (finish (stop 271 270 true 140 900268237060172889312925837730742022438954))
    (finish (stop 138 139 false 139 0))) (fork
    (finish (stop 281 278 true 145 22685203253278602103955041088653398590357610))
    (finish (stop 138 139 false 139 0))))) (fork (fork (fork
    (finish (stop 273 270 true 141 1724437305067367620629208637084329429696538))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 275 273 true 142 3134376379869231594694407084800011195646042))
    (finish (stop 138 138 false 139 0)))) (fork (fork
    (finish (stop 269 267 true 139 659588467826652106064567335715863401594938))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 269 267 true 139 446450465400271264063947484950479893430394))
    (finish (stop 138 138 false 139 0))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 270 274 true 140 970278585601896306743366890200572674982918))
    (finish (stop 138 141 false 139 0)))
    (finish (stop 269 269 true 139 134))) (fork
    (finish (stop 273 272 true 141 1637824757790085304069628041527560526364742))
    (finish (stop 138 139 false 139 0)))) (fork (fork
    (finish (stop 269 267 true 139 591742905705679454144048775500636157378598))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 273 271 true 141 1536478540470224093301084706852653695500390))
    (finish (stop 138 138 false 139 0))))) (fork (fork (fork
    (finish (stop 269 266 true 139 616125597022282801801544980779186121605142))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 269 266 true 139 626627398204798788199934005511875257696342))
    (finish (stop 138 137 false 139 0)))) (fork (fork
    (finish (stop 271 269 true 140 1024651722236207362376016716719997337993270))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 271 269 true 140 1092986962550054344644359239070839495196790))
    (finish (stop 138 137 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 272 275 true 141 1427608077337902375018137436174640925114382))
    (finish (stop 138 137 false 139 0)))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 269 265 true 139 629255304301530338771557112377351912554574))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 271 270 true 140 1092055192753158173008689915068725254422574))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 283 280 true 146 44727813579640665763052849849270465558741102))
    (finish (stop 138 136 false 139 0))))) (fork (fork (fork
    (finish (stop 273 270 true 141 1663354858343826785329044126325421157384222))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 269 265 true 139 571932168652211556653488228553936536076382))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 271 269 true 140 1006778540448346982948320335799858550014014))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 271 269 true 140 1045347431181122959759486794030391945592958))
    (finish (stop 138 136 false 139 0))))))))) (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 132 129 false 139 0))
    (finish (stop 264 260 true 139 129))) (fork
    (finish (stop 267 264 true 140 921997206970231524181105797874479213314113))
    (finish (stop 134 131 false 139 0)))) (fork (fork
    (finish (stop 266 263 true 139 525200951617186015071175525036080580526113))
    (finish (stop 135 132 false 139 0))) (fork
    (finish (stop 266 263 true 139 479582272971185783388743033015980192170081))
    (finish (stop 135 132 false 139 0))))) (fork (fork (fork
    (finish (stop 269 266 true 140 860710082777154869237121672857199821455377))
    (finish (stop 136 132 false 139 0))) (fork
    (finish (stop 267 264 true 139 652823428648202041216488099642542150123601))
    (finish (stop 136 132 false 139 0)))) (fork (fork
    (finish (stop 269 266 true 140 809584570925860851982896128454823916863537))
    (finish (stop 136 132 false 139 0))) (fork
    (finish (stop 277 275 true 144 11361597561619500982299257308659209748873329))
    (finish (stop 136 132 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 277 279 true 144 11574557955642745826630399307085399573237769))
    (finish (stop 137 140 false 139 0)))
    (finish (stop 268 268 true 139 137))) (fork
    (finish (stop 270 269 true 140 1023512430502231897521029438156173893173321))
    (finish (stop 137 138 false 139 0)))) (fork (fork
    (finish (stop 268 266 true 139 616077266782027553877423898631720941912105))
    (finish (stop 137 137 false 139 0))) (fork
    (finish (stop 268 266 true 139 584298117010708267081368338502808978325609))
    (finish (stop 137 137 false 139 0))))) (fork (fork (fork
    (finish (stop 270 267 true 140 699553363672170323982001462078460154347545))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 270 267 true 140 934028795368010548867514246362696677064793))
    (finish (stop 137 136 false 139 0)))) (fork (fork
    (finish (stop 270 267 true 140 1041358997665401525480554810902098363809849))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 268 265 true 139 539007269202766526125985378171920846946425))
    (finish (stop 137 136 false 139 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 136 136 false 139 0))
    (finish (stop 268 267 true 139 133))) (fork (fork (fork (fork (fork (fork
    (finish (stop 272 282 true 140 762822791267507455440961322749486253998149))
    (finish (stop 273 284 true 140 1140937014358217519395610298316723281539141)))
    (finish (stop 143 152 false 139 0)))
    (finish (stop 142 149 false 139 0)))
    (finish (stop 141 147 false 139 0)))
    (finish (stop 140 142 false 139 0)))
    (finish (stop 139 140 false 139 0)))) (fork (fork
    (finish (stop 271 270 true 140 753133858277919405067286795323360453591077))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 281 280 true 145 22614150593225311057262447874394842281803877))
    (finish (stop 138 137 false 139 0))))) (fork (fork (fork
    (finish (stop 271 269 true 140 1092525044470860763948123417029185089044501))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 273 271 true 141 1789656944880324584971492621028828985163861))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 275 272 true 142 3084822389371682611634153544593750844506165))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 285 284 true 147 89579822247839499355774594007411164832596085))
    (finish (stop 138 136 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 272 274 true 141 1587165586970385717223574285972936352104461))
    (finish (stop 138 136 false 139 0)))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 271 271 true 140 1077773297225172975158018955136948601094221))
    (finish (stop 138 135 false 139 0)))) (fork (fork
    (finish (stop 269 269 true 139 689667187240036504499057427511901478191149))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 271 270 true 140 893181231754153672262593560214796404523117))
    (finish (stop 138 135 false 139 0))))) (fork (fork (fork
    (finish (stop 269 268 true 139 631719531564778524264352973745543492665373))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 275 272 true 142 2957503289610171337432585406301056045940829))
    (finish (stop 138 135 false 139 0)))) (fork (fork
    (finish (stop 271 269 true 140 1137965072635974056025430560387573523415101))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 271 269 true 140 1088903574147003083082798743781658276659325))
    (finish (stop 138 135 false 139 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 135 135 false 139 0))
    (finish (stop 267 267 true 139 131))) (fork
    (finish (stop 272 270 true 141 1442981599837222293385057564517892286840899))
    (finish (stop 137 136 false 139 0)))) (fork (fork
    (finish (stop 271 270 true 140 969463370886858326326492286699884790153251))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 271 270 true 140 1075221027689746469884491159573775794569315))
    (finish (stop 138 136 false 139 0))))) (fork (fork (fork
    (finish (stop 272 270 true 140 999576728050952676161188576601705917972499))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 280 280 true 144 11157034770471127389560832040969231327559763))
    (finish (stop 139 139 false 139 0)))) (fork (fork
    (finish (stop 272 270 true 140 1001439707189722785993617928157743223406643))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 270 268 true 139 508280834852202410807940974166480401727603))
    (finish (stop 139 139 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 274 279 true 140 1118044043321642313204369277177856251223051))
    (finish (stop 142 147 false 139 0)))
    (finish (stop 273 277 true 139 139))) (fork
    (finish (stop 273 276 true 139 653993645131434050163987470280989027074123))
    (finish (stop 142 145 false 139 0)))) (fork (fork
    (finish (stop 274 276 true 139 528898633572223933440190112581436246589483))
    (finish (stop 143 147 false 139 0))) (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 275 292 true 139 497317029244955503916847001047580249423979))
    (finish (stop 278 293 true 140 891093163984791061391943009127182008049771)))
    (finish (stop 149 163 false 139 0)))
    (finish (stop 148 160 false 139 0)))
    (finish (stop 147 158 false 139 0)))
    (finish (stop 146 153 false 139 0)))
    (finish (stop 145 151 false 139 0)))
    (finish (stop 144 148 false 139 0))))) (fork (fork (fork
    (finish (stop 274 273 true 140 1071803509701575686867078823164220616474651))
    (finish (stop 141 142 false 139 0))) (fork
    (finish (stop 272 272 true 139 679516893809142112945084609488968778514523))
    (finish (stop 141 142 false 139 0)))) (fork (fork
    (finish (stop 274 273 true 140 738261090481347275642064098802205850599483))
    (finish (stop 141 142 false 139 0))) (fork
    (finish (stop 274 273 true 140 1069847761599430529128849765765479256817787))
    (finish (stop 141 142 false 139 0))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 140 144 false 139 0)) (fork (fork (fork
    (finish (stop 144 151 false 139 0))
    (finish (stop 276 286 true 141 1542378241869853010101772665291449395226887)))
    (finish (stop 143 150 false 139 0)))
    (finish (stop 142 146 false 139 0))))
    (finish (stop 272 275 true 139 135))) (fork
    (finish (stop 274 275 true 140 1093826162437989647203436618518094030045255))
    (finish (stop 141 143 false 139 0)))) (fork (fork
    (finish (stop 272 273 true 139 480090300197580018918233479994696487927847))
    (finish (stop 141 142 false 139 0))) (fork
    (finish (stop 274 274 true 140 778339306613220773847956267896564543914087))
    (finish (stop 141 142 false 139 0))))) (fork (fork (fork
    (finish (stop 274 273 true 140 928154428178532230344096462049657694978071))
    (finish (stop 141 141 false 139 0))) (fork
    (finish (stop 274 273 true 140 1089823415785486174267024649205751557914711))
    (finish (stop 141 141 false 139 0)))) (fork (fork
    (finish (stop 282 282 true 144 11368851262151036745963229353834132862402615))
    (finish (stop 141 141 false 139 0))) (fork
    (finish (stop 276 275 true 141 1833781675336937379604125759449798891536503))
    (finish (stop 141 141 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 278 282 true 142 3204344091647125551660472735131825841012751))
    (finish (stop 142 142 false 139 0)))
    (finish (stop 142 141 false 139 0))) (fork
    (finish (stop 277 279 true 141 1658280880630108864666449492329521968316495))
    (finish (stop 142 141 false 139 0)))) (fork (fork
    (finish (stop 275 277 true 140 783299855315901410353207277944584619950127))
    (finish (stop 142 141 false 139 0))) (fork
    (finish (stop 275 277 true 140 714329949544304833044735834784660270874735))
    (finish (stop 142 141 false 139 0))))) (fork (fork (fork
    (finish (stop 278 278 true 141 1642846507157013688182234146505343832686623))
    (finish (stop 143 146 false 139 0))) (fork
    (finish (stop 278 278 true 141 1641029048926329042968227928962783017697375))
    (finish (stop 143 146 false 139 0)))) (fork (fork
    (finish (stop 281 283 true 142 2998996269936136235686598531123912372125759))
    (finish (stop 144 147 false 139 0))) (fork
    (finish (stop 276 279 true 139 539007269202766526125985378171920846946431)) (fork
    (finish (stop 146 150 false 139 0))
    (finish (stop 277 282 true 139 696898287454081973172991196020261297061887))))))))))).

Theorem result : confirms 445546581992395530695971504563591004024885 0 data=true.
Proof. vm_compute;reflexivity. Qed.
