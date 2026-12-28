(* The input tree is proposed. The bounds and all equations are checked. *)
From Stdlib Require Import ZArith.
Require Import MixedTail BranchModel AllDigits.
Open Scope Z_scope.

Definition data : plan :=
  bundle 152 152 148 (fork (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 131 128 false 139 0))
    (finish (stop 263 259 true 139 128))) (fork
    (finish (stop 266 263 true 140 883432530604644983816966668674391229857856))
    (finish (stop 133 130 false 139 0)))) (fork (fork
    (finish (stop 265 262 true 139 592253589119761614960381608657242248183840))
    (finish (stop 134 131 false 139 0))) (fork
    (finish (stop 265 262 true 139 646364932790205542318269759285915480490080))
    (finish (stop 134 131 false 139 0))))) (fork (fork (fork
    (finish (stop 268 265 true 140 985717754680963788163070920328077831569424))
    (finish (stop 135 131 false 139 0))) (fork
    (finish (stop 268 265 true 140 1064744890316018907098512829515918668202064))
    (finish (stop 135 131 false 139 0)))) (fork (fork
    (finish (stop 266 263 true 139 650508391060676658102361702192418660548656))
    (finish (stop 135 131 false 139 0))) (fork
    (finish (stop 266 263 true 139 467957374372071202887531083185815868670064))
    (finish (stop 135 131 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 270 272 true 141 1594725414147600078438939862047564833806344))
    (finish (stop 136 139 false 139 0)))
    (finish (stop 267 267 true 139 136))) (fork
    (finish (stop 267 266 true 139 550614741016111209369033361790188663078984))
    (finish (stop 136 137 false 139 0)))) (fork (fork
    (finish (stop 267 265 true 139 619445982054851734134571560352729893175336))
    (finish (stop 136 136 false 139 0))) (fork
    (finish (stop 271 268 true 141 1733050773589769060312010647650171300610152))
    (finish (stop 136 136 false 139 0))))) (fork (fork (fork
    (finish (stop 271 267 true 141 1552114533094084210651307340560858313916440))
    (finish (stop 136 135 false 139 0))) (fork
    (finish (stop 269 266 true 140 1081063068702139953839132762172386199994456))
    (finish (stop 136 135 false 139 0)))) (fork (fork
    (finish (stop 267 264 true 139 500848874998509712350005271277679805464632))
    (finish (stop 136 135 false 139 0))) (fork
    (finish (stop 273 270 true 142 3229279662079706018267425024527480326717560))
    (finish (stop 136 135 false 139 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 135 135 false 139 0))
    (finish (stop 267 266 true 139 132))) (fork (fork (fork
    (finish (stop 271 275 true 140 991265328874404535369940824895161416810564))
    (finish (stop 272 277 true 140 823156654608962945025208503351512475752004)))
    (finish (stop 139 141 false 139 0)))
    (finish (stop 138 139 false 139 0)))) (fork (fork
    (finish (stop 268 268 true 139 548598253250939848815739084752706739372068))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 270 269 true 140 1067335313969078357711236609551164298494052))
    (finish (stop 137 136 false 139 0))))) (fork (fork (fork
    (finish (stop 270 268 true 140 704941756429095768220399753459168729628692))
    (finish (stop 137 135 false 139 0))) (fork
    (finish (stop 268 267 true 139 619840736943931957700813271898180317872212))
    (finish (stop 137 135 false 139 0)))) (fork (fork
    (finish (stop 270 268 true 140 1080806231021520349131668076869801262186548))
    (finish (stop 137 135 false 139 0))) (fork
    (finish (stop 270 268 true 140 937584259106848260111429348039343850127476))
    (finish (stop 137 135 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 273 275 true 142 2880623764441800456592642791718962914246668))
    (finish (stop 137 135 false 139 0)))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 278 277 true 144 11510600009579650032135123986327163094696012))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 276 275 true 143 5858339724760682481559136796655386395410476))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 268 268 true 139 615363359115885496971829614454723693248620))
    (finish (stop 137 134 false 139 0))))) (fork (fork (fork
    (finish (stop 276 274 true 143 5720542139423429650202708711221835864211484))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 278 275 true 144 11370327404342624143915185162498564606132316))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 270 268 true 140 1013712227167627975947249219351923329597500))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 272 270 true 141 1562576628900949424223816197326679627006076))
    (finish (stop 137 134 false 139 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 134 134 false 139 0))
    (finish (stop 266 266 true 139 130))) (fork
    (finish (stop 277 275 true 144 11418838463391783468409838343033161158492226))
    (finish (stop 136 135 false 139 0)))) (fork (fork
    (finish (stop 268 267 true 139 476931767386906027891106450189913417580578))
    (finish (stop 137 135 false 139 0))) (fork
    (finish (stop 278 277 true 144 11526343751174412626972238179138595654205538))
    (finish (stop 137 135 false 139 0))))) (fork (fork (fork
    (finish (stop 272 273 true 139 572676168089306237656082080158617454641170)) (fork
    (finish (stop 142 145 false 139 0))
    (finish (stop 273 275 true 139 664430025302864004260446258305446961807762)))) (fork
    (finish (stop 271 271 true 139 670671592446819428870789862481709785677906))
    (finish (stop 140 141 false 139 0)))) (fork (fork
    (finish (stop 272 271 true 140 1009526029445640712401585549190277221056562))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 270 270 true 139 484160663640689327378228491250633269051506))
    (finish (stop 139 139 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 278 281 true 144 11583220778483567359543315195816053710163978))
    (finish (stop 138 142 false 139 0)))
    (finish (stop 269 270 true 139 138))) (fork
    (finish (stop 271 271 true 140 942800362179052146154746660814866035507274))
    (finish (stop 138 140 false 139 0)))) (fork (fork
    (finish (stop 269 268 true 139 634118758240631698684254359761786318618666))
    (finish (stop 138 139 false 139 0))) (fork
    (finish (stop 271 270 true 140 916622520536007044049530937796590668087402))
    (finish (stop 138 139 false 139 0))))) (fork (fork (fork
    (finish (stop 279 276 true 144 11165072228723295960950658531962673088692250))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 269 267 true 139 612386590923028862648691815345774229717082))
    (finish (stop 138 138 false 139 0)))) (fork (fork
    (finish (stop 269 267 true 139 550936660592855184400247141388721705713722))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 287 285 true 148 178586991807446924394848261472340592736338042))
    (finish (stop 138 138 false 139 0))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 268 271 true 139 651512738270445623930982723949486755812870))
    (finish (stop 138 141 false 139 0)))
    (finish (stop 269 269 true 139 134))) (fork
    (finish (stop 269 268 true 139 488302812007707300739064042102737002823750))
    (finish (stop 138 139 false 139 0)))) (fork (fork
    (finish (stop 271 270 true 140 1077681558750320411446785385693951054315558))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 271 270 true 140 915692951417868841661436565834514888130662))
    (finish (stop 138 138 false 139 0))))) (fork (fork (fork
    (finish (stop 273 270 true 141 1632081282609487343740595824773853117153302))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 271 269 true 140 918711152612890278177919120707782833078358))
    (finish (stop 138 137 false 139 0)))) (fork (fork
    (finish (stop 271 269 true 140 771493722731705632890007715748420022960182))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 273 270 true 141 1664831480160691432494560266859925974548598))
    (finish (stop 138 137 false 139 0)))))) (fork (fork (fork (fork
    (finish (stop 269 265 true 139 543597075186469828851972064655388867035150))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 275 274 true 142 2916121166634961627428191501627248657563726))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 271 270 true 140 1114370348674658418294251832780670403346478))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 281 278 true 145 22671882934917716857156808953370417356079214))
    (finish (stop 138 136 false 139 0))))) (fork (fork (fork
    (finish (stop 275 272 true 142 3098680364962093578890139242997918854021150))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 269 265 true 139 572186984514766797220479084059165259202654))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 269 265 true 139 623227951330572173972094031150567070367806))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 271 269 true 140 1045347431181122959759486794030391945592958))
    (finish (stop 138 136 false 139 0))))))))) (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 132 129 false 139 0))
    (finish (stop 264 260 true 139 129))) (fork
    (finish (stop 265 263 true 139 532214176685781875405417457930378661593153))
    (finish (stop 134 131 false 139 0)))) (fork (fork
    (finish (stop 270 266 true 141 1586521853841646945131916435774104034869281))
    (finish (stop 135 132 false 139 0))) (fork
    (finish (stop 268 264 true 140 830964593871396142866604525875890359369825))
    (finish (stop 135 132 false 139 0))))) (fork (fork (fork
    (finish (stop 267 264 true 139 596121683464475799485289414572191576490001))
    (finish (stop 136 132 false 139 0))) (fork
    (finish (stop 275 274 true 143 5853852376173660084968492830742385352769617))
    (finish (stop 136 132 false 139 0)))) (fork (fork
    (finish (stop 267 264 true 139 679045404832389527801362224594718036066353))
    (finish (stop 136 132 false 139 0))) (fork
    (finish (stop 275 273 true 143 5676276747168090207350009902710531142189169))
    (finish (stop 136 132 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 267 270 true 139 542890839300659192026453787530973603182601))
    (finish (stop 137 140 false 139 0)))
    (finish (stop 268 268 true 139 137))) (fork
    (finish (stop 268 267 true 139 485873876986381162339748814685912732532809))
    (finish (stop 137 138 false 139 0)))) (fork (fork
    (finish (stop 272 269 true 141 1475416110282126033815874147692192871743529))
    (finish (stop 137 137 false 139 0))) (fork
    (finish (stop 268 266 true 139 691687163327138098259479648111351448993897))
    (finish (stop 137 137 false 139 0))))) (fork (fork (fork
    (finish (stop 268 265 true 139 483182678431783690138069514767734115663897))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 272 268 true 141 1583054580741330119591934399227390020550745))
    (finish (stop 137 136 false 139 0)))) (fork (fork
    (finish (stop 282 280 true 146 44974260661309889265133474275817168354410553))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 270 267 true 140 787413397055051604454248841597111641309305))
    (finish (stop 137 136 false 139 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 136 136 false 139 0))
    (finish (stop 268 267 true 139 133))) (fork
    (finish (stop 270 271 true 139 667036233824478218620672306584820710899781)) (fork
    (finish (stop 140 141 false 139 0))
    (finish (stop 271 274 true 139 684462370451970031137723441415352836231621))))) (fork (fork
    (finish (stop 275 273 true 142 3207292585401685334521123357852772744560677))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 271 270 true 140 750376133792760354796121185730622033756261))
    (finish (stop 138 137 false 139 0))))) (fork (fork (fork
    (finish (stop 271 269 true 140 792293196481992296923990795384813378338837))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 271 269 true 140 905807928358953262675794603790612318650453))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 269 268 true 139 684687094937618684597505510882821420351541))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 269 268 true 139 568165214518304440714003289846230485565557))
    (finish (stop 138 136 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 268 265 true 139 670784803840116602588891182158231877271565))
    (finish (stop 138 136 false 139 0)))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 269 270 true 139 635737213162210082331661129464296834596941))
    (finish (stop 138 135 false 139 0)))) (fork (fork
    (finish (stop 273 272 true 141 1410154272160293688667614492225599965233197))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 269 269 true 139 675553295067518584414175692782455721295981))
    (finish (stop 138 135 false 139 0))))) (fork (fork (fork
    (finish (stop 273 271 true 141 1460011774424324716183282760094496229163037))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 271 269 true 140 699481983227963647195586799251146512793693))
    (finish (stop 138 135 false 139 0)))) (fork (fork
    (finish (stop 275 272 true 142 3105286004339091663882038118088437695250493))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 269 268 true 139 637008590875996803603437265112270091845757))
    (finish (stop 138 135 false 139 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 135 135 false 139 0))
    (finish (stop 267 267 true 139 131))) (fork
    (finish (stop 268 267 true 139 653227759400048105358677595991327817859139))
    (finish (stop 137 136 false 139 0)))) (fork (fork
    (finish (stop 269 268 true 139 582163125682183729092784985689606584270883))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 273 271 true 141 1619769262326432403165943939000232237334627))
    (finish (stop 138 136 false 139 0))))) (fork (fork (fork (fork
    (finish (stop 279 283 true 144 11404320873239501986011835179676813717667859))
    (finish (stop 139 140 false 139 0)))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 276 277 true 142 3195845745367844083598440470972431782117459))
    (finish (stop 139 139 false 139 0)))) (fork (fork
    (finish (stop 270 268 true 139 449545236713838618503740871461566129635379))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 270 268 true 139 488065935492305410212819876393736921415795))
    (finish (stop 139 139 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 271 277 true 139 602866321087511265163814795459100950391819))
    (finish (stop 141 146 false 139 0)))
    (finish (stop 272 275 true 139 139))) (fork
    (finish (stop 274 275 true 140 984174653720604385473097093166072969822283))
    (finish (stop 141 144 false 139 0)))) (fork (fork
    (finish (stop 274 274 true 140 821659932021321171629550182849271933435947))
    (finish (stop 141 143 false 139 0))) (fork
    (finish (stop 274 274 true 140 1028444433180145540432396244810745174294635))
    (finish (stop 141 143 false 139 0))))) (fork (fork (fork
    (finish (stop 275 277 true 140 999540962685490165056695706784779881938971))
    (finish (stop 142 143 false 139 0))) (fork
    (finish (stop 283 287 true 144 11558311867440538046013522236860101476483163))
    (finish (stop 142 143 false 139 0)))) (fork (fork
    (finish (stop 278 279 true 141 1394238610727311066229946337298205082910779))
    (finish (stop 143 146 false 139 0))) (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 277 292 true 140 884873058319999528713492427160396645793915))
    (finish (stop 278 292 true 140 891093163984791061391943009127182008049787)))
    (finish (stop 149 162 false 139 0)))
    (finish (stop 148 159 false 139 0)))
    (finish (stop 147 157 false 139 0)))
    (finish (stop 146 152 false 139 0)))
    (finish (stop 145 150 false 139 0)))
    (finish (stop 144 147 false 139 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 140 143 false 139 0)) (fork
    (finish (stop 272 277 true 139 135))
    (finish (stop 275 280 true 140 783894882262787063265567509067715703616391)))) (fork
    (finish (stop 278 278 true 142 3046798552629538470145759429881572492312647))
    (finish (stop 141 143 false 139 0)))) (fork (fork
    (finish (stop 274 274 true 140 889104776018056137081123158622474019536935))
    (finish (stop 141 142 false 139 0))) (fork
    (finish (stop 278 277 true 142 3217299633254025688475505826960896799277159))
    (finish (stop 141 142 false 139 0))))) (fork (fork (fork
    (finish (stop 272 272 true 139 690799076314409438925260848875220185907223))
    (finish (stop 141 141 false 139 0))) (fork
    (finish (stop 272 272 true 139 527507819589663410843872523371957706555479))
    (finish (stop 141 141 false 139 0)))) (fork (fork
    (finish (stop 272 272 true 139 451152448573624892839082521479347066372151))
    (finish (stop 141 141 false 139 0))) (fork
    (finish (stop 284 284 true 145 22587390557365648679695678457583697253105783))
    (finish (stop 141 141 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 278 282 true 142 2880298611694264793578379768248914220515343))
    (finish (stop 142 142 false 139 0)))
    (finish (stop 142 141 false 139 0))) (fork
    (finish (stop 273 276 true 139 638032541393010051765004169150452507607119))
    (finish (stop 142 141 false 139 0)))) (fork (fork
    (finish (stop 275 277 true 140 1115995591427208826632133045651137395425327))
    (finish (stop 142 141 false 139 0))) (fork
    (finish (stop 273 275 true 139 621871840920496600986261049237445132943471))
    (finish (stop 142 141 false 139 0))))) (fork (fork (fork
    (finish (stop 276 277 true 140 977234067799681309213795824236106522558495))
    (finish (stop 143 146 false 139 0))) (fork
    (finish (stop 276 277 true 140 879632002181158848403076235205041037770847))
    (finish (stop 143 146 false 139 0)))) (fork (fork
    (finish (stop 281 283 true 142 2941631209239733590779528692055163793309759))
    (finish (stop 144 147 false 139 0))) (fork
    (finish (stop 280 283 true 141 1453686271486249115915536322948513799340159)) (fork
    (finish (stop 146 150 false 139 0))
    (finish (stop 277 282 true 139 696898287454081973172991196020261297061887))))))))))).

Theorem result : confirms 445546581992395530695971504563591004024893 0 data=true.
Proof. vm_compute;reflexivity. Qed.
