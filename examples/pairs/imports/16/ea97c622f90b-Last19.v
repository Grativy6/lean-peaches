(* The input tree is proposed. The bounds and all equations are checked. *)
From Stdlib Require Import ZArith.
Require Import MixedTail BranchModel AllDigits.
Open Scope Z_scope.

Definition data : plan :=
  bundle 151 151 146 (fork (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 131 128 false 139 0))
    (finish (stop 263 259 true 139 128))) (fork
    (finish (stop 264 262 true 139 583439773150476266294383851366622632607808))
    (finish (stop 133 130 false 139 0)))) (fork (fork
    (finish (stop 267 263 true 140 1038039822019753421550194967712206570913824))
    (finish (stop 134 131 false 139 0))) (fork
    (finish (stop 265 262 true 139 508701785716673207328721378914350995079264))
    (finish (stop 134 131 false 139 0))))) (fork (fork (fork
    (finish (stop 266 263 true 139 597092786337917334595687942987376215719952))
    (finish (stop 135 131 false 139 0))) (fork
    (finish (stop 266 263 true 139 496883264260150560303138741029107834814544))
    (finish (stop 135 131 false 139 0)))) (fork (fork
    (finish (stop 268 265 true 140 881110138003350911168837495153360971497520))
    (finish (stop 135 131 false 139 0))) (fork
    (finish (stop 270 266 true 141 1731718232908588399219079838133232913612912))
    (finish (stop 135 131 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 270 272 true 141 1490371026752249788397530633643614823464968))
    (finish (stop 136 139 false 139 0)))
    (finish (stop 267 267 true 139 136))) (fork
    (finish (stop 269 268 true 140 969357915921094443688390823420580016947272))
    (finish (stop 136 137 false 139 0)))) (fork (fork
    (finish (stop 271 268 true 141 1808882426086067032929119462658369491304488))
    (finish (stop 136 136 false 139 0))) (fork
    (finish (stop 267 265 true 139 689956809629843932812961346087653535121512))
    (finish (stop 136 136 false 139 0))))) (fork (fork (fork
    (finish (stop 267 264 true 139 481874900712431975347307560895013319606296))
    (finish (stop 136 135 false 139 0))) (fork
    (finish (stop 271 267 true 141 1679069040831610130146919192157965573423192))
    (finish (stop 136 135 false 139 0)))) (fork (fork
    (finish (stop 271 267 true 141 1490847761321552696825400267169066809032760))
    (finish (stop 136 135 false 139 0))) (fork
    (finish (stop 269 266 true 140 876567377188337481881652988744234912710776))
    (finish (stop 136 135 false 139 0))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 269 272 true 140 1071438070461196351674120059740681251654660))
    (finish (stop 137 139 false 139 0)))
    (finish (stop 268 270 true 139 132))) (fork
    (finish (stop 272 272 true 141 1467210272380047978588521170448415660703812))
    (finish (stop 137 137 false 139 0)))) (fork (fork
    (finish (stop 268 268 true 139 447570593274547325213281149847317650604068))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 268 268 true 139 605508893715775389080813956941000543830116))
    (finish (stop 137 136 false 139 0))))) (fork (fork (fork
    (finish (stop 268 267 true 139 499325301846148457043383564445351503986708))
    (finish (stop 137 135 false 139 0))) (fork
    (finish (stop 268 267 true 139 644436056578484547492151703224024561614932))
    (finish (stop 137 135 false 139 0)))) (fork (fork
    (finish (stop 274 271 true 142 3011572288617126657526643188977781522300980))
    (finish (stop 137 135 false 139 0))) (fork
    (finish (stop 268 267 true 139 636668308509075865139973890504838323634292))
    (finish (stop 137 135 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 281 282 true 146 44987679930062792066840475852037413081448460))
    (finish (stop 137 135 false 139 0)))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 270 270 true 140 766320307145205727250221285229151108726860))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 270 269 true 140 1094830006789329377364259959469690471841836))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 268 268 true 139 572661992828044811112036869131158891266156))
    (finish (stop 137 134 false 139 0))))) (fork (fork (fork
    (finish (stop 268 267 true 139 682045311547253687751346441841782359588892))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 268 267 true 139 640076806486608015384183792181912038015068))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 274 271 true 142 3134613089926868575027410039098679385653308))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 272 270 true 141 1655133432703444686285854090548120580522108))
    (finish (stop 137 134 false 139 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 133 131 false 139 0))
    (finish (stop 265 262 true 139 130))) (fork
    (finish (stop 268 266 true 140 783177926894660706206109230222500400463938))
    (finish (stop 135 133 false 139 0)))) (fork (fork
    (finish (stop 271 268 true 141 1821769424029979519013342008933378217213986))
    (finish (stop 136 134 false 139 0))) (fork
    (finish (stop 269 266 true 140 864518927195322363057085557345429108031586))
    (finish (stop 136 134 false 139 0))))) (fork (fork (fork
    (finish (stop 268 266 true 139 695839456467808593717549340063827551584274))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 270 268 true 140 833115588454544975744496260095325266509906))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 270 268 true 140 962166301941864355007258850724323027583026))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 274 274 true 142 2820579271759726364993945660088962219245682))
    (finish (stop 137 134 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 275 279 true 142 3145987769514495601931641688788866842419210))
    (finish (stop 139 143 false 139 0)))
    (finish (stop 270 273 true 139 138))) (fork
    (finish (stop 276 277 true 142 2863369741954124448591361640545844983758922))
    (finish (stop 139 141 false 139 0)))) (fork (fork
    (finish (stop 274 275 true 141 1533123652677853686397204077803790655291434))
    (finish (stop 139 140 false 139 0))) (fork
    (finish (stop 272 272 true 140 1003366298775123356909702770913645921566826))
    (finish (stop 139 140 false 139 0))))) (fork (fork (fork
    (finish (stop 274 276 true 140 800340018546025481551442275201231041331226))
    (finish (stop 141 142 false 139 0))) (fork (fork
    (finish (stop 275 279 true 140 739431534466438226634146219731693462356058))
    (finish (stop 278 282 true 141 1489538107566429793199227063268127798431066)))
    (finish (stop 142 145 false 139 0)))) (fork (fork
    (finish (stop 275 275 true 141 1440837607021389737125285637236784342499386))
    (finish (stop 140 141 false 139 0))) (fork
    (finish (stop 275 275 true 141 1504048061790548008508115764848415494635642))
    (finish (stop 140 141 false 139 0))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 268 271 true 139 653661044565198406605089972672249088120838))
    (finish (stop 138 141 false 139 0)))
    (finish (stop 269 269 true 139 134))) (fork
    (finish (stop 275 274 true 142 2858085252699467641917302163596790294642758))
    (finish (stop 138 139 false 139 0)))) (fork (fork
    (finish (stop 271 270 true 140 968595494543093547555577812464193121550374))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 277 274 true 143 5957483517735393176867707875753766567280742))
    (finish (stop 138 138 false 139 0))))) (fork (fork (fork
    (finish (stop 269 266 true 139 614321512492402215842882503231615207997462))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 271 269 true 140 1130974687017435909753078507366032963797078))
    (finish (stop 138 137 false 139 0)))) (fork (fork
    (finish (stop 275 272 true 142 3131814160400780489981672618115797924970550))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 269 266 true 139 497492820438412033583453676065245125148790))
    (finish (stop 138 137 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 270 274 true 140 913223600813493351123384083506440077574158))
    (finish (stop 138 137 false 139 0)))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 269 265 true 139 669140206779754614560065006477340231860302))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 271 270 true 140 1056099999916825342177559230805936783228974))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 273 271 true 141 1668566610828847046097419964699313742807150))
    (finish (stop 138 136 false 139 0))))) (fork (fork (fork
    (finish (stop 269 265 true 139 575180380051971403216349254305966184202270))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 273 270 true 141 1466186668855082173511602874786179046178910))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 273 270 true 141 1436438618321721416593053202947342463926334))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 271 269 true 140 871122859317602466466238995025326621327486))
    (finish (stop 138 136 false 139 0))))))))) (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 133 132 false 139 0))
    (finish (stop 265 264 true 139 129))) (fork
    (finish (stop 270 267 true 141 1511574051929942475668939362988647499432001))
    (finish (stop 135 133 false 139 0)))) (fork (fork
    (finish (stop 269 267 true 140 1133816590006442740364263662026117418582049))
    (finish (stop 136 133 false 139 0))) (fork
    (finish (stop 271 268 true 141 1404097508715656120168158867426326289055841))
    (finish (stop 136 133 false 139 0))))) (fork (fork (fork
    (finish (stop 268 265 true 139 469582264178241245686635365089323599790097))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 270 267 true 140 1119683560915103193588126775426305423835217))
    (finish (stop 137 136 false 139 0)))) (fork (fork
    (finish (stop 274 273 true 142 3229313691866228181281880280358436705665073))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 270 267 true 140 813381195180705720947297616326748452946033))
    (finish (stop 137 136 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 268 271 true 139 627931662173779479504812188019559939031049))
    (finish (stop 138 141 false 139 0)))
    (finish (stop 269 271 true 139 137))) (fork
    (finish (stop 271 271 true 140 1114556354893528924418357965359514868777033))
    (finish (stop 138 139 false 139 0)))) (fork (fork
    (finish (stop 269 269 true 139 652793404666324877466970326418819408461865))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 269 269 true 139 533504182223467237854921560454418952880233))
    (finish (stop 138 138 false 139 0))))) (fork (fork (fork
    (finish (stop 275 273 true 142 3120550787629723685424955840651179933564953))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 273 272 true 141 1682039995110734133675748020883357524033625))
    (finish (stop 138 137 false 139 0)))) (fork (fork
    (finish (stop 269 268 true 139 599193984359854232609232814769392582656057))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 269 268 true 139 647897626617466834434265252550086674612345))
    (finish (stop 138 137 false 139 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 141 147 false 139 0)) (fork (fork (fork (fork (fork (fork
    (finish (stop 275 291 true 140 892900930800542528127894969900959786860677))
    (finish (stop 276 291 true 140 891093163984791061391943009127182008049797)))
    (finish (stop 147 161 false 139 0)))
    (finish (stop 146 158 false 139 0)))
    (finish (stop 145 156 false 139 0)))
    (finish (stop 144 152 false 139 0)))
    (finish (stop 143 150 false 139 0)))) (fork
    (finish (stop 273 277 true 139 628411166700064713909945948733919744491589))
    (finish (stop 142 146 false 139 0)))) (fork (fork
    (finish (stop 283 287 true 143 5718668218642302004285586709086942741397541)) (fork
    (finish (stop 145 151 false 139 0))
    (finish (stop 286 292 true 144 11272708896482792436535908829936922721279909)))) (fork
    (finish (stop 276 278 true 140 1127831411757863629314138627896012666044517))
    (finish (stop 143 147 false 139 0))))) (fork (fork (fork
    (finish (stop 276 275 true 141 1408614956204233854543735140970779528658965))
    (finish (stop 141 143 false 139 0))) (fork
    (finish (stop 274 274 true 140 870557529086218797700313695287672435638357))
    (finish (stop 141 143 false 139 0)))) (fork (fork
    (finish (stop 272 272 true 139 631353715469180957739932051873814846373941))
    (finish (stop 141 143 false 139 0))) (fork
    (finish (stop 278 280 true 142 2896058154272377027920915440199921305649269))
    (finish (stop 141 143 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 272 276 true 140 923036854381391569603492115419856711319565))
    (finish (stop 140 139 false 139 0)))
    (finish (stop 140 138 false 139 0))) (fork
    (finish (stop 275 276 true 141 1400349418891479435283133563011240510357581))
    (finish (stop 140 138 false 139 0)))) (fork (fork
    (finish (stop 275 275 true 141 1736836463637221107710235222452299521589293))
    (finish (stop 140 138 false 139 0))) (fork
    (finish (stop 273 274 true 140 879828638075995772975822479366632738127981))
    (finish (stop 140 138 false 139 0))))) (fork (fork (fork
    (finish (stop 275 274 true 141 1614892270206878849815852191704830284136477))
    (finish (stop 140 138 false 139 0))) (fork
    (finish (stop 273 273 true 140 760272262740629610244449108605440255590493))
    (finish (stop 140 138 false 139 0)))) (fork (fork
    (finish (stop 271 271 true 139 652619438150378461133813939292725059780669))
    (finish (stop 140 138 false 139 0))) (fork
    (finish (stop 275 274 true 141 1611577289737564562962542140796854249455741))
    (finish (stop 140 138 false 139 0)))))))) (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 271 275 true 140 1112033304241308207722572912880342052613635))
    (finish (stop 139 143 false 139 0)))
    (finish (stop 270 271 true 139 131))) (fork
    (finish (stop 274 273 true 141 1654129647609688975092359990545233660084291))
    (finish (stop 139 141 false 139 0)))) (fork (fork
    (finish (stop 270 269 true 139 662805588789613191937558381420357743542307))
    (finish (stop 139 140 false 139 0))) (fork
    (finish (stop 274 272 true 141 1767065580406038306326686914264592593977443))
    (finish (stop 139 140 false 139 0))))) (fork (fork (fork
    (finish (stop 272 270 true 140 738058307969536015801217957097794099478547))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 270 268 true 139 636910771915349830161517344424237536903251))
    (finish (stop 139 139 false 139 0)))) (fork (fork
    (finish (stop 276 276 true 142 2794191127066912940839052486899161679003699))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 274 271 true 141 1759089695797791386873915033118525769121907))
    (finish (stop 139 139 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 277 280 true 143 5920646979852592309522955112055350659252235))
    (finish (stop 139 143 false 139 0)))
    (finish (stop 270 271 true 139 139))) (fork
    (finish (stop 278 277 true 143 5611957079406852259367857399468950944743499))
    (finish (stop 139 141 false 139 0)))) (fork (fork
    (finish (stop 276 275 true 142 3227047034315337024939810250255802327629867))
    (finish (stop 139 140 false 139 0))) (fork
    (finish (stop 272 271 true 140 822443207041969384910819320960209702092907))
    (finish (stop 139 140 false 139 0))))) (fork (fork (fork
    (finish (stop 276 274 true 142 3108102356999481732132329167217804577865755))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 274 271 true 141 1614665332934885269326829193312645748359259))
    (finish (stop 139 139 false 139 0)))) (fork (fork
    (finish (stop 274 271 true 141 1406436419435845739166782654742948051157051))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 270 268 true 139 653342144488201849849679246268994965995643))
    (finish (stop 139 139 false 139 0))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 269 272 true 139 643084558354733900465681321126689034772487))
    (finish (stop 139 142 false 139 0)))
    (finish (stop 270 270 true 139 135))) (fork
    (finish (stop 272 272 true 140 969072873908596109311826181303994658324551))
    (finish (stop 139 140 false 139 0)))) (fork (fork
    (finish (stop 270 268 true 139 620655628780235316946882784158953691414567))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 274 272 true 141 1768538056083704910291620434922851627171943))
    (finish (stop 139 139 false 139 0))))) (fork (fork (fork
    (finish (stop 274 271 true 141 1500199201633591008465139749996148463501335))
    (finish (stop 139 138 false 139 0))) (fork
    (finish (stop 274 271 true 141 1457199892340261964114069270722470029033559))
    (finish (stop 139 138 false 139 0)))) (fork (fork
    (finish (stop 270 267 true 139 459198432123898256647842746212644103913527))
    (finish (stop 139 138 false 139 0))) (fork
    (finish (stop 270 267 true 139 503617903042988925925794418999016952954999))
    (finish (stop 139 138 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 271 275 true 140 1116455620545148992508538156165534909988879))
    (finish (stop 139 138 false 139 0)))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 274 273 true 141 1610938999274877248780754428645438828576847))
    (finish (stop 139 137 false 139 0)))) (fork (fork
    (finish (stop 270 266 true 139 468643577034066113575141291635767196516399))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 270 266 true 139 626130188958493052099592508130935751835759))
    (finish (stop 139 137 false 139 0))))) (fork (fork (fork
    (finish (stop 272 270 true 140 1053027915702402283095662510932061449093151))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 272 270 true 140 959405951562474703347632697789372824551519))
    (finish (stop 139 137 false 139 0)))) (fork (fork
    (finish (stop 272 270 true 140 858323256102249909802471046059692077875263))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 270 266 true 139 127))
    (finish (stop 139 137 false 139 0)))))))))).

Theorem result : confirms 445546581992395530695971504563591004024898 0 data=true.
Proof. vm_compute;reflexivity. Qed.
