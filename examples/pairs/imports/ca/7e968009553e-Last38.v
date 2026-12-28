(* The input tree is proposed. The bounds and all equations are checked. *)
From Stdlib Require Import ZArith.
Require Import MixedTail BranchModel AllDigits.
Open Scope Z_scope.

Definition data : plan :=
  bundle 152 152 147 (fork (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 131 128 false 139 0))
    (finish (stop 263 259 true 139 128))) (fork
    (finish (stop 268 265 true 141 1746634857115254874762315074462147680403520))
    (finish (stop 133 130 false 139 0)))) (fork (fork
    (finish (stop 267 263 true 140 1085371137036296500548658143884176791699488))
    (finish (stop 134 131 false 139 0))) (fork
    (finish (stop 265 262 true 139 604036770140739504508878996007023835873376))
    (finish (stop 134 131 false 139 0))))) (fork (fork (fork
    (finish (stop 268 265 true 140 918243821252597833343575980082457593511952))
    (finish (stop 135 131 false 139 0))) (fork
    (finish (stop 270 266 true 141 1397387240983918601834553922355537524031568))
    (finish (stop 135 131 false 139 0)))) (fork (fork
    (finish (stop 268 265 true 140 722897866610303064454398154134185438085168))
    (finish (stop 135 131 false 139 0))) (fork
    (finish (stop 268 265 true 140 1052376388822833594895402125765154407710832))
    (finish (stop 135 131 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 266 269 true 139 611734225768368034927051672792876959182856))
    (finish (stop 136 139 false 139 0)))
    (finish (stop 267 267 true 139 136))) (fork
    (finish (stop 267 266 true 139 613311708477733142368003187395471207301192))
    (finish (stop 136 137 false 139 0)))) (fork (fork
    (finish (stop 269 267 true 140 1109281384976781460827572295731720038121512))
    (finish (stop 136 136 false 139 0))) (fork
    (finish (stop 273 271 true 142 3106072563767780195599687498498770611470440))
    (finish (stop 136 136 false 139 0))))) (fork (fork (fork
    (finish (stop 269 266 true 140 961798883727136379250524738359936912719896))
    (finish (stop 136 135 false 139 0))) (fork
    (finish (stop 267 264 true 139 554599891714023876808972326308841141567576))
    (finish (stop 136 135 false 139 0)))) (fork (fork
    (finish (stop 269 266 true 140 950969107556991335879804357501954216165432))
    (finish (stop 136 135 false 139 0))) (fork
    (finish (stop 271 267 true 141 1769468307988880010009547958645194699571320))
    (finish (stop 136 135 false 139 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 135 135 false 139 0))
    (finish (stop 267 266 true 139 132))) (fork
    (finish (stop 269 270 true 139 554586935210907922612961019241050180419652)) (fork
    (finish (stop 139 140 false 139 0))
    (finish (stop 276 280 true 142 3053775847276389520994784581272969002386884))))) (fork (fork
    (finish (stop 274 272 true 142 2925495250668177521518669152079462013075492))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 268 268 true 139 636976295438573824292441258991414384001124))
    (finish (stop 137 136 false 139 0))))) (fork (fork (fork
    (finish (stop 268 267 true 139 509684965675176354857335765552374285860884))
    (finish (stop 137 135 false 139 0))) (fork
    (finish (stop 272 270 true 141 1473686534196737970091437886273082181550164))
    (finish (stop 137 135 false 139 0)))) (fork (fork
    (finish (stop 270 268 true 140 1086017584087732545506619888548303165456436))
    (finish (stop 137 135 false 139 0))) (fork
    (finish (stop 268 267 true 139 515315109405896185607347921129483985223796))
    (finish (stop 137 135 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 269 272 true 140 707634630766818704623801301423756398460940))
    (finish (stop 137 135 false 139 0)))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 268 269 true 139 579467423650683031887523525059823664103500))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 268 268 true 139 689565384827798387928295832604152642404396))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 276 275 true 143 5667661688220409221348752103201089158905964))
    (finish (stop 137 134 false 139 0))))) (fork (fork (fork
    (finish (stop 270 268 true 140 984541831277724602472604870461445455740956))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 270 268 true 140 1017099852298053641483988490686820656349276))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 268 267 true 139 653396400583404445950480277596274453119036))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 276 274 true 143 5618742442598535908707241517913356707561596))
    (finish (stop 137 134 false 139 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 134 134 false 139 0))
    (finish (stop 266 266 true 139 130))) (fork
    (finish (stop 267 266 true 139 635418434639816960437351001448466828230722))
    (finish (stop 136 135 false 139 0)))) (fork (fork
    (finish (stop 268 267 true 139 648776085551260410074252292787592629321762))
    (finish (stop 137 135 false 139 0))) (fork
    (finish (stop 272 270 true 141 1673271881600200684939329737883313713971298))
    (finish (stop 137 135 false 139 0))))) (fork (fork (fork (fork
    (finish (stop 275 280 true 142 3210427177813415591326655460291040776814610))
    (finish (stop 139 140 false 139 0)))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 272 271 true 140 1025217363542717097922231574068691197755474))
    (finish (stop 139 139 false 139 0)))) (fork (fork
    (finish (stop 274 278 true 140 701357965345092630485940716365458339528754)) (fork
    (finish (stop 142 145 false 139 0))
    (finish (stop 275 280 true 140 842201164581380931441234717260125977283506)))) (fork
    (finish (stop 273 272 true 140 1013996259672539933981177600706619738423410))
    (finish (stop 140 141 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 272 275 true 141 1675953855584152400074790489107025128218634))
    (finish (stop 138 142 false 139 0)))
    (finish (stop 269 270 true 139 138))) (fork
    (finish (stop 271 271 true 140 877948135939512267121033646005324594806858))
    (finish (stop 138 140 false 139 0)))) (fork (fork
    (finish (stop 273 271 true 141 1522915616450809828326762772931608303370282))
    (finish (stop 138 139 false 139 0))) (fork
    (finish (stop 269 268 true 139 465012220517160512099386529179940962697322))
    (finish (stop 138 139 false 139 0))))) (fork (fork (fork
    (finish (stop 271 269 true 140 1092300390026347539811963749381927855980570))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 269 267 true 139 500686490396354950321995607909211408695386))
    (finish (stop 138 138 false 139 0)))) (fork (fork
    (finish (stop 271 269 true 140 934770084826730445453368444006587302936634))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 269 267 true 139 468228536883211325725603459826113058963578))
    (finish (stop 138 138 false 139 0))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 272 275 true 141 1436914272964673048732091742612495317744646))
    (finish (stop 138 141 false 139 0)))
    (finish (stop 269 269 true 139 134))) (fork
    (finish (stop 269 268 true 139 693468367675661648772822891912776575352902))
    (finish (stop 138 139 false 139 0)))) (fork (fork
    (finish (stop 269 267 true 139 583419673973701186906407429347597527023654))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 271 270 true 140 917390513164352930404066883508645612486758))
    (finish (stop 138 138 false 139 0))))) (fork (fork (fork
    (finish (stop 271 269 true 140 996018388549562403365613759239781177360406))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 271 269 true 140 1069523083971150493612072532076985340395606))
    (finish (stop 138 137 false 139 0)))) (fork (fork
    (finish (stop 269 266 true 139 496410824213756836191881002068755613745206))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 273 270 true 141 1830719134034648933432955387982912977633398))
    (finish (stop 138 137 false 139 0)))))) (fork (fork (fork (fork
    (finish (stop 269 265 true 139 457084138532103600984800326415639938596878))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 269 265 true 139 448951049680300264175226164846622127685710))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 271 270 true 140 1113873814163142878810664039084519422165038))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 269 265 true 139 627143060691281157994745209110869374402670))
    (finish (stop 138 136 false 139 0))))) (fork (fork (fork
    (finish (stop 271 269 true 140 981861015219429952482079929551490889285662))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 269 265 true 139 454000606410658044106217782613197239353438))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 271 269 true 140 763105377429112587419420006199635321290814))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 275 272 true 142 3136042293543368879278460382091175836778622))
    (finish (stop 138 136 false 139 0))))))))) (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 132 129 false 139 0))
    (finish (stop 264 260 true 139 129))) (fork
    (finish (stop 271 267 true 142 2941962693040150553903465251436782694694977))
    (finish (stop 134 131 false 139 0)))) (fork (fork
    (finish (stop 266 263 true 139 541695940455873905742302463492032263356449))
    (finish (stop 135 132 false 139 0))) (fork
    (finish (stop 266 263 true 139 460127085986478797561010645337848642797665))
    (finish (stop 135 132 false 139 0))))) (fork (fork (fork
    (finish (stop 267 264 true 139 527802357181934771622414162874327815421969))
    (finish (stop 136 132 false 139 0))) (fork
    (finish (stop 273 273 true 142 3151986390050908658729323439824380666839121))
    (finish (stop 136 132 false 139 0)))) (fork (fork
    (finish (stop 271 267 true 141 1657472203500143827391435408551461911527473))
    (finish (stop 136 132 false 139 0))) (fork
    (finish (stop 267 264 true 139 630341183249139665584951768897903883452529))
    (finish (stop 136 132 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 267 270 true 139 490724682613209565318202486216708928139273))
    (finish (stop 137 140 false 139 0)))
    (finish (stop 268 268 true 139 137))) (fork
    (finish (stop 272 270 true 141 1456701978614524405371011113061758881759305))
    (finish (stop 137 138 false 139 0)))) (fork (fork
    (finish (stop 280 276 true 145 22490359843800533718034726398474615202512937))
    (finish (stop 137 137 false 139 0))) (fork
    (finish (stop 272 269 true 141 1695971179802820051813214670129201705648233))
    (finish (stop 137 137 false 139 0))))) (fork (fork (fork
    (finish (stop 272 268 true 141 1683848378999710957779382873568613169627161))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 280 275 true 145 22442789406480827687611742011214116480352345))
    (finish (stop 137 136 false 139 0)))) (fork (fork
    (finish (stop 270 267 true 140 857681724218171364824489106359669433040953))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 270 267 true 140 963679663120097728528276888246767574843513))
    (finish (stop 137 136 false 139 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 136 136 false 139 0))
    (finish (stop 268 267 true 139 133))) (fork (fork (fork
    (finish (stop 272 276 true 140 1083699783905788856831935098768696811716677))
    (finish (stop 271 276 true 139 533878260240347414121708469706680941563461)))
    (finish (stop 140 142 false 139 0)))
    (finish (stop 139 140 false 139 0)))) (fork (fork
    (finish (stop 269 269 true 139 534686973940195258704369190100619197677605))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 275 273 true 142 2881269908036836146349898923407153393827941))
    (finish (stop 138 137 false 139 0))))) (fork (fork (fork (fork
    (finish (stop 276 273 true 143 6015306359560165333207786785444224242286613))
    (finish (stop 138 137 false 139 0)))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 269 268 true 139 605835749248812036033252305709497231343701))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 275 272 true 142 3029986362065548467858449898060342982869045))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 271 269 true 140 789327485368981883311230323763915337498741))
    (finish (stop 138 136 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 268 265 true 139 482881646921108370314717834516143926640653))
    (finish (stop 138 136 false 139 0)))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 271 271 true 140 837775135675277693951103175013255908163661))
    (finish (stop 138 135 false 139 0)))) (fork (fork
    (finish (stop 269 269 true 139 551573398482295157462141172719126755409965))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 279 277 true 144 11425230696540715421195876586200715474501741))
    (finish (stop 138 135 false 139 0))))) (fork (fork (fork
    (finish (stop 269 268 true 139 601264445636949663753068832959569525211165))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 269 268 true 139 533465510554231134559165201976308331970653))
    (finish (stop 138 135 false 139 0)))) (fork (fork
    (finish (stop 269 268 true 139 603877710850236792765970908637341251797053))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 269 268 true 139 479117572624681356556431447263929641730173))
    (finish (stop 138 135 false 139 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 135 135 false 139 0))
    (finish (stop 267 267 true 139 131))) (fork
    (finish (stop 270 268 true 140 799470599579619712854862089498855796113475))
    (finish (stop 137 136 false 139 0)))) (fork (fork
    (finish (stop 273 271 true 141 1562917961757697696151977588643329243873315))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 269 268 true 139 631479007930346965765411783055156208205923))
    (finish (stop 138 136 false 139 0))))) (fork (fork (fork
    (finish (stop 270 268 true 139 600681477830629940800241342254759864696851))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 272 270 true 140 1074527224338749549340154004365456640573523))
    (finish (stop 139 139 false 139 0)))) (fork (fork
    (finish (stop 272 270 true 140 1019599709801028834575844888520710667894835))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 270 268 true 139 677066205756971028349266394680878555988083))
    (finish (stop 139 139 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 276 282 true 141 1780358593240343215962388655240344918383627))
    (finish (stop 142 147 false 139 0)))
    (finish (stop 273 277 true 139 139))) (fork
    (finish (stop 273 276 true 139 560849728401505756811039962985775205711947))
    (finish (stop 142 145 false 139 0)))) (fork (fork
    (finish (stop 285 289 true 144 11291399913538105454388265858724453066735659)) (fork (fork (fork (fork (fork (fork
    (finish (stop 150 159 false 139 0))
    (finish (stop 278 293 true 140 891093163984791061391943009127182008049835)))
    (finish (stop 149 158 false 139 0)))
    (finish (stop 148 156 false 139 0)))
    (finish (stop 147 155 false 139 0)))
    (finish (stop 146 151 false 139 0)))
    (finish (stop 145 150 false 139 0)))) (fork
    (finish (stop 276 279 true 140 1072932988046693913961929186970827533320299))
    (finish (stop 143 147 false 139 0))))) (fork (fork (fork
    (finish (stop 274 273 true 140 860759783747407222052350995941272806490139))
    (finish (stop 141 142 false 139 0))) (fork
    (finish (stop 276 276 true 141 1487077254573590982024865292621786973732955))
    (finish (stop 141 142 false 139 0)))) (fork (fork
    (finish (stop 274 273 true 140 709394348616394025388822464712898697494587))
    (finish (stop 141 142 false 139 0))) (fork
    (finish (stop 274 273 true 140 1020847100762815390390123822295304634368123))
    (finish (stop 141 142 false 139 0))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 140 144 false 139 0)) (fork
    (finish (stop 142 146 false 139 0))
    (finish (stop 276 282 true 141 1837701939104053808193824834678207785617159))))
    (finish (stop 272 275 true 139 135))) (fork
    (finish (stop 274 275 true 140 943970208844057811159216803465501182263367))
    (finish (stop 141 143 false 139 0)))) (fork (fork
    (finish (stop 274 274 true 140 983024505126935863066769712370045394354215))
    (finish (stop 141 142 false 139 0))) (fork
    (finish (stop 274 274 true 140 925667919643471825832055159107046577537127))
    (finish (stop 141 142 false 139 0))))) (fork (fork (fork
    (finish (stop 272 272 true 139 679944865085732868584676848974372611817495))
    (finish (stop 141 141 false 139 0))) (fork
    (finish (stop 274 273 true 140 935429481251129489695437720994595217604695))
    (finish (stop 141 141 false 139 0)))) (fork (fork
    (finish (stop 288 288 true 147 89310437545882249668386962288769768359985207))
    (finish (stop 141 141 false 139 0))) (fork
    (finish (stop 272 272 true 139 456999218774820356431312097780864707985527))
    (finish (stop 141 141 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 274 279 true 140 1079198024433883246692291684063515289813007))
    (finish (stop 142 142 false 139 0)))
    (finish (stop 142 141 false 139 0))) (fork
    (finish (stop 273 276 true 139 458038311150266490146581545889404481962063))
    (finish (stop 142 141 false 139 0)))) (fork (fork
    (finish (stop 273 275 true 139 487780752075218500550656328962102230253615))
    (finish (stop 142 141 false 139 0))) (fork
    (finish (stop 277 278 true 141 1717687899106079665951611928660208806527087))
    (finish (stop 142 141 false 139 0))))) (fork (fork (fork
    (finish (stop 274 275 true 139 479149942363666210197048356674411973050399))
    (finish (stop 143 146 false 139 0))) (fork
    (finish (stop 274 275 true 139 515595962117107585081175806898357774843999))
    (finish (stop 143 146 false 139 0)))) (fork (fork
    (finish (stop 277 279 true 140 1045406607120373009656211724326812050784319))
    (finish (stop 144 147 false 139 0))) (fork
    (finish (stop 278 280 true 140 724120876807757050250061164614802753978495)) (fork
    (finish (stop 146 150 false 139 0))
    (finish (stop 277 282 true 139 696898287454081973172991196020261297061887))))))))))).

Theorem result : confirms 445546581992395530695971504563591004024917 0 data=true.
Proof. vm_compute;reflexivity. Qed.
