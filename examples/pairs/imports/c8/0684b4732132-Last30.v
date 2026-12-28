(* The input tree is proposed. The bounds and all equations are checked. *)
From Stdlib Require Import ZArith.
Require Import MixedTail BranchModel AllDigits.
Open Scope Z_scope.

Definition data : plan :=
  bundle 152 152 148 (fork (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 131 128 false 139 0))
    (finish (stop 263 259 true 139 128))) (fork
    (finish (stop 266 263 true 140 1036682324378936612262969891571481568084032))
    (finish (stop 133 130 false 139 0)))) (fork (fork
    (finish (stop 271 266 true 142 2853900777374840956936982134907963359363104))
    (finish (stop 134 131 false 139 0))) (fork
    (finish (stop 267 263 true 140 853772619906048166835524430455958291873888))
    (finish (stop 134 131 false 139 0))))) (fork (fork (fork (fork
    (finish (stop 271 267 true 142 2970840739317299206080929990043235258466320))
    (finish (stop 135 132 false 139 0)))
    (finish (stop 135 131 false 139 0))) (fork
    (finish (stop 268 265 true 140 1013622390281624035821760644891492699078736))
    (finish (stop 135 131 false 139 0)))) (fork (fork
    (finish (stop 270 266 true 141 1642844329827934064614634150263150537080880))
    (finish (stop 135 131 false 139 0))) (fork
    (finish (stop 266 263 true 139 559998437712201917590882299267868048490608))
    (finish (stop 135 131 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 268 271 true 140 774549511260542869058424135858142026991624))
    (finish (stop 136 139 false 139 0)))
    (finish (stop 267 267 true 139 136))) (fork
    (finish (stop 271 269 true 141 1601654086095418222700811834223256628363336))
    (finish (stop 136 137 false 139 0)))) (fork (fork
    (finish (stop 269 267 true 140 767094287380781173595364223497689838387240))
    (finish (stop 136 136 false 139 0))) (fork
    (finish (stop 267 265 true 139 682011577746101373715094494726666261102696))
    (finish (stop 136 136 false 139 0))))) (fork (fork (fork
    (finish (stop 269 266 true 140 979888395222867398616637577794086869401624))
    (finish (stop 136 135 false 139 0))) (fork
    (finish (stop 269 266 true 140 1031080949961158155915261481810632617492568))
    (finish (stop 136 135 false 139 0)))) (fork (fork
    (finish (stop 269 266 true 140 1003751861445876094927902655180909297270840))
    (finish (stop 136 135 false 139 0))) (fork
    (finish (stop 267 264 true 139 634286331940629295895730268252815946154104))
    (finish (stop 136 135 false 139 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 135 135 false 139 0))
    (finish (stop 267 266 true 139 132))) (fork (fork
    (finish (stop 269 272 true 139 581399508917003655246836318473648357769284))
    (finish (stop 270 273 true 139 532555946151388840163487957576135732518724)))
    (finish (stop 138 139 false 139 0)))) (fork (fork
    (finish (stop 286 284 true 148 178443572546084932400912375131888565130100772))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 274 272 true 142 2857865667591142635191798018049292197953636))
    (finish (stop 137 136 false 139 0))))) (fork (fork (fork
    (finish (stop 268 267 true 139 612418392435267728709410557699173864439828))
    (finish (stop 137 135 false 139 0))) (fork
    (finish (stop 272 270 true 141 1789542331013158008587165025386933944057940))
    (finish (stop 137 135 false 139 0)))) (fork (fork
    (finish (stop 268 267 true 139 540343734361117040545020946050936769347636))
    (finish (stop 137 135 false 139 0))) (fork
    (finish (stop 270 268 true 140 715869029409924292511074330384582374850676))
    (finish (stop 137 135 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 273 275 true 142 3034178520640490609199578178403107354198028))
    (finish (stop 137 135 false 139 0)))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 272 272 true 141 1641467506978758877738987863397183040520268))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 268 268 true 139 579812462290859429992965500671199224528940))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 270 269 true 140 1014536424699327029169028885300741163450476))
    (finish (stop 137 134 false 139 0))))) (fork (fork (fork
    (finish (stop 268 267 true 139 568620400537837643843954583524568807243804))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 268 267 true 139 539831275411843251635739824194762297049180))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 272 270 true 141 1776662321075382920801627791989735654686780))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 270 268 true 140 1110681645629943144744454718657291442192508))
    (finish (stop 137 134 false 139 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 134 134 false 139 0))
    (finish (stop 266 266 true 139 130))) (fork
    (finish (stop 267 266 true 139 449808443965400027645918985699736533598274))
    (finish (stop 136 135 false 139 0)))) (fork (fork
    (finish (stop 268 267 true 139 547605588847907526726264534580326503022626))
    (finish (stop 137 135 false 139 0))) (fork
    (finish (stop 270 269 true 140 774766012374218956678463149615170092793954))
    (finish (stop 137 135 false 139 0))))) (fork (fork (fork
    (finish (stop 271 271 true 139 539941689246047752494865239814022366232594))
    (finish (stop 140 141 false 139 0))) (fork (fork (fork
    (finish (stop 274 283 true 140 873130343186492505034558197985865937977426))
    (finish (stop 275 283 true 140 813155361187314641435995235001142472343122)))
    (finish (stop 142 146 false 139 0)))
    (finish (stop 141 142 false 139 0)))) (fork (fork
    (finish (stop 270 270 true 139 600492155055374836463440156067138052816946))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 272 271 true 140 737274917054044577728317239283337043902578))
    (finish (stop 139 139 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 274 278 true 142 3094266661546650944887599582610773868474378))
    (finish (stop 138 142 false 139 0)))
    (finish (stop 269 270 true 139 138))) (fork
    (finish (stop 271 271 true 140 826098371871866744896754430068541471326282))
    (finish (stop 138 140 false 139 0)))) (fork (fork
    (finish (stop 271 270 true 140 917953841839536997768233680362699548000298))
    (finish (stop 138 139 false 139 0))) (fork
    (finish (stop 269 268 true 139 685510334292069047824992970251162613710954))
    (finish (stop 138 139 false 139 0))))) (fork (fork (fork
    (finish (stop 271 269 true 140 1040816968957760159677900118306907974795290))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 273 270 true 141 1452303863013751075963009155596858224017498))
    (finish (stop 138 138 false 139 0)))) (fork (fork
    (finish (stop 269 267 true 139 508847122260372743650039094544178087985210))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 269 267 true 139 528118233461296495295157390734104264179834))
    (finish (stop 138 138 false 139 0))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 274 277 true 142 3195775080758470020462168606160693760029190))
    (finish (stop 138 141 false 139 0)))
    (finish (stop 269 269 true 139 134))) (fork
    (finish (stop 269 268 true 139 656375286172664529766188890184398594375750))
    (finish (stop 138 139 false 139 0)))) (fork (fork
    (finish (stop 275 273 true 142 3108791692643994173318743935716149088485414))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 277 274 true 143 5920502904703458417787994575084320895008870))
    (finish (stop 138 138 false 139 0))))) (fork (fork (fork
    (finish (stop 275 272 true 142 3216307370452507348630997728081052631564310))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 269 266 true 139 562449967917115777383934919822823697416278))
    (finish (stop 138 137 false 139 0)))) (fork (fork
    (finish (stop 279 278 true 144 11368532954612720402560132903386852674764854))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 271 269 true 140 806469209602624158408197819613290661150838))
    (finish (stop 138 137 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 270 274 true 140 904835621135851333653944032952154936311822))
    (finish (stop 138 137 false 139 0)))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 269 265 true 139 465815005061143017736521373899098442170446))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 269 265 true 139 550663740782567021045985977264271075049518))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 269 265 true 139 539788855264288056659252816723365689557102))
    (finish (stop 138 136 false 139 0))))) (fork (fork (fork
    (finish (stop 269 265 true 139 600680088535564803550264421637575944437790))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 269 265 true 139 602677797666752279802871743519576528257118))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 279 276 true 144 11228558202873596950382380280564415706693694))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 273 270 true 141 1742245718635204932932477990050653242654846))
    (finish (stop 138 136 false 139 0))))))))) (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 132 129 false 139 0))
    (finish (stop 264 260 true 139 129))) (fork
    (finish (stop 269 266 true 141 1558199697498107529596571529199096166350913))
    (finish (stop 134 131 false 139 0)))) (fork (fork
    (finish (stop 272 267 true 142 2845746642922543390954782757408502649454625))
    (finish (stop 135 132 false 139 0))) (fork
    (finish (stop 272 267 true 142 3149916164943972399659157241069907369525345))
    (finish (stop 135 132 false 139 0))))) (fork (fork (fork
    (finish (stop 269 266 true 140 1139387499221161945762875294032096386875409))
    (finish (stop 136 132 false 139 0))) (fork
    (finish (stop 269 266 true 140 1123162956986563598756138061414972262449233))
    (finish (stop 136 132 false 139 0)))) (fork (fork
    (finish (stop 267 264 true 139 624914788054565067747871869898906004357169))
    (finish (stop 136 132 false 139 0))) (fork
    (finish (stop 267 264 true 139 455361609884013340075894607482599323467889))
    (finish (stop 136 132 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 267 270 true 139 623356657996159043598749306228309813045257))
    (finish (stop 137 140 false 139 0)))
    (finish (stop 268 268 true 139 137))) (fork
    (finish (stop 268 267 true 139 512350983940283219294889270852439567761481))
    (finish (stop 137 138 false 139 0)))) (fork (fork
    (finish (stop 272 269 true 141 1764729626328208039028721891857360029220905))
    (finish (stop 137 137 false 139 0))) (fork
    (finish (stop 270 268 true 140 763686241177354739197395089009415836139625))
    (finish (stop 137 137 false 139 0))))) (fork (fork (fork
    (finish (stop 268 265 true 139 517774061646702143808664024928921868828697))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 268 265 true 139 535411302440152971466949246153989497552985))
    (finish (stop 137 136 false 139 0)))) (fork (fork
    (finish (stop 270 267 true 140 768248808761828157513003279789698353987641))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 268 265 true 139 449172724335638771771654481809934039122041))
    (finish (stop 137 136 false 139 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 136 136 false 139 0))
    (finish (stop 268 267 true 139 133))) (fork
    (finish (stop 270 271 true 139 457042513088528224528967523243342272921669)) (fork (fork (fork (fork (fork (fork
    (finish (stop 145 152 false 139 0))
    (finish (stop 271 284 true 139 621966656586168171927645008933765007614149)))
    (finish (stop 144 149 false 139 0)))
    (finish (stop 143 148 false 139 0)))
    (finish (stop 142 146 false 139 0)))
    (finish (stop 141 145 false 139 0)))
    (finish (stop 140 141 false 139 0))))) (fork (fork
    (finish (stop 275 273 true 142 2971639692268532743212136070161208394645541))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 269 269 true 139 692682048294571132194873665885688611995749))
    (finish (stop 138 137 false 139 0))))) (fork (fork (fork
    (finish (stop 271 269 true 140 757589686495442285782209770737717466890261))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 271 269 true 140 1107946888735754097004215763584144608591957))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 271 269 true 140 730714005586093175330121964133618932514869))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 269 268 true 139 447896665459685252533666827032064908329077))
    (finish (stop 138 136 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 268 265 true 139 618595124862693892337140391742733495091213))
    (finish (stop 138 136 false 139 0)))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 271 271 true 140 910589523247467922937957185488679266680909))
    (finish (stop 138 135 false 139 0)))) (fork (fork
    (finish (stop 271 270 true 140 924133701431155431966054608236012793495597))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 271 270 true 140 920215403039426237514679414158543122595949))
    (finish (stop 138 135 false 139 0))))) (fork (fork (fork
    (finish (stop 273 271 true 141 1467749142517395193150560128753966061191197))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 269 268 true 139 693996120345979960172572777664221299081309))
    (finish (stop 138 135 false 139 0)))) (fork (fork
    (finish (stop 279 276 true 144 11438195626271496591765797461036425367519293))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 271 269 true 140 1067125502664063021421142768906025111126141))
    (finish (stop 138 135 false 139 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 135 135 false 139 0))
    (finish (stop 267 267 true 139 131))) (fork
    (finish (stop 268 267 true 139 575370356023088622337221942763659909398595))
    (finish (stop 137 136 false 139 0)))) (fork (fork
    (finish (stop 271 270 true 140 1071188807217236772664145843739037232267299))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 269 268 true 139 475699931113793374499026055502556427190371))
    (finish (stop 138 136 false 139 0))))) (fork (fork (fork (fork
    (finish (stop 277 281 true 143 5793485728404406666088101277178254447345683))
    (finish (stop 139 140 false 139 0)))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 270 268 true 139 473024265261431318973798891998630283051091))
    (finish (stop 139 139 false 139 0)))) (fork (fork
    (finish (stop 276 276 true 142 3041254028105265089074211330819432069988403))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 272 270 true 140 1087138359368600714803582488005605979062387))
    (finish (stop 139 139 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 273 278 true 140 909560300851351843765020388847270951513099))
    (finish (stop 141 146 false 139 0)))
    (finish (stop 272 275 true 139 139))) (fork
    (finish (stop 274 275 true 140 954207448572803983926279365439325447651403))
    (finish (stop 141 144 false 139 0)))) (fork (fork
    (finish (stop 272 273 true 139 609235536621097576487365591432065217200171))
    (finish (stop 141 143 false 139 0))) (fork
    (finish (stop 278 278 true 142 3075238576180088389862145713792366701183083))
    (finish (stop 141 143 false 139 0))))) (fork (fork (fork
    (finish (stop 277 280 true 140 951364637385760489897084004964289992458267)) (fork (fork (fork (fork (fork (fork
    (finish (stop 150 158 false 139 0))
    (finish (stop 278 292 true 140 891093163984791061391943009127182008049819)))
    (finish (stop 149 157 false 139 0)))
    (finish (stop 148 155 false 139 0)))
    (finish (stop 147 154 false 139 0)))
    (finish (stop 146 150 false 139 0)))
    (finish (stop 145 149 false 139 0)))) (fork
    (finish (stop 274 275 true 139 490969087571816650686224255058805820227675))
    (finish (stop 143 146 false 139 0)))) (fork (fork
    (finish (stop 279 280 true 142 2799572360725008140339637516289291854020667))
    (finish (stop 142 143 false 139 0))) (fork
    (finish (stop 279 280 true 142 2838635504854468662211470975195810419966075))
    (finish (stop 142 143 false 139 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 140 143 false 139 0)) (fork (fork
    (finish (stop 278 283 true 142 3136042293543368879278460382091175836778631))
    (finish (stop 275 282 true 140 867418752058113623928671028693406140187271)))
    (finish (stop 142 146 false 139 0)))) (fork
    (finish (stop 276 277 true 141 1476764524098178255146152367119830624501831))
    (finish (stop 141 143 false 139 0)))) (fork (fork
    (finish (stop 272 273 true 139 572954990314717995194699397599580284518439))
    (finish (stop 141 142 false 139 0))) (fork
    (finish (stop 272 273 true 139 605039425704939889472245836452273697325159))
    (finish (stop 141 142 false 139 0))))) (fork (fork (fork
    (finish (stop 272 272 true 139 599712132953778769208991745808270922612759))
    (finish (stop 141 141 false 139 0))) (fork
    (finish (stop 274 273 true 140 1020108082166447101400338223858016321536087))
    (finish (stop 141 141 false 139 0)))) (fork (fork
    (finish (stop 276 275 true 141 1405112599517826149211769564101636717019191))
    (finish (stop 141 141 false 139 0))) (fork
    (finish (stop 276 275 true 141 1612087713287945970657737202708001901772919))
    (finish (stop 141 141 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 284 288 true 145 22437220643000773279921455956996956797927439))
    (finish (stop 142 142 false 139 0)))
    (finish (stop 142 141 false 139 0))) (fork
    (finish (stop 273 276 true 139 475324792312339519992003437071882585636943))
    (finish (stop 142 141 false 139 0)))) (fork (fork
    (finish (stop 273 275 true 139 589599929070257452211249926017690967736367))
    (finish (stop 142 141 false 139 0))) (fork
    (finish (stop 273 275 true 139 685034262977703706549388266103729081548911))
    (finish (stop 142 141 false 139 0))))) (fork (fork (fork
    (finish (stop 276 277 true 140 772051355485371435969619592067965702373407))
    (finish (stop 143 146 false 139 0))) (fork
    (finish (stop 274 275 true 139 560587058049357436733491094593663368429663))
    (finish (stop 143 146 false 139 0)))) (fork (fork
    (finish (stop 275 278 true 139 603118461830072594677715771026032514039871))
    (finish (stop 144 147 false 139 0))) (fork
    (finish (stop 278 280 true 140 985457734603037790189932863122400740376703)) (fork
    (finish (stop 146 150 false 139 0))
    (finish (stop 277 282 true 139 696898287454081973172991196020261297061887))))))))))).

Theorem result : confirms 445546581992395530695971504563591004024909 0 data=true.
Proof. vm_compute;reflexivity. Qed.
