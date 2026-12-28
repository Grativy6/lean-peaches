(* The input tree is proposed. The bounds and all equations are checked. *)
From Stdlib Require Import ZArith.
Require Import MixedTail BranchModel AllDigits.
Open Scope Z_scope.

Definition data : plan :=
  bundle 152 152 146 (fork (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 131 128 false 139 0))
    (finish (stop 263 259 true 139 128))) (fork
    (finish (stop 266 263 true 140 814856374121157520716848562249140608696384))
    (finish (stop 133 130 false 139 0)))) (fork (fork
    (finish (stop 271 266 true 142 3179318254738117540914746398474658557984800))
    (finish (stop 134 131 false 139 0))) (fork
    (finish (stop 267 263 true 140 1052511045525044283456693708873800381104224))
    (finish (stop 134 131 false 139 0))))) (fork (fork (fork
    (finish (stop 268 265 true 140 756725095219664085897966680977317199609872))
    (finish (stop 135 131 false 139 0))) (fork
    (finish (stop 266 263 true 139 615346452563287378039459653257943203184720))
    (finish (stop 135 131 false 139 0)))) (fork (fork
    (finish (stop 268 265 true 140 732819007908312336143319600232382657986608))
    (finish (stop 135 131 false 139 0))) (fork
    (finish (stop 270 266 true 141 1457067827507525941896203608109866995941488))
    (finish (stop 135 131 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 266 269 true 139 640629625523537183979051453073792302143496))
    (finish (stop 136 139 false 139 0)))
    (finish (stop 267 267 true 139 136))) (fork
    (finish (stop 267 266 true 139 504370421827257694703693173234273500528712))
    (finish (stop 136 137 false 139 0)))) (fork (fork
    (finish (stop 275 272 true 143 6014895554457175411585278572658478603567144))
    (finish (stop 136 136 false 139 0))) (fork
    (finish (stop 267 265 true 139 630091890692367691440850762708145368203368))
    (finish (stop 136 136 false 139 0))))) (fork (fork (fork
    (finish (stop 267 264 true 139 445790956945041373594135652506503957446680))
    (finish (stop 136 135 false 139 0))) (fork
    (finish (stop 267 264 true 139 525677292644283230753763089245383784661080))
    (finish (stop 136 135 false 139 0)))) (fork (fork
    (finish (stop 273 270 true 142 3121837951710533056479040497599674702626872))
    (finish (stop 136 135 false 139 0))) (fork
    (finish (stop 267 264 true 139 476395313689313848848724450404475496038520))
    (finish (stop 136 135 false 139 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 136 138 false 139 0)) (fork
    (finish (stop 268 272 true 139 132))
    (finish (stop 271 273 true 140 1056292527637136436904838605688962821686148)))) (fork
    (finish (stop 270 270 true 140 969894250224476599044852943831456636993604))
    (finish (stop 137 137 false 139 0)))) (fork (fork
    (finish (stop 270 269 true 140 1001695036814749423518037183583949087047716))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 268 268 true 139 456708685102175254785064580991387279818852))
    (finish (stop 137 136 false 139 0))))) (fork (fork (fork (fork
    (finish (stop 277 280 true 144 11373027778797109415418767873311452040265748))
    (finish (stop 137 136 false 139 0)))
    (finish (stop 137 135 false 139 0))) (fork
    (finish (stop 270 268 true 140 1000965333089036266259689784719310218854484))
    (finish (stop 137 135 false 139 0)))) (fork (fork
    (finish (stop 272 270 true 141 1785401779322358676257532100437877083602996))
    (finish (stop 137 135 false 139 0))) (fork
    (finish (stop 280 279 true 145 22580287162956174089270880512653559091691636))
    (finish (stop 137 135 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 271 273 true 141 1599735390254130019716251644851697260167180))
    (finish (stop 137 135 false 139 0)))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 268 269 true 139 497025864985680855798416868696334973009996))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 272 271 true 141 1415576731874649401458652158601268973010988))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 270 269 true 140 1073727778119126698561855978574437582635116))
    (finish (stop 137 134 false 139 0))))) (fork (fork (fork
    (finish (stop 274 271 true 142 2886934004426003579919711059910307918905372))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 270 268 true 140 939355929188037592211443103931010199322716))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 270 268 true 140 897218027161110650412699560213255800487996))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 272 270 true 141 1829358004566965179579101889553185904787580))
    (finish (stop 137 134 false 139 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 133 131 false 139 0))
    (finish (stop 265 262 true 139 130))) (fork
    (finish (stop 270 268 true 141 1677965498845836118034210264916821368897602))
    (finish (stop 135 133 false 139 0)))) (fork (fork
    (finish (stop 267 265 true 139 502663343919756856420527263463429835325474))
    (finish (stop 136 134 false 139 0))) (fork
    (finish (stop 269 266 true 140 1116501694748378923275968546607430474137698))
    (finish (stop 136 134 false 139 0))))) (fork (fork (fork (fork
    (finish (stop 273 270 true 142 2893264541027430493829805344742559361007634))
    (finish (stop 137 135 false 139 0)))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 270 268 true 140 966619445366432229245130469723551857377362))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 268 266 true 139 614408845591160995206053584335040931692594))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 270 268 true 140 984628296333668002685240887516785805361266))
    (finish (stop 137 134 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 269 273 true 139 678924113248982526003457030891159150935050))
    (finish (stop 139 143 false 139 0)))
    (finish (stop 270 273 true 139 138))) (fork
    (finish (stop 270 272 true 139 682494731672782042887013865650912072040522))
    (finish (stop 139 141 false 139 0)))) (fork (fork
    (finish (stop 274 275 true 141 1582612478591226241191754399915523545497642))
    (finish (stop 139 140 false 139 0))) (fork
    (finish (stop 280 279 true 144 11248051406611470815961992480015536820846698))
    (finish (stop 139 140 false 139 0))))) (fork (fork (fork
    (finish (stop 273 272 true 140 855769049769998652843021087293473378271258))
    (finish (stop 140 141 false 139 0))) (fork
    (finish (stop 271 271 true 139 672146426381812779534706507770000064905306))
    (finish (stop 140 141 false 139 0)))) (fork (fork
    (finish (stop 278 279 true 142 3105032127129631738052245826666946988343354))
    (finish (stop 141 142 false 139 0))) (fork
    (finish (stop 277 278 true 141 1580781735531219632019106738824279226318970)) (fork
    (finish (stop 143 146 false 139 0))
    (finish (stop 276 280 true 140 828491003776067729523638057427904204081146)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 137 139 false 139 0)) (fork
    (finish (stop 139 142 false 139 0))
    (finish (stop 269 273 true 139 471500659809782760444644350794327864793862))))
    (finish (stop 269 269 true 139 134))) (fork
    (finish (stop 271 271 true 140 1016829313211757823431678726981598465491014))
    (finish (stop 138 139 false 139 0)))) (fork (fork
    (finish (stop 271 270 true 140 1136163827088341839240048105717906515427366))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 269 267 true 139 498393987692734050464419986212400071180390))
    (finish (stop 138 138 false 139 0))))) (fork (fork (fork
    (finish (stop 271 269 true 140 1098763692877470924940393635010078738219030))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 271 269 true 140 704571302478500851044118381944414016634966))
    (finish (stop 138 137 false 139 0)))) (fork (fork
    (finish (stop 271 269 true 140 703198547576651456326073036896676844929078))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 269 266 true 139 583584259269409464839687451745482482647158))
    (finish (stop 138 137 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 274 277 true 142 3065493728871749206778619031707807633637390))
    (finish (stop 138 137 false 139 0)))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 271 271 true 140 997197640108870747690270347312836110188622))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 271 270 true 140 1108684444206933854738856320436808546517038))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 271 270 true 140 711724496519066924819360259970628260462702))
    (finish (stop 138 136 false 139 0))))) (fork (fork (fork
    (finish (stop 271 269 true 140 1027639865840451976423529445316544641892382))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 269 265 true 139 465479086416538320820549279780011321065566))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 273 270 true 141 1460290995531759862067656087614863599206462))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 269 265 true 139 522673715590561479879743397015195972796542))
    (finish (stop 138 136 false 139 0))))))))) (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 133 132 false 139 0))
    (finish (stop 265 264 true 139 129))) (fork
    (finish (stop 270 267 true 141 1410278805895141589044937729888112821141569))
    (finish (stop 135 133 false 139 0)))) (fork (fork
    (finish (stop 269 267 true 140 875179955139319148339935394024959370068001))
    (finish (stop 136 133 false 139 0))) (fork
    (finish (stop 267 265 true 139 614243263532301663960307217677187490512993))
    (finish (stop 136 133 false 139 0))))) (fork (fork (fork
    (finish (stop 272 268 true 141 1564441037575702936420387349183766793814033))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 270 267 true 140 1080499608497260346587152268181750834790481))
    (finish (stop 137 136 false 139 0)))) (fork (fork
    (finish (stop 270 267 true 140 852544253493464124583879509809493534834737))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 270 267 true 140 1099005706914968443716867677439788895436913))
    (finish (stop 137 136 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 272 274 true 141 1666108906380590814351646683958509419284489))
    (finish (stop 138 141 false 139 0)))
    (finish (stop 269 271 true 139 137))) (fork
    (finish (stop 271 271 true 140 1063208223053845755854852673741630065344585))
    (finish (stop 138 139 false 139 0)))) (fork (fork
    (finish (stop 269 269 true 139 538851778841150313245202924002658962374697))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 271 270 true 140 861827048713392696284259819203153249697897))
    (finish (stop 138 138 false 139 0))))) (fork (fork (fork
    (finish (stop 271 269 true 140 853433023094010760007822690703978014965785))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 269 268 true 139 494477256201731392522002962680272572645465))
    (finish (stop 138 137 false 139 0)))) (fork (fork
    (finish (stop 269 268 true 139 480956015791604378841582955882235884994617))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 271 269 true 140 786732832321209727527322092382248104886393))
    (finish (stop 138 137 false 139 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 138 140 false 139 0))
    (finish (stop 270 272 true 139 133))) (fork
    (finish (stop 271 273 true 139 624379972776135208346929678867837269049413))
    (finish (stop 140 141 false 139 0)))) (fork (fork
    (finish (stop 276 278 true 140 1113366444819111926319986700657416059486245)) (fork
    (finish (stop 144 148 false 139 0))
    (finish (stop 277 284 true 140 1101360787903498476337797757193255271355813)))) (fork
    (finish (stop 275 277 true 140 932514839413804150641648296429956840292453))
    (finish (stop 142 145 false 139 0))))) (fork (fork (fork
    (finish (stop 275 278 true 139 511599105087392509209735134809102664859669)) (fork (fork (fork (fork (fork (fork
    (finish (stop 275 290 true 139 149))
    (finish (stop 278 297 true 140 891093163984791061391943009127182008049813)))
    (finish (stop 149 167 false 139 0)))
    (finish (stop 148 154 false 139 0)))
    (finish (stop 147 153 false 139 0)))
    (finish (stop 146 151 false 139 0)))
    (finish (stop 145 150 false 139 0)))) (fork
    (finish (stop 280 284 true 142 2971610627958186848553840654133506997223509))
    (finish (stop 143 146 false 139 0)))) (fork (fork
    (finish (stop 275 276 true 140 1089297252997478216158401428834871341482037))
    (finish (stop 142 144 false 139 0))) (fork
    (finish (stop 279 282 true 142 3004416820488763369880033791753974995484789))
    (finish (stop 142 144 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 276 279 true 142 3032767987241981294730295370241467262042125))
    (finish (stop 140 139 false 139 0)))
    (finish (stop 140 138 false 139 0))) (fork
    (finish (stop 271 273 true 139 675181475027934033285893251185756268920909))
    (finish (stop 140 138 false 139 0)))) (fork (fork
    (finish (stop 273 274 true 140 836809337803399442004282191706774973710381))
    (finish (stop 140 138 false 139 0))) (fork
    (finish (stop 271 272 true 139 651763686243207262250605975384912056811629))
    (finish (stop 140 138 false 139 0))))) (fork (fork (fork
    (finish (stop 277 277 true 142 3055976412727361914017533593636408026726429))
    (finish (stop 140 138 false 139 0))) (fork
    (finish (stop 273 273 true 140 983928011935818132205311938679096809095261))
    (finish (stop 140 138 false 139 0)))) (fork (fork
    (finish (stop 273 273 true 140 928024992870759378684247412877824366739517))
    (finish (stop 140 138 false 139 0))) (fork
    (finish (stop 271 271 true 139 566229858556441603203055346766462303862909))
    (finish (stop 140 138 false 139 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 137 138 false 139 0))
    (finish (stop 269 270 true 139 131))) (fork
    (finish (stop 271 273 true 139 514732990328461271405917026568216665653315)) (fork (fork
    (finish (stop 142 145 false 139 0))
    (finish (stop 274 278 true 140 845504262371738819519713673360290689751747)))
    (finish (stop 141 144 false 139 0))))) (fork (fork
    (finish (stop 272 271 true 140 1012423609065805485242812310748583912538147))
    (finish (stop 139 140 false 139 0))) (fork
    (finish (stop 270 269 true 139 626664893636096290599338939341854960779363))
    (finish (stop 139 140 false 139 0))))) (fork (fork (fork (fork
    (finish (stop 275 280 true 142 3057956439522672788466051291877242426097683))
    (finish (stop 139 140 false 139 0)))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 270 268 true 139 487342482286881656451136891177304439390291))
    (finish (stop 139 139 false 139 0)))) (fork (fork
    (finish (stop 274 271 true 141 1834928234055861444582077216915688028897331))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 270 268 true 139 456233583449248244888519504914143229509747))
    (finish (stop 139 139 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 269 273 true 139 553896034769294448441901528172592146284555))
    (finish (stop 139 143 false 139 0)))
    (finish (stop 270 271 true 139 139))) (fork
    (finish (stop 270 270 true 139 675730981177585940131759297200158568087627))
    (finish (stop 139 141 false 139 0)))) (fork (fork
    (finish (stop 270 269 true 139 649942703826164014818048186022400867958827))
    (finish (stop 139 140 false 139 0))) (fork
    (finish (stop 270 269 true 139 552785381993075071606569790255256758648939))
    (finish (stop 139 140 false 139 0))))) (fork (fork (fork
    (finish (stop 272 270 true 140 887483132864108164423596819311502263582747))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 270 268 true 139 475544430777564096423764059310207728091227))
    (finish (stop 139 139 false 139 0)))) (fork (fork
    (finish (stop 272 270 true 140 731371678780727917663203237655071005081659))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 272 270 true 140 740454430419962096496303145771527628128379))
    (finish (stop 139 139 false 139 0))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 271 275 true 140 1132308486366815933372746204066133581597703))
    (finish (stop 139 142 false 139 0)))
    (finish (stop 270 270 true 139 135))) (fork
    (finish (stop 270 269 true 139 649224090948275480203404768532377869746247))
    (finish (stop 139 140 false 139 0)))) (fork (fork
    (finish (stop 270 268 true 139 544741856646543390731522083200702494015527))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 272 271 true 140 1021954067299273864431560752929716383514727))
    (finish (stop 139 139 false 139 0))))) (fork (fork (fork (fork
    (finish (stop 283 286 true 146 44762895823949790826083984164139220300988439))
    (finish (stop 139 139 false 139 0)))
    (finish (stop 139 138 false 139 0))) (fork
    (finish (stop 272 270 true 140 769282575148947797323721211028434409488471))
    (finish (stop 139 138 false 139 0)))) (fork (fork
    (finish (stop 270 267 true 139 564864487485480732300666356996311655383095))
    (finish (stop 139 138 false 139 0))) (fork
    (finish (stop 272 270 true 140 989541123006089051751493358411581958914167))
    (finish (stop 139 138 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 271 275 true 140 742338946802404783938254105427259110195215))
    (finish (stop 139 138 false 139 0)))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 270 266 true 139 631501101010663840884773999523024674488399))
    (finish (stop 139 137 false 139 0)))) (fork (fork
    (finish (stop 270 266 true 139 475783900336696715305098382719279849013295))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 272 271 true 140 947845899234307810650246738544708110254191))
    (finish (stop 139 137 false 139 0))))) (fork (fork (fork
    (finish (stop 270 266 true 139 512459824845160659929946901412990838374431))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 272 270 true 140 966803826439243989204529296252510662557791))
    (finish (stop 139 137 false 139 0)))) (fork (fork
    (finish (stop 272 270 true 140 983220547783090662643749865231407130869823))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 270 266 true 139 127))
    (finish (stop 139 137 false 139 0)))))))))).

Theorem result : confirms 445546581992395530695971504563591004024906 0 data=true.
Proof. vm_compute;reflexivity. Qed.
