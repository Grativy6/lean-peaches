(* The input tree is proposed. The bounds and all equations are checked. *)
From Stdlib Require Import ZArith.
Require Import MixedTail BranchModel AllDigits.
Open Scope Z_scope.

Definition data : plan :=
  bundle 152 152 144 (fork (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 131 128 false 139 0))
    (finish (stop 263 259 true 139 128))) (fork
    (finish (stop 266 263 true 140 1028716941628737748839283655851092501069888))
    (finish (stop 133 130 false 139 0)))) (fork (fork
    (finish (stop 269 265 true 141 1418477106280360902255384774769316462592032))
    (finish (stop 134 131 false 139 0))) (fork
    (finish (stop 269 265 true 141 1613441244802732919766636527105819222736992))
    (finish (stop 134 131 false 139 0))))) (fork (fork (fork (fork
    (finish (stop 271 267 true 142 2878754133068095673188114295525621578596368))
    (finish (stop 135 132 false 139 0)))
    (finish (stop 135 131 false 139 0))) (fork
    (finish (stop 270 266 true 141 1432111149968231088781430340129987726671952))
    (finish (stop 135 131 false 139 0)))) (fork (fork
    (finish (stop 272 271 true 142 3010643927787373582625431146023879528415280))
    (finish (stop 135 131 false 139 0))) (fork
    (finish (stop 268 265 true 140 966338119111667560274084502367328263995504))
    (finish (stop 135 131 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 272 275 true 142 3097371341945776450643145602431665858199560))
    (finish (stop 136 139 false 139 0)))
    (finish (stop 267 267 true 139 136))) (fork
    (finish (stop 269 268 true 140 884348442795730368139390406198221497958472))
    (finish (stop 136 137 false 139 0)))) (fork (fork
    (finish (stop 271 268 true 141 1527729780621064439005918467752493188120616))
    (finish (stop 136 136 false 139 0))) (fork
    (finish (stop 267 265 true 139 624901566906639107046819107967530375839848))
    (finish (stop 136 136 false 139 0))))) (fork (fork (fork
    (finish (stop 269 266 true 140 809654685331199521263707107117137188093976))
    (finish (stop 136 135 false 139 0))) (fork
    (finish (stop 271 267 true 141 1709982348316619536338103389525129643950168))
    (finish (stop 136 135 false 139 0)))) (fork (fork
    (finish (stop 267 264 true 139 615477050285478277599481974215203706896440))
    (finish (stop 136 135 false 139 0))) (fork
    (finish (stop 271 267 true 141 1802135415213290102502031920958644447871096))
    (finish (stop 136 135 false 139 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 135 135 false 139 0))
    (finish (stop 267 266 true 139 132))) (fork
    (finish (stop 271 271 true 140 743592797673727982835251440516598027255876)) (fork (fork (fork
    (finish (stop 141 145 false 139 0))
    (finish (stop 272 279 true 140 891678988131636276434409483332425101501636)))
    (finish (stop 140 144 false 139 0)))
    (finish (stop 139 140 false 139 0))))) (fork (fork
    (finish (stop 270 269 true 140 968100338765813904027550622205544149024804))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 268 268 true 139 642343833614158416987141566704369740546148))
    (finish (stop 137 136 false 139 0))))) (fork (fork (fork
    (finish (stop 274 271 true 142 3005401390800422796628001123123412558938132))
    (finish (stop 137 135 false 139 0))) (fork
    (finish (stop 270 268 true 140 1115798041639631432035986078992422464913492))
    (finish (stop 137 135 false 139 0)))) (fork (fork
    (finish (stop 270 268 true 140 715204570160096518787126494654550765469748))
    (finish (stop 137 135 false 139 0))) (fork
    (finish (stop 268 267 true 139 693410393193142353922491606294085672894580))
    (finish (stop 137 135 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 267 264 true 139 575475646227708775686917451689637151113228))
    (finish (stop 137 135 false 139 0)))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 268 269 true 139 541482031572218188178435525831029174566988))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 268 268 true 139 580683259220861386121871844436995620208684))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 268 268 true 139 467535344483409492097884124444176859267180))
    (finish (stop 137 134 false 139 0))))) (fork (fork (fork
    (finish (stop 268 267 true 139 602629674224630355007024400165916987359260))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 268 267 true 139 624694393785346941738626486201234088788060))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 272 270 true 141 1608462957824305505580261030817073039671356))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 270 268 true 140 827566716351722343142927045274060290261116))
    (finish (stop 137 134 false 139 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 134 134 false 139 0))
    (finish (stop 266 266 true 139 130))) (fork
    (finish (stop 267 266 true 139 575810288436524877985133611010998348546114))
    (finish (stop 136 135 false 139 0)))) (fork (fork
    (finish (stop 270 269 true 140 751434060670244164085695512092033958281250))
    (finish (stop 137 135 false 139 0))) (fork
    (finish (stop 268 267 true 139 512017171755821972782944124996796651929698))
    (finish (stop 137 135 false 139 0))))) (fork (fork (fork
    (finish (stop 270 270 true 139 493145028259565078007407212953845100445714))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 272 271 true 140 832485003977672244915857024433962518315090))
    (finish (stop 139 139 false 139 0)))) (fork (fork
    (finish (stop 275 277 true 141 1592787872706820345639049987751891506823218))
    (finish (stop 140 141 false 139 0))) (fork
    (finish (stop 274 278 true 140 1044759912406986026943663311309748033290354)) (fork (fork
    (finish (stop 143 146 false 139 0))
    (finish (stop 273 277 true 139 603327024400438494265415663094790706436850)))
    (finish (stop 142 145 false 139 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 268 272 true 139 681753349075103718399037381425571503767562))
    (finish (stop 138 142 false 139 0)))
    (finish (stop 269 270 true 139 138))) (fork
    (finish (stop 271 271 true 140 780798477599093825702768595510785409548362))
    (finish (stop 138 140 false 139 0)))) (fork (fork
    (finish (stop 273 271 true 141 1831484495218964480722574405205944227069994))
    (finish (stop 138 139 false 139 0))) (fork
    (finish (stop 279 277 true 144 11525941151022854830336790544905798596690026))
    (finish (stop 138 139 false 139 0))))) (fork (fork (fork
    (finish (stop 273 270 true 141 1666821277832284830380204627969364298039322))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 269 267 true 139 651815446676167950463773879243912670871642))
    (finish (stop 138 138 false 139 0)))) (fork (fork
    (finish (stop 271 269 true 140 775887215210855939349828809970252408422458))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 269 267 true 139 533562751332031510710571384453012555563130))
    (finish (stop 138 138 false 139 0))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 268 271 true 139 669823474720440898122651074077187847286790))
    (finish (stop 138 141 false 139 0)))
    (finish (stop 269 269 true 139 134))) (fork
    (finish (stop 273 272 true 141 1654286231951929878612580849181222900858950))
    (finish (stop 138 139 false 139 0)))) (fork (fork
    (finish (stop 273 271 true 141 1514783856558796761270022126761743554183206))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 273 271 true 141 1633241857611177053292238439022730663690342))
    (finish (stop 138 138 false 139 0))))) (fork (fork (fork
    (finish (stop 271 269 true 140 960692997108491307231233847581718890938390))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 273 270 true 141 1611907646560326602668605758157146703265878))
    (finish (stop 138 137 false 139 0)))) (fork (fork
    (finish (stop 271 269 true 140 758263860457164060950603446848818209882166))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 275 272 true 142 3210904414265975341240402795726164843298934))
    (finish (stop 138 137 false 139 0)))))) (fork (fork (fork (fork
    (finish (stop 269 265 true 139 676435788996570187401290202616541163290638))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 269 265 true 139 680410482127632610797726431506899121733710))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 273 271 true 141 1403001523083196172592466833981957367398446))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 271 270 true 140 968959356719355414375450809890201103499374))
    (finish (stop 138 136 false 139 0))))) (fork (fork (fork
    (finish (stop 279 276 true 144 11493607614895452384095109399027369337946142))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 271 269 true 140 899613584670132407536582252730861855178846))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 271 269 true 140 1114268114405072987760084817443498586275902))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 275 272 true 142 3136042293543368879278460382091175836778622))
    (finish (stop 138 136 false 139 0))))))))) (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 132 129 false 139 0))
    (finish (stop 264 260 true 139 129))) (fork
    (finish (stop 265 263 true 139 494683557218228419805352150239103414173761))
    (finish (stop 134 131 false 139 0)))) (fork (fork
    (finish (stop 266 263 true 139 558959524333779253108482967914626898984993))
    (finish (stop 135 132 false 139 0))) (fork
    (finish (stop 270 266 true 141 1784861130018256664963574407622204032286817))
    (finish (stop 135 132 false 139 0))))) (fork (fork (fork
    (finish (stop 271 267 true 141 1422988436729093162015363831964619904122897))
    (finish (stop 136 132 false 139 0))) (fork
    (finish (stop 267 264 true 139 510440290101362531940673857516691529924689))
    (finish (stop 136 132 false 139 0)))) (fork (fork
    (finish (stop 267 264 true 139 629626478769993725343258609422620145221681))
    (finish (stop 136 132 false 139 0))) (fork
    (finish (stop 271 267 true 141 1599093180401152633084229584886701253197937))
    (finish (stop 136 132 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 273 276 true 142 3125689318211322710330483716012613253709833))
    (finish (stop 137 140 false 139 0)))
    (finish (stop 268 268 true 139 137))) (fork
    (finish (stop 268 267 true 139 691598571142141482224287150470786743009353))
    (finish (stop 137 138 false 139 0)))) (fork (fork
    (finish (stop 268 266 true 139 571807555285328218832212873355667689177129))
    (finish (stop 137 137 false 139 0))) (fork
    (finish (stop 268 266 true 139 656566103915228426742165373805763674243177))
    (finish (stop 137 137 false 139 0))))) (fork (fork (fork
    (finish (stop 268 265 true 139 496424135444817820778805755921007399403545))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 268 265 true 139 529791441876448214833517859257745556897881))
    (finish (stop 137 136 false 139 0)))) (fork (fork
    (finish (stop 272 268 true 141 1788192564369569137023386931755967058018361))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 268 265 true 139 517229197719826464464329403296287681413241))
    (finish (stop 137 136 false 139 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 136 136 false 139 0))
    (finish (stop 268 267 true 139 133))) (fork (fork
    (finish (stop 270 273 true 139 580691287284069317236240283410366044569669))
    (finish (stop 273 276 true 140 868088242682253950014737959015675575023429)))
    (finish (stop 139 140 false 139 0)))) (fork (fork
    (finish (stop 271 270 true 140 1082468217387501658606804209374564821499941))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 271 270 true 140 715493491996371009884866687273387243339877))
    (finish (stop 138 137 false 139 0))))) (fork (fork (fork
    (finish (stop 269 268 true 139 621003115262912170106384580489823689637909))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 269 268 true 139 463291382481662290167659077530985691086933))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 271 269 true 140 1092047559766171412273117208816029314056245))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 271 269 true 140 1066530008521951379110081863343019516756085))
    (finish (stop 138 136 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 274 276 true 142 2908190475264088898258060249928289337344013))
    (finish (stop 138 136 false 139 0)))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 271 271 true 140 824846648532763840742016280728432038379597))
    (finish (stop 138 135 false 139 0)))) (fork (fork
    (finish (stop 271 270 true 140 1087290206299657489360474112359773170040877))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 269 269 true 139 611928052437529118455551781595370410213485))
    (finish (stop 138 135 false 139 0))))) (fork (fork (fork
    (finish (stop 275 272 true 142 2964129991096383014652829823220187161165853))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 271 269 true 140 1134258705135495890462507549862482189221981))
    (finish (stop 138 135 false 139 0)))) (fork (fork
    (finish (stop 269 268 true 139 621401699898591205414468987328576408780861))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 275 272 true 142 2831149292782208016015276733832311519314045))
    (finish (stop 138 135 false 139 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 135 135 false 139 0))
    (finish (stop 267 267 true 139 131))) (fork
    (finish (stop 268 267 true 139 500239518204255019119443605979331555229763))
    (finish (stop 137 136 false 139 0)))) (fork (fork
    (finish (stop 273 271 true 141 1406455903932629391496288481615395019554851))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 273 271 true 141 1621318292742203414141792423121635260760163))
    (finish (stop 138 136 false 139 0))))) (fork (fork (fork
    (finish (stop 270 268 true 139 553593519302995045088166888296236735004691))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 280 280 true 144 11308793543611728550735914987498750934515795))
    (finish (stop 139 139 false 139 0)))) (fork (fork
    (finish (stop 270 268 true 139 589085720469161955989626628823236302864435))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 270 268 true 139 595302733280249283175207414788914000429171))
    (finish (stop 139 139 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 274 281 true 139 594356774985172716086092932451281515846667))
    (finish (stop 144 151 false 139 0))) (fork (fork (fork (fork (fork (fork
    (finish (stop 277 295 true 140 871122859317602466466238995025326621327499))
    (finish (stop 278 295 true 140 891093163984791061391943009127182008049803)))
    (finish (stop 149 165 false 139 0)))
    (finish (stop 148 162 false 139 0)))
    (finish (stop 147 160 false 139 0)))
    (finish (stop 146 155 false 139 0)))
    (finish (stop 145 153 false 139 0)))) (fork
    (finish (stop 276 280 true 140 986765140739881580508399210187996067266635))
    (finish (stop 143 148 false 139 0)))) (fork (fork
    (finish (stop 275 278 true 140 865179569668378493436731266734147512565803))
    (finish (stop 142 144 false 139 0))) (fork
    (finish (stop 273 275 true 139 505908474417537848064465390393659739865195))
    (finish (stop 142 144 false 139 0))))) (fork (fork (fork
    (finish (stop 280 279 true 143 5722757932119844227944529870545228629278747))
    (finish (stop 141 142 false 139 0))) (fork
    (finish (stop 274 273 true 140 755357205238301345836786557490641084874843))
    (finish (stop 141 142 false 139 0)))) (fork (fork
    (finish (stop 272 272 true 139 542616205847663494692704908412386359115835))
    (finish (stop 141 142 false 139 0))) (fork
    (finish (stop 272 272 true 139 672397957035774403803628224285173985837179))
    (finish (stop 141 142 false 139 0))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 273 278 true 140 833587562102187902394615146627073261206535))
    (finish (stop 141 145 false 139 0)))
    (finish (stop 272 275 true 139 135))) (fork
    (finish (stop 280 282 true 143 5910032292729626636530492037224309094088775))
    (finish (stop 141 143 false 139 0)))) (fork (fork
    (finish (stop 276 276 true 141 1408268539467848305017682216059816789409831))
    (finish (stop 141 142 false 139 0))) (fork
    (finish (stop 274 274 true 140 1109226488858448183697076161469538522628199))
    (finish (stop 141 142 false 139 0))))) (fork (fork (fork
    (finish (stop 278 276 true 142 2831110130483701202672756263451600825090071))
    (finish (stop 141 141 false 139 0))) (fork
    (finish (stop 274 273 true 140 873511837710009309815136548277899912806487))
    (finish (stop 141 141 false 139 0)))) (fork (fork
    (finish (stop 274 273 true 140 885916695596253420744601282002590244012087))
    (finish (stop 141 141 false 139 0))) (fork
    (finish (stop 272 272 true 139 457679783508662233358238846995728244408439))
    (finish (stop 141 141 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 278 282 true 142 3187558692238058764299275357106799165177871))
    (finish (stop 142 142 false 139 0)))
    (finish (stop 142 141 false 139 0))) (fork
    (finish (stop 279 282 true 142 3056535772414170104630675631323035903983695))
    (finish (stop 142 141 false 139 0)))) (fork (fork
    (finish (stop 273 275 true 139 668080188290586286063647727390338626617391))
    (finish (stop 142 141 false 139 0))) (fork
    (finish (stop 273 275 true 139 478603826004310486571554125835131288551535))
    (finish (stop 142 141 false 139 0))))) (fork (fork (fork
    (finish (stop 278 278 true 141 1409169752198090520887444424953041724112927))
    (finish (stop 143 146 false 139 0))) (fork
    (finish (stop 274 275 true 139 511533590519288109011547804354510762016863))
    (finish (stop 143 146 false 139 0)))) (fork (fork
    (finish (stop 281 283 true 142 3175844641947468319894938190463403055644735))
    (finish (stop 144 147 false 139 0))) (fork
    (finish (stop 276 279 true 139 680564733841876926926749214863536422912127)) (fork
    (finish (stop 146 150 false 139 0))
    (finish (stop 277 282 true 139 696898287454081973172991196020261297061887))))))))))).

Theorem result : confirms 445546581992395530695971504563591004024901 0 data=true.
Proof. vm_compute;reflexivity. Qed.
