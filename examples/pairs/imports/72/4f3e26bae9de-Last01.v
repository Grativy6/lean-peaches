(* The input tree is proposed. The bounds and all equations are checked. *)
From Stdlib Require Import ZArith.
Require Import MixedTail BranchModel AllDigits.
Open Scope Z_scope.

Definition data : plan :=
  bundle 149 149 148 (fork (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 131 128 false 139 0))
    (finish (stop 263 259 true 139 128))) (fork
    (finish (stop 264 262 true 139 631314931104947788720569234175932183347264))
    (finish (stop 133 130 false 139 0)))) (fork (fork
    (finish (stop 271 266 true 142 2868449360813175206546098489111621725585440))
    (finish (stop 134 131 false 139 0))) (fork
    (finish (stop 265 262 true 139 500289600678626724600205613132218330251360))
    (finish (stop 134 131 false 139 0))))) (fork (fork (fork
    (finish (stop 270 266 true 141 1562140601311995939743439537954666184704016))
    (finish (stop 135 131 false 139 0))) (fork
    (finish (stop 266 263 true 139 622741988255158047865913768302704852992080))
    (finish (stop 135 131 false 139 0)))) (fork (fork
    (finish (stop 266 263 true 139 529854807436714988391463171430947340943408))
    (finish (stop 135 131 false 139 0))) (fork
    (finish (stop 266 263 true 139 609248993412024620513714158465375375720560))
    (finish (stop 135 131 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 270 272 true 141 1684683657975965400714812398618397594873864))
    (finish (stop 136 139 false 139 0)))
    (finish (stop 267 267 true 139 136))) (fork
    (finish (stop 267 266 true 139 507861245106435362705877184631354406469704))
    (finish (stop 136 137 false 139 0)))) (fork (fork
    (finish (stop 271 268 true 141 1567543837840970700570588213555371230363688))
    (finish (stop 136 136 false 139 0))) (fork
    (finish (stop 269 267 true 140 698925962454089559919174411324763012071528))
    (finish (stop 136 136 false 139 0))))) (fork (fork (fork
    (finish (stop 269 266 true 140 767621436038426301076909820934963941343256))
    (finish (stop 136 135 false 139 0))) (fork
    (finish (stop 269 266 true 140 817480145406403727378894922214354681069656))
    (finish (stop 136 135 false 139 0)))) (fork (fork
    (finish (stop 271 267 true 141 1824850000154617315525274896858107875426360))
    (finish (stop 136 135 false 139 0))) (fork
    (finish (stop 267 264 true 139 528118233461296495295157390734104264179832))
    (finish (stop 136 135 false 139 0))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 136 139 false 139 0)) (fork
    (finish (stop 138 141 false 139 0))
    (finish (stop 272 277 true 141 1740031735916164536279395646049633572813572))))
    (finish (stop 268 270 true 139 132))) (fork
    (finish (stop 274 273 true 142 3102966154336682598301164887188312573345860))
    (finish (stop 137 137 false 139 0)))) (fork (fork
    (finish (stop 268 268 true 139 682344732760152186982363284837175650156580))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 270 269 true 140 791524856312994319927676079882072705990756))
    (finish (stop 137 136 false 139 0))))) (fork (fork (fork (fork
    (finish (stop 285 287 true 148 178574157788418965521039074091749287598751764))
    (finish (stop 137 136 false 139 0)))
    (finish (stop 137 135 false 139 0))) (fork
    (finish (stop 270 268 true 140 912214208232132686200726158228477712531540))
    (finish (stop 137 135 false 139 0)))) (fork (fork
    (finish (stop 274 271 true 142 3225037717939282816315314747394782408998964))
    (finish (stop 137 135 false 139 0))) (fork
    (finish (stop 268 267 true 139 687710663547216634659480081619603555352692))
    (finish (stop 137 135 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 269 272 true 140 755939362350748392499487486207078121144332))
    (finish (stop 137 135 false 139 0)))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 270 270 true 140 718570684838099388302914053395911748354124))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 268 268 true 139 508866043293716959497015208647603158777900))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 270 269 true 140 863960646569314393514065056632771054665836))
    (finish (stop 137 134 false 139 0))))) (fork (fork (fork
    (finish (stop 272 270 true 141 1755387660121258179386723911847279237005340))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 270 268 true 140 772149496075415026207460622897530735165532))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 270 268 true 140 1134056001003559657504478272662243362471996))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 268 267 true 139 609786001522321726526367296517728634929276))
    (finish (stop 137 134 false 139 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 136 137 false 139 0))
    (finish (stop 268 269 true 139 130))) (fork
    (finish (stop 270 272 true 139 690773994708595215857671500552219926724674)) (fork (fork (fork
    (finish (stop 142 147 false 139 0))
    (finish (stop 273 279 true 140 1027189798222027771497563610332191533458626)))
    (finish (stop 141 144 false 139 0)))
    (finish (stop 140 143 false 139 0))))) (fork (fork
    (finish (stop 279 278 true 144 11318791740125147059181188538152616550465570))
    (finish (stop 138 139 false 139 0))) (fork
    (finish (stop 277 276 true 143 5592172890692388632509998917324233406152802))
    (finish (stop 138 139 false 139 0))))) (fork (fork (fork
    (finish (stop 271 269 true 140 885681211854464014266404302570245580652562))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 269 267 true 139 519550165181857018876091955531140510515282))
    (finish (stop 138 138 false 139 0)))) (fork (fork
    (finish (stop 271 269 true 140 750624814587665762235976348379133239099442))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 271 269 true 140 763678701962316146627678462728745808560242))
    (finish (stop 138 138 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 270 274 true 140 1100831026377680200367557168088062361288714))
    (finish (stop 138 142 false 139 0)))
    (finish (stop 269 270 true 139 138))) (fork
    (finish (stop 273 272 true 141 1406186060126874502628511430172729415827530))
    (finish (stop 138 140 false 139 0)))) (fork (fork
    (finish (stop 271 270 true 140 1081127517001318749635746402785428236140586))
    (finish (stop 138 139 false 139 0))) (fork
    (finish (stop 271 270 true 140 926882561436034165861438740909085528424554))
    (finish (stop 138 139 false 139 0))))) (fork (fork (fork
    (finish (stop 269 267 true 139 478454496275223375504279999510173754327066))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 273 270 true 141 1722007924666283113163277998027203149824090))
    (finish (stop 138 138 false 139 0)))) (fork (fork
    (finish (stop 275 273 true 142 3015613721680969046417085416039363117056058))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 271 269 true 140 1023569359698182898097830819154758780059770))
    (finish (stop 138 138 false 139 0))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 272 275 true 141 1704873201575106846461746495938194851388422))
    (finish (stop 138 141 false 139 0)))
    (finish (stop 269 269 true 139 134))) (fork
    (finish (stop 283 282 true 146 44729940489746674917011856393550682436665414))
    (finish (stop 138 139 false 139 0)))) (fork (fork
    (finish (stop 271 270 true 140 881519829418708283022628920292706191671334))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 271 270 true 140 960375228284060720342376166547392284328038))
    (finish (stop 138 138 false 139 0))))) (fork (fork (fork
    (finish (stop 269 266 true 139 532832626664518818146254148807818500636694))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 271 269 true 140 1081630549015890044105454780470302345265238))
    (finish (stop 138 137 false 139 0)))) (fork (fork
    (finish (stop 269 266 true 139 586338998963588876667115114415653358927926))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 269 266 true 139 447811594867955017917800983380206966276214))
    (finish (stop 138 137 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 270 274 true 140 947325378112278899499144162894917474189326))
    (finish (stop 138 137 false 139 0)))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 273 272 true 141 1636387442445872347785864332687714348433486))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 273 271 true 141 1660109829619595126233180212444851299418158))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 269 265 true 139 577569502588482720514797724797713923440750))
    (finish (stop 138 136 false 139 0))))) (fork (fork (fork
    (finish (stop 279 276 true 144 11513873115628378930091087685765400232984606))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 271 269 true 140 719665537610772358201780774502660315283550))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 273 270 true 141 1639451106891835117208811116053124941348926))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 271 269 true 140 1045347431181122959759486794030391945592958))
    (finish (stop 138 136 false 139 0))))))))) (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 136 136 false 139 0))
    (finish (stop 268 268 true 139 129))) (fork
    (finish (stop 269 270 true 139 679037415624175838787879703704309115912257))
    (finish (stop 138 139 false 139 0)))) (fork (fork
    (finish (stop 271 272 true 139 676469178536897858246393383456396424511521))
    (finish (stop 140 141 false 139 0))) (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 276 290 true 141 1419284985481466169203786562471557098111073))
    (finish (stop 275 290 true 140 891093163984791061391943009127182008049761)))
    (finish (stop 146 159 false 139 0)))
    (finish (stop 145 157 false 139 0)))
    (finish (stop 144 151 false 139 0)))
    (finish (stop 143 149 false 139 0)))
    (finish (stop 142 146 false 139 0)))
    (finish (stop 141 144 false 139 0))))) (fork (fork (fork (fork
    (finish (stop 273 279 true 141 1740254431946921332270548604312303985229841))
    (finish (stop 139 140 false 139 0)))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 274 276 true 141 1758978053469842526893916842978000144171089))
    (finish (stop 139 139 false 139 0)))) (fork (fork
    (finish (stop 278 278 true 143 5733361761939431053008023932274729484812337))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 270 269 true 139 657212856411927524871575132428531329400945))
    (finish (stop 139 139 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 273 278 true 141 1628203606834984414269310109636537168830473))
    (finish (stop 139 143 false 139 0)))
    (finish (stop 270 272 true 139 137))) (fork
    (finish (stop 274 275 true 141 1398018497076216657184801898294773467316297))
    (finish (stop 139 141 false 139 0)))) (fork (fork
    (finish (stop 274 274 true 141 1516756377001840463462431648247788012044329))
    (finish (stop 139 140 false 139 0))) (fork
    (finish (stop 274 274 true 141 1777933288788161905353030712688736905199721))
    (finish (stop 139 140 false 139 0))))) (fork (fork (fork (fork
    (finish (stop 281 286 true 145 22409888596471159117906842052441556620673049))
    (finish (stop 139 140 false 139 0)))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 272 270 true 140 764831373145514464790948661012016436084825))
    (finish (stop 139 139 false 139 0)))) (fork (fork
    (finish (stop 272 270 true 140 947435423622728397411323367400244720435257))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 274 273 true 141 1774912825859615025424961952364102990954617))
    (finish (stop 139 139 false 139 0))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 271 275 true 140 898569039260263229111132249441682997394949))
    (finish (stop 139 142 false 139 0)))
    (finish (stop 270 272 true 139 133))) (fork
    (finish (stop 270 271 true 139 458918369969495672125343408011909684789317))
    (finish (stop 139 140 false 139 0)))) (fork (fork
    (finish (stop 270 270 true 139 663911324861951186664418672601590241689637))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 270 270 true 139 620402413121085956965145475980531351945317))
    (finish (stop 139 139 false 139 0))))) (fork (fork (fork
    (finish (stop 272 270 true 140 969048718888355907701288660540823567335445))
    (finish (stop 139 138 false 139 0))) (fork
    (finish (stop 274 272 true 141 1656142717213448938820424641140170197827669))
    (finish (stop 139 138 false 139 0)))) (fork (fork
    (finish (stop 274 272 true 141 1714501394305948677045651341154943380750389))
    (finish (stop 139 138 false 139 0))) (fork
    (finish (stop 270 269 true 139 479798137358523233483358196478793178153077))
    (finish (stop 139 138 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 277 281 true 143 5675817679802106405175771132532584637136909))
    (finish (stop 139 138 false 139 0)))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 272 272 true 140 725383059628475321593436821863303181500493))
    (finish (stop 139 137 false 139 0)))) (fork (fork
    (finish (stop 272 271 true 140 872348054217900220451788089451487084675117))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 272 271 true 140 899054591807028796161503144686527642075245))
    (finish (stop 139 137 false 139 0))))) (fork (fork (fork
    (finish (stop 274 272 true 141 1517673119637196052332578408977960435449885))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 288 287 true 148 178596239824763685806666918692675361001439325))
    (finish (stop 139 137 false 139 0)))) (fork (fork
    (finish (stop 272 270 true 140 780699535459665180506993052335821757087805))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 270 269 true 139 522673715590561479879743397015195972796541))
    (finish (stop 139 137 false 139 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 138 139 false 139 0)) (fork
    (finish (stop 270 273 true 139 131))
    (finish (stop 271 275 true 139 633133264879420061163498706954649102024067)))) (fork
    (finish (stop 270 270 true 139 558500378620473808411406475883494372278339))
    (finish (stop 139 141 false 139 0)))) (fork (fork
    (finish (stop 272 271 true 140 874048706229474689422590394112057865666595))
    (finish (stop 139 140 false 139 0))) (fork
    (finish (stop 274 272 true 141 1501312534589595622365257511871904068141155))
    (finish (stop 139 140 false 139 0))))) (fork (fork (fork
    (finish (stop 270 268 true 139 533103651590478470594236316605200159735827))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 274 271 true 141 1803718263225335454024637153090244855201875))
    (finish (stop 139 139 false 139 0)))) (fork (fork
    (finish (stop 272 270 true 140 1070582122444552330114359971242473865347123))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 272 270 true 140 788944667706195827539834027330554598260851))
    (finish (stop 139 139 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 273 276 true 141 1782210934353559301849375404666517355134987))
    (finish (stop 139 143 false 139 0)))
    (finish (stop 270 271 true 139 139))) (fork
    (finish (stop 270 270 true 139 474033117498604901075342484448846014316619))
    (finish (stop 139 141 false 139 0)))) (fork (fork
    (finish (stop 280 278 true 144 11456561755251540186147886552477383199293483))
    (finish (stop 139 140 false 139 0))) (fork
    (finish (stop 276 275 true 142 3091039784364575294370944977282441955770475))
    (finish (stop 139 140 false 139 0))))) (fork (fork (fork
    (finish (stop 270 268 true 139 477599789249646231570965153682920774303771))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 270 268 true 139 601792032980765926419596648640771252027483))
    (finish (stop 139 139 false 139 0)))) (fork (fork
    (finish (stop 272 270 true 140 823338392831661133475296641466168762171451))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 270 268 true 139 653342144488201849849679246268994965995643))
    (finish (stop 139 139 false 139 0))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 281 284 true 145 22367009525387750445303507090316457177118727))
    (finish (stop 139 142 false 139 0)))
    (finish (stop 270 270 true 139 135))) (fork
    (finish (stop 270 269 true 139 474551398898297622648220494502098118901831))
    (finish (stop 139 140 false 139 0)))) (fork (fork
    (finish (stop 270 268 true 139 500554263296104000739770116754883240525863))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 270 268 true 139 619166664641793672861451917710914121367655))
    (finish (stop 139 139 false 139 0))))) (fork (fork (fork
    (finish (stop 270 267 true 139 579296812630607515770627494025493429092375))
    (finish (stop 139 138 false 139 0))) (fork
    (finish (stop 276 273 true 142 3126368177312305424427684428404258966077527))
    (finish (stop 139 138 false 139 0)))) (fork (fork
    (finish (stop 278 274 true 143 5587804780182355368799377708272465400037431))
    (finish (stop 139 138 false 139 0))) (fork
    (finish (stop 270 267 true 139 612508260457689234234074293377182780620919))
    (finish (stop 139 138 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 271 275 true 140 868115412292211831897064134788635486060559))
    (finish (stop 139 138 false 139 0)))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 276 275 true 142 3117948654037678389745798893558376773451855))
    (finish (stop 139 137 false 139 0)))) (fork (fork
    (finish (stop 276 274 true 142 3118152120612172624051835380374142189568047))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 274 272 true 141 1735171567241637610656883928875841248821359))
    (finish (stop 139 137 false 139 0))))) (fork (fork (fork
    (finish (stop 286 281 true 147 89430406563131598937286374196262025690087455))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 270 266 true 139 620924974395540935551382363188949602533471))
    (finish (stop 139 137 false 139 0)))) (fork (fork
    (finish (stop 282 278 true 145 22378574038354494958729028978227601307861055))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 270 266 true 139 127))
    (finish (stop 139 137 false 139 0)))))))))).

Theorem result : confirms 445546581992395530695971504563591004024880 0 data=true.
Proof. vm_compute;reflexivity. Qed.
