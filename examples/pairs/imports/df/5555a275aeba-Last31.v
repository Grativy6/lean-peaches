(* The input tree is proposed. The bounds and all equations are checked. *)
From Stdlib Require Import ZArith.
Require Import MixedTail BranchModel AllDigits.
Open Scope Z_scope.

Definition data : plan :=
  bundle 152 152 145 (fork (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 131 128 false 139 0))
    (finish (stop 263 259 true 139 128))) (fork
    (finish (stop 264 262 true 139 546008669178963949203437464844820144980032))
    (finish (stop 133 130 false 139 0)))) (fork (fork
    (finish (stop 267 263 true 140 938976307484456640350221877245572873715744))
    (finish (stop 134 131 false 139 0))) (fork
    (finish (stop 277 273 true 145 22725781159345618828177546575558272369033312))
    (finish (stop 134 131 false 139 0))))) (fork (fork (fork (fork
    (finish (stop 273 275 true 143 5879125918206636407817226317950593804533776))
    (finish (stop 135 132 false 139 0)))
    (finish (stop 135 131 false 139 0))) (fork
    (finish (stop 266 263 true 139 580954792343960230519302367327704177442896))
    (finish (stop 135 131 false 139 0)))) (fork (fork
    (finish (stop 270 266 true 141 1411829447663163625668408312841830571966512))
    (finish (stop 135 131 false 139 0))) (fork
    (finish (stop 268 265 true 140 742900209932206341702446150762443462148208))
    (finish (stop 135 131 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 274 276 true 143 5719411628885135948607726362584741342111752))
    (finish (stop 136 139 false 139 0)))
    (finish (stop 267 267 true 139 136))) (fork
    (finish (stop 267 266 true 139 487999127655930763642481088417746246434888))
    (finish (stop 136 137 false 139 0)))) (fork (fork
    (finish (stop 269 267 true 140 967112122405189444827484149025794173173800))
    (finish (stop 136 136 false 139 0))) (fork
    (finish (stop 269 267 true 140 1088081508939172415033339281480830834180200))
    (finish (stop 136 136 false 139 0))))) (fork (fork (fork
    (finish (stop 277 273 true 144 11161928840582598328592941161275440188358680))
    (finish (stop 136 135 false 139 0))) (fork
    (finish (stop 269 266 true 140 989943518204531628786925473358153122840664))
    (finish (stop 136 135 false 139 0)))) (fork (fork
    (finish (stop 269 266 true 140 898004868433662192891276756295271067942968))
    (finish (stop 136 135 false 139 0))) (fork
    (finish (stop 267 264 true 139 688731510647979450049870205441898859987064))
    (finish (stop 136 135 false 139 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 135 135 false 139 0))
    (finish (stop 267 266 true 139 132))) (fork
    (finish (stop 269 270 true 139 567040787167937409718166514497129996615748)) (fork
    (finish (stop 139 140 false 139 0))
    (finish (stop 276 280 true 142 2975269143993776314312107702497551088535492))))) (fork (fork
    (finish (stop 270 269 true 140 902183770825992729054136572984317259546660))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 270 269 true 140 698627345024272826863162726118813029367908))
    (finish (stop 137 136 false 139 0))))) (fork (fork (fork
    (finish (stop 268 267 true 139 565114739204456335517385813830575927066644))
    (finish (stop 137 135 false 139 0))) (fork
    (finish (stop 268 267 true 139 662037325407683957239198879537911748886612))
    (finish (stop 137 135 false 139 0)))) (fork (fork
    (finish (stop 268 267 true 139 459258305574553663735623264699654107824180))
    (finish (stop 137 135 false 139 0))) (fork
    (finish (stop 268 267 true 139 588433282998032837944040539901385179660404))
    (finish (stop 137 135 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 269 272 true 140 1066117779222384336698195032137441317601292))
    (finish (stop 137 135 false 139 0)))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 268 269 true 139 456872621883785438575059187571288222728268))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 276 275 true 143 5726525184351306006791130698086346083270700))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 276 275 true 143 5866075384997724140582619270113253658722412))
    (finish (stop 137 134 false 139 0))))) (fork (fork (fork
    (finish (stop 268 267 true 139 498828042005050487138901159874552724979740))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 274 271 true 142 3199563905173952820982178083526685436674140))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 270 268 true 140 919515817307680246800680943148764734947388))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 268 267 true 139 631564073005261788188023271393361800462460))
    (finish (stop 137 134 false 139 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 133 131 false 139 0))
    (finish (stop 265 262 true 139 130))) (fork
    (finish (stop 266 265 true 139 563824996027546210853589632054153762046018))
    (finish (stop 135 133 false 139 0)))) (fork (fork
    (finish (stop 269 266 true 140 979203430067474487202901243158871702241314))
    (finish (stop 136 134 false 139 0))) (fork
    (finish (stop 269 266 true 140 984837554659067905016192289664065930788962))
    (finish (stop 136 134 false 139 0))))) (fork (fork (fork
    (finish (stop 272 269 true 141 1799698738220537064801164902336192426541074))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 274 275 true 142 3004639935970553258548118197657583428304978))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 268 266 true 139 540879302515530441830520992293983128387634))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 270 268 true 140 1011170320953501202835384106896463725854834))
    (finish (stop 137 134 false 139 0)))))) (fork (fork (fork (fork
    (finish (stop 141 146 false 139 0)) (fork (fork (fork
    (finish (stop 282 297 true 142 2852927364265148077676932708707944684847242)) (fork
    (finish (stop 280 295 true 140 889386576614573303686009169925870352200842))
    (finish (stop 280 295 true 140 1047795632480610031315239730662247413632138))))
    (finish (stop 146 158 false 139 0)))
    (finish (stop 144 152 false 139 0)))) (fork
    (finish (stop 276 279 true 141 1792888370261816816387388822481129672015946))
    (finish (stop 141 144 false 139 0)))) (fork (fork
    (finish (stop 271 272 true 139 449120820235479884041869696282099261112362))
    (finish (stop 140 142 false 139 0))) (fork
    (finish (stop 275 276 true 141 1469327645196539742825446532170086671712362))
    (finish (stop 140 142 false 139 0))))) (fork (fork (fork
    (finish (stop 272 271 true 140 771211362214014074494433610265506223226906))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 270 270 true 139 469398584332186383883523752553838964375642))
    (finish (stop 139 139 false 139 0)))) (fork (fork
    (finish (stop 272 271 true 140 885921667521714481143194924671819814273082))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 274 274 true 141 1830719134034648933432955387982912977633402))
    (finish (stop 139 139 false 139 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 137 138 false 139 0)) (fork (fork
    (finish (stop 271 276 true 140 1045347431181122959759486794030391945592966))
    (finish (stop 272 277 true 140 835033618966140486321817267903752227282566)))
    (finish (stop 139 142 false 139 0)))) (fork
    (finish (stop 269 268 true 139 692901700090699527129395124495060796702790))
    (finish (stop 138 139 false 139 0)))) (fork (fork
    (finish (stop 271 270 true 140 1106926946543089022055035116827109249515558))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 271 270 true 140 793004455821950833676115944381295429156966))
    (finish (stop 138 138 false 139 0))))) (fork (fork (fork
    (finish (stop 269 266 true 139 636820959521453500797862367719068434169878))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 269 266 true 139 604340405285266844279280676013044119109718))
    (finish (stop 138 137 false 139 0)))) (fork (fork
    (finish (stop 275 272 true 142 2892342863261215455430052437675708029861942))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 269 266 true 139 559254070034562364702056167314111055528054))
    (finish (stop 138 137 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 270 274 true 140 1081598408324625720059660726387785197649934))
    (finish (stop 138 137 false 139 0)))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 271 271 true 140 1100695020245889341167098947469739668013134))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 271 270 true 140 801718670950300374358498886079311649964078))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 277 274 true 143 5664142557101568656575239274008996946641006))
    (finish (stop 138 136 false 139 0))))) (fork (fork (fork
    (finish (stop 269 265 true 139 532359458197630770813273345841641702817822))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 271 269 true 140 832429498946995292610861439195107999875166))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 269 265 true 139 512110110648367180984664605609846307291198))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 273 270 true 141 1785801861601085056255789939801919573721214))
    (finish (stop 138 136 false 139 0))))))))) (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 133 132 false 139 0))
    (finish (stop 265 264 true 139 129))) (fork
    (finish (stop 272 268 true 142 3055398100007374748810587010274934743105601))
    (finish (stop 135 133 false 139 0)))) (fork (fork
    (finish (stop 271 268 true 141 1702358882240665031218081683929747416940577))
    (finish (stop 136 133 false 139 0))) (fork
    (finish (stop 269 267 true 140 721869449834706068518454957848829936795745))
    (finish (stop 136 133 false 139 0))))) (fork (fork (fork (fork
    (finish (stop 277 280 true 144 11544631928910491909775541862821254230179857))
    (finish (stop 137 137 false 139 0)))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 270 267 true 140 701863154966415769100511612590892026691665))
    (finish (stop 137 136 false 139 0)))) (fork (fork
    (finish (stop 270 267 true 140 800192163659725029893264834576298595582001))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 272 268 true 141 1550135054860402611653436563242455601774705))
    (finish (stop 137 136 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 268 271 true 139 559950810669307318934740775822692942534665))
    (finish (stop 138 141 false 139 0)))
    (finish (stop 269 271 true 139 137))) (fork
    (finish (stop 269 270 true 139 604004971392893156208993176409199362441289))
    (finish (stop 138 139 false 139 0)))) (fork (fork
    (finish (stop 279 277 true 144 11222917364311352725630129819405212662628393))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 273 273 true 141 1419951731873661433559179061199702983704681))
    (finish (stop 138 138 false 139 0))))) (fork (fork (fork
    (finish (stop 269 268 true 139 481162374892686489738868504433852495691801))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 273 272 true 141 1466817057754074039018389899562208026689625))
    (finish (stop 138 137 false 139 0)))) (fork (fork
    (finish (stop 269 268 true 139 453741529152748528006030577388384616972345))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 269 268 true 139 628841814069894280480316274533907654770809))
    (finish (stop 138 137 false 139 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 137 139 false 139 0))
    (finish (stop 269 271 true 139 133))) (fork
    (finish (stop 270 271 true 139 510381251137551742310923276190541940785221))
    (finish (stop 139 140 false 139 0)))) (fork (fork (fork
    (finish (stop 277 283 true 141 1583373310797502809225961086281228608340005))
    (finish (stop 274 278 true 139 463896208595540678161804662778633076304677)))
    (finish (stop 142 145 false 139 0))) (fork
    (finish (stop 274 275 true 140 1045116949180054519491390410087788122734693))
    (finish (stop 141 144 false 139 0))))) (fork (fork (fork
    (finish (stop 273 273 true 140 912559518658977594879924667486926297628693))
    (finish (stop 140 139 false 139 0))) (fork
    (finish (stop 275 274 true 141 1475289420722677414367819208440573658660949))
    (finish (stop 140 139 false 139 0)))) (fork (fork
    (finish (stop 273 273 true 140 780229199987621420033206726883941380259893))
    (finish (stop 140 139 false 139 0))) (fork
    (finish (stop 271 271 true 139 565676899710195078199927363029385680519285))
    (finish (stop 140 139 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 271 277 true 139 546681152187488824085104552419948955774989))
    (finish (stop 141 147 false 139 0)))
    (finish (stop 272 275 true 139 141))) (fork
    (finish (stop 272 274 true 139 500955174768799867519513897725658409205837))
    (finish (stop 141 145 false 139 0)))) (fork (fork
    (finish (stop 280 280 true 143 5587712371863623708784600368450058521149485))
    (finish (stop 141 144 false 139 0))) (fork
    (finish (stop 274 275 true 140 738196528977247075493070888259788294062189))
    (finish (stop 141 144 false 139 0))))) (fork (fork (fork
    (finish (stop 281 284 true 142 3201672915882833849759342031169241558810653)) (fork (fork (fork (fork (fork (fork
    (finish (stop 150 159 false 139 0))
    (finish (stop 278 293 true 140 891093163984791061391943009127182008049821)))
    (finish (stop 149 158 false 139 0)))
    (finish (stop 148 154 false 139 0)))
    (finish (stop 147 153 false 139 0)))
    (finish (stop 146 151 false 139 0)))
    (finish (stop 145 150 false 139 0)))) (fork
    (finish (stop 274 276 true 139 618275622427509940355373310653817084182621))
    (finish (stop 143 146 false 139 0)))) (fork (fork
    (finish (stop 275 276 true 140 1092604823691420296077249264463189756608573))
    (finish (stop 142 144 false 139 0))) (fork
    (finish (stop 275 276 true 140 721398617872389542542354167755348608286845))
    (finish (stop 142 144 false 139 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 136 136 false 139 0))
    (finish (stop 268 268 true 139 131))) (fork
    (finish (stop 271 271 true 140 789082627435303043747222310890945046904899))
    (finish (stop 138 137 false 139 0)))) (fork (fork
    (finish (stop 273 273 true 140 1139207778360376478997397423763618388770851))
    (finish (stop 140 141 false 139 0))) (fork (fork (fork (fork (fork
    (finish (stop 278 287 true 142 2996542620995685805142733482072169127084131))
    (finish (stop 273 282 true 139 607660779180143343187218364861790491478115)))
    (finish (stop 144 151 false 139 0)))
    (finish (stop 143 149 false 139 0)))
    (finish (stop 142 145 false 139 0)))
    (finish (stop 141 143 false 139 0))))) (fork (fork (fork
    (finish (stop 274 271 true 141 1555617409406452166100539495830181252169747))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 276 277 true 142 2862818015935775913794094596245573980913747))
    (finish (stop 139 139 false 139 0)))) (fork (fork
    (finish (stop 270 268 true 139 528070530128726355888763190699003236843571))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 274 271 true 141 1798519915064755131327733565754681910624371))
    (finish (stop 139 139 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 269 273 true 139 509445727960598545240560918195374713069579))
    (finish (stop 139 143 false 139 0)))
    (finish (stop 270 271 true 139 139))) (fork
    (finish (stop 272 272 true 140 902255243552943745002063664363210574659659))
    (finish (stop 139 141 false 139 0)))) (fork (fork
    (finish (stop 270 269 true 139 572977957151611057790450483619856339959851))
    (finish (stop 139 140 false 139 0))) (fork
    (finish (stop 272 271 true 140 723477281227547941295849552533803264639083))
    (finish (stop 139 140 false 139 0))))) (fork (fork (fork
    (finish (stop 276 274 true 142 2989549346252237775947000428568676407443483))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 272 270 true 140 929711864411030360712087748864779384520795))
    (finish (stop 139 139 false 139 0)))) (fork (fork
    (finish (stop 270 268 true 139 636378357770675837565381417172569717473339))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 270 268 true 139 490006608366151387387259434701746224496763))
    (finish (stop 139 139 false 139 0))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 269 272 true 139 648591693073610914009861965017808053982215))
    (finish (stop 139 142 false 139 0)))
    (finish (stop 270 270 true 139 135))) (fork
    (finish (stop 274 273 true 141 1548842483732249727291264524412553816703047))
    (finish (stop 139 140 false 139 0)))) (fork (fork
    (finish (stop 274 272 true 141 1549717874230523909998568323994081638219815))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 272 271 true 140 713258373703234132388414968013228485902439))
    (finish (stop 139 139 false 139 0))))) (fork (fork (fork
    (finish (stop 274 271 true 141 1477092178448562493244228569410119183368215))
    (finish (stop 139 138 false 139 0))) (fork
    (finish (stop 270 267 true 139 451709679483250381403364877970620177973335))
    (finish (stop 139 138 false 139 0)))) (fork (fork
    (finish (stop 272 270 true 140 795090072657592863109182743095032487608375))
    (finish (stop 139 138 false 139 0))) (fork
    (finish (stop 272 270 true 140 812594292207201050750538562547062488957047))
    (finish (stop 139 138 false 139 0)))))) (fork (fork (fork (fork
    (finish (stop 270 266 true 139 627428243241948734097872618935903479398415))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 270 266 true 139 464123480214233946387389389253596839673935))
    (finish (stop 139 137 false 139 0)))) (fork (fork
    (finish (stop 274 272 true 141 1724120783501603021804338564077931596873775))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 270 266 true 139 513858275522515917810645348591416727568495))
    (finish (stop 139 137 false 139 0))))) (fork (fork (fork
    (finish (stop 270 266 true 139 506567781505430236885744133530801840062495))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 276 273 true 142 2953578871736867478724273504429248243302495))
    (finish (stop 139 137 false 139 0)))) (fork (fork
    (finish (stop 282 278 true 145 22445475444371980226896650780333687774904383))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 270 266 true 139 127))
    (finish (stop 139 137 false 139 0)))))))))).

Theorem result : confirms 445546581992395530695971504563591004024910 0 data=true.
Proof. vm_compute;reflexivity. Qed.
