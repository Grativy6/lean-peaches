(* The input tree is proposed. The bounds and all equations are checked. *)
From Stdlib Require Import ZArith.
Require Import MixedTail BranchModel AllDigits.
Open Scope Z_scope.

Definition data : plan :=
  bundle 152 152 146 (fork (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 131 128 false 139 0))
    (finish (stop 263 259 true 139 128))) (fork
    (finish (stop 264 262 true 139 597977735373533396336946538458821177638976))
    (finish (stop 133 130 false 139 0)))) (fork (fork
    (finish (stop 269 265 true 141 1587478211842068314311611843418724218437664))
    (finish (stop 134 131 false 139 0))) (fork
    (finish (stop 265 262 true 139 503881252769949722140419491158118769885280))
    (finish (stop 134 131 false 139 0))))) (fork (fork (fork
    (finish (stop 266 263 true 139 464150933159709169323401152099192849563664))
    (finish (stop 135 131 false 139 0))) (fork
    (finish (stop 268 265 true 140 766938986278652048060915918898486090661968))
    (finish (stop 135 131 false 139 0)))) (fork (fork
    (finish (stop 270 266 true 141 1708589026105280989572083502044801656684592))
    (finish (stop 135 131 false 139 0))) (fork
    (finish (stop 266 263 true 139 518898708082532318800696584963999794200688))
    (finish (stop 135 131 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 266 269 true 139 687165401283060535714932698647970922885128))
    (finish (stop 136 139 false 139 0)))
    (finish (stop 267 267 true 139 136))) (fork
    (finish (stop 269 268 true 140 1047599927071613202382007034996758916628552))
    (finish (stop 136 137 false 139 0)))) (fork (fork
    (finish (stop 269 267 true 140 966366595850152655271578622294831713484840))
    (finish (stop 136 136 false 139 0))) (fork
    (finish (stop 269 267 true 140 1104037707184886584146850180286333308633192))
    (finish (stop 136 136 false 139 0))))) (fork (fork (fork
    (finish (stop 273 270 true 142 2919969041180491820854710243738913731510296))
    (finish (stop 136 135 false 139 0))) (fork
    (finish (stop 275 271 true 143 5971018431505785467092197494429307155513432))
    (finish (stop 136 135 false 139 0)))) (fork (fork
    (finish (stop 269 266 true 140 875801325439032285521468827891302876053560))
    (finish (stop 136 135 false 139 0))) (fork
    (finish (stop 271 267 true 141 1529909521676539331731332235013229878706296))
    (finish (stop 136 135 false 139 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 135 135 false 139 0))
    (finish (stop 267 266 true 139 132))) (fork (fork
    (finish (stop 269 272 true 139 545319034766479837852427517526078159585348))
    (finish (stop 272 275 true 140 993665717082109834051089545295284025035076)))
    (finish (stop 138 139 false 139 0)))) (fork (fork
    (finish (stop 270 269 true 140 1074117360035892235384621175020411626192932))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 276 276 true 143 5659373083904077788248129448021042189566052))
    (finish (stop 137 136 false 139 0))))) (fork (fork (fork
    (finish (stop 268 267 true 139 664700731817938568916576219097982195204116))
    (finish (stop 137 135 false 139 0))) (fork
    (finish (stop 282 281 true 146 44893271594936177513408387874574248102068308))
    (finish (stop 137 135 false 139 0)))) (fork (fork
    (finish (stop 268 267 true 139 673108936847610684819771288842816609845300))
    (finish (stop 137 135 false 139 0))) (fork
    (finish (stop 268 267 true 139 633988584869573474740199815471313148969076))
    (finish (stop 137 135 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 267 264 true 139 493705928867773455365432426643704865193996))
    (finish (stop 137 135 false 139 0)))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 272 272 true 141 1664495125710462943362059313495011758178380))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 268 268 true 139 593829183673027629019831031525827938353196))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 276 275 true 143 5737529234748853861918258461807074770681964))
    (finish (stop 137 134 false 139 0))))) (fork (fork (fork
    (finish (stop 268 267 true 139 584503984198220231100642770012990072684572))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 268 267 true 139 540454438629523906721815127176460200050780))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 270 268 true 140 872260023164499441168793406238050683453500))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 270 268 true 140 1001791288215242836436174844279125614526588))
    (finish (stop 137 134 false 139 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 133 131 false 139 0))
    (finish (stop 265 262 true 139 130))) (fork
    (finish (stop 266 265 true 139 540448444400660229684034548608481225605186))
    (finish (stop 135 133 false 139 0)))) (fork (fork
    (finish (stop 277 274 true 144 11572503700610835068648455334964954618920994))
    (finish (stop 136 134 false 139 0))) (fork
    (finish (stop 271 268 true 141 1745841114534822210912625401955985060266082))
    (finish (stop 136 134 false 139 0))))) (fork (fork (fork
    (finish (stop 268 266 true 139 462622675558149701581732000300148655652882))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 270 268 true 140 1087200171973053943839228072822368624443474))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 268 266 true 139 677259243908874326121581944205794137342002))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 268 266 true 139 594122378819992277880068834119385054445682))
    (finish (stop 137 134 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 274 280 true 141 1552082053767225272045965304263705362410506))
    (finish (stop 140 145 false 139 0)))
    (finish (stop 271 274 true 139 138))) (fork
    (finish (stop 271 273 true 139 454434285249442556355244079537589908930634))
    (finish (stop 140 143 false 139 0)))) (fork (fork
    (finish (stop 273 275 true 139 566135834545671566463823903387164256239658)) (fork (fork
    (finish (stop 144 149 false 139 0))
    (finish (stop 276 283 true 140 847521131953901505408192071638284650170026)))
    (finish (stop 143 147 false 139 0)))) (fork
    (finish (stop 276 278 true 141 1755218345221552112068220837707940911644778))
    (finish (stop 141 143 false 139 0))))) (fork (fork (fork
    (finish (stop 276 275 true 142 3123879630475810688613907041827160634425370))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 270 270 true 139 475648220900712690227508236037698348908634))
    (finish (stop 139 139 false 139 0)))) (fork (fork
    (finish (stop 278 277 true 143 5688701954605427411364901792911253957509178))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 272 271 true 140 879289636123704989589359985603689058402426))
    (finish (stop 139 139 false 139 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 137 138 false 139 0)) (fork
    (finish (stop 269 271 true 139 134))
    (finish (stop 270 274 true 139 584843544267997995043665844282627862697350)))) (fork
    (finish (stop 271 271 true 140 804865636337848297644606292265855176671302))
    (finish (stop 138 139 false 139 0)))) (fork (fork
    (finish (stop 273 271 true 141 1747227084871771227779407194290474371252262))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 269 267 true 139 561251109185030381331524145557646289666150))
    (finish (stop 138 138 false 139 0))))) (fork (fork (fork
    (finish (stop 271 269 true 140 1068898134078372937472124441823742500274198))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 269 266 true 139 568915593189427428577548327284236804423766))
    (finish (stop 138 137 false 139 0)))) (fork (fork
    (finish (stop 275 272 true 142 2968631368534205629342683852062434812493878))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 273 270 true 141 1578144547187582358927265585616683022680182))
    (finish (stop 138 137 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 270 274 true 140 737869277800082820196772015264233902505998))
    (finish (stop 138 137 false 139 0)))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 279 278 true 144 11198067413050365999762414122183530637164622))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 269 265 true 139 597920291067694609655826485440961857978414))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 269 265 true 139 574928991174855985133274312072467018940526))
    (finish (stop 138 136 false 139 0))))) (fork (fork (fork
    (finish (stop 271 269 true 140 1006504284134374615259928510167789326041118))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 273 270 true 141 1471911541326401734720383730159403606736990))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 271 269 true 140 767811737175792339864698069936793047793726))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 269 265 true 139 609786001522321726526367296517728634929278))
    (finish (stop 138 136 false 139 0))))))))) (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 133 132 false 139 0))
    (finish (stop 265 264 true 139 129))) (fork
    (finish (stop 266 264 true 139 686285506082507228041205235412667690123329))
    (finish (stop 135 133 false 139 0)))) (fork (fork
    (finish (stop 267 265 true 139 458138683776324065535084940196229689638945))
    (finish (stop 136 133 false 139 0))) (fork
    (finish (stop 271 268 true 141 1600600176090927544875371210200337044471905))
    (finish (stop 136 133 false 139 0))))) (fork (fork (fork (fork
    (finish (stop 275 278 true 143 5846922299822290970557052474628239877210129))
    (finish (stop 137 137 false 139 0)))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 280 278 true 145 22565738613314138841207409240768423785398353))
    (finish (stop 137 136 false 139 0)))) (fork (fork
    (finish (stop 272 268 true 141 1418057694346612445428097144551880530067505))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 268 265 true 139 669771402516103410038770301534060024954993))
    (finish (stop 137 136 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 268 271 true 139 627572915372527685540116975238122102919177))
    (finish (stop 138 141 false 139 0)))
    (finish (stop 269 271 true 139 137))) (fork
    (finish (stop 269 270 true 139 468259966285575841291869843741121823375433))
    (finish (stop 138 139 false 139 0)))) (fork (fork
    (finish (stop 271 270 true 140 824608678628975385154137888904967689863209))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 269 269 true 139 530110206228104796566566830345846261809257))
    (finish (stop 138 138 false 139 0))))) (fork (fork (fork
    (finish (stop 271 269 true 140 1061428915542145048671978310701443828416537))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 271 269 true 140 717978333841145686122274774594910827839577))
    (finish (stop 138 137 false 139 0)))) (fork (fork
    (finish (stop 273 272 true 141 1804813542860939580747177171490510404059193))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 269 268 true 139 451894983271006279479361478669388184813689))
    (finish (stop 138 137 false 139 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 137 139 false 139 0))
    (finish (stop 269 271 true 139 133))) (fork
    (finish (stop 276 275 true 142 2978716350201232731430540739424429008748613))
    (finish (stop 139 140 false 139 0)))) (fork (fork (fork
    (finish (stop 275 279 true 140 892002350741505527699362354617286595182629))
    (finish (stop 274 278 true 139 677324390679055928138372881234493679799077)))
    (finish (stop 142 145 false 139 0))) (fork
    (finish (stop 278 280 true 142 2875582840942614902068553114089016151507045))
    (finish (stop 141 144 false 139 0))))) (fork (fork (fork
    (finish (stop 275 274 true 141 1644534409187867432155598152039883541053461))
    (finish (stop 140 139 false 139 0))) (fork
    (finish (stop 271 271 true 139 693287053907436158040804763616341351465045))
    (finish (stop 140 139 false 139 0)))) (fork (fork
    (finish (stop 271 271 true 139 590526416556106094663651226070953381330997))
    (finish (stop 140 139 false 139 0))) (fork
    (finish (stop 271 271 true 139 511976088680484476934613557794059759648885))
    (finish (stop 140 139 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 276 281 true 141 1560880820164335825038370041573731953274893))
    (finish (stop 142 148 false 139 0)))
    (finish (stop 273 278 true 139 141))) (fork
    (finish (stop 273 277 true 139 599314322677718877887466694241882902364237))
    (finish (stop 142 146 false 139 0)))) (fork (fork
    (finish (stop 281 285 true 142 3060146821296834733540831879652819834241069)) (fork (fork (fork (fork (fork (fork
    (finish (stop 150 160 false 139 0))
    (finish (stop 278 294 true 140 891093163984791061391943009127182008049837)))
    (finish (stop 149 159 false 139 0)))
    (finish (stop 148 155 false 139 0)))
    (finish (stop 147 154 false 139 0)))
    (finish (stop 146 152 false 139 0)))
    (finish (stop 145 151 false 139 0)))) (fork
    (finish (stop 276 278 true 140 898334254079250542454941851869782279716973))
    (finish (stop 143 147 false 139 0))))) (fork (fork (fork
    (finish (stop 272 272 true 139 470654850286268419214280347506647576346653))
    (finish (stop 141 143 false 139 0))) (fork
    (finish (stop 272 272 true 139 483035984574800731150812220798416292151389))
    (finish (stop 141 143 false 139 0)))) (fork (fork
    (finish (stop 274 274 true 140 768896616880839909888146341704579931963453))
    (finish (stop 141 143 false 139 0))) (fork
    (finish (stop 278 278 true 142 3103375186318958786785976419777726088478845))
    (finish (stop 141 143 false 139 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 136 136 false 139 0))
    (finish (stop 268 268 true 139 131))) (fork
    (finish (stop 275 276 true 142 3000120530087857755377043599306300980199491))
    (finish (stop 138 137 false 139 0)))) (fork (fork (fork (fork
    (finish (stop 272 277 true 139 589542916582806104717731748469567488262179))
    (finish (stop 275 282 true 140 706062133909246313375178591153998652062243)))
    (finish (stop 142 145 false 139 0)))
    (finish (stop 141 143 false 139 0))) (fork
    (finish (stop 271 272 true 139 566245753961977623431773275923084159746147))
    (finish (stop 140 141 false 139 0))))) (fork (fork (fork
    (finish (stop 270 268 true 139 596932057711384001442227882178197078409235))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 278 278 true 143 5609441215170047229596647550041160924790867))
    (finish (stop 139 139 false 139 0)))) (fork (fork
    (finish (stop 274 271 true 141 1699596834678180489308455856390006720430131))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 272 270 true 140 834095884267017849910630545554157342818419))
    (finish (stop 139 139 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 271 275 true 140 1045899755403535383160839613511253092122635))
    (finish (stop 139 143 false 139 0)))
    (finish (stop 270 271 true 139 139))) (fork
    (finish (stop 270 270 true 139 559630092759773617328196793456318239211595))
    (finish (stop 139 141 false 139 0)))) (fork (fork
    (finish (stop 272 271 true 140 1049009931636422231484106827764357174132779))
    (finish (stop 139 140 false 139 0))) (fork
    (finish (stop 272 271 true 140 1015294416963923377445552281276866029944939))
    (finish (stop 139 140 false 139 0))))) (fork (fork (fork
    (finish (stop 270 268 true 139 510382263663789770564419425439980598591515))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 272 270 true 140 1136833563793792470439746822193663411486811))
    (finish (stop 139 139 false 139 0)))) (fork (fork
    (finish (stop 276 274 true 142 3042403851689365005720391112632571111931963))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 280 277 true 144 11477043671509412495692698759458678235988091))
    (finish (stop 139 139 false 139 0))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 271 275 true 140 726997560696947045691882794304072736290823))
    (finish (stop 139 142 false 139 0)))
    (finish (stop 270 270 true 139 135))) (fork
    (finish (stop 270 269 true 139 597254693095391308252965863438471489650759))
    (finish (stop 139 140 false 139 0)))) (fork (fork
    (finish (stop 272 271 true 140 988838638858144951933035181428084370833447))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 270 268 true 139 641060015499586924766116526666048631472231))
    (finish (stop 139 139 false 139 0))))) (fork (fork (fork
    (finish (stop 272 270 true 140 738920294446107684585584564661833504391191))
    (finish (stop 139 138 false 139 0))) (fork
    (finish (stop 276 273 true 142 2970796994169610665148677746417630483316823))
    (finish (stop 139 138 false 139 0)))) (fork (fork
    (finish (stop 272 270 true 140 1137378731191983409135984273247483138670647))
    (finish (stop 139 138 false 139 0))) (fork
    (finish (stop 270 267 true 139 568952117491809110910762343625916449554551))
    (finish (stop 139 138 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 271 275 true 140 790500050552415440692042051501366590308367))
    (finish (stop 139 138 false 139 0)))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 272 272 true 140 1095813598350093062398779121200355361161295))
    (finish (stop 139 137 false 139 0)))) (fork (fork
    (finish (stop 274 272 true 141 1789583513528862635444510544276160902070319))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 270 266 true 139 461151727033652433618263591037180504440943))
    (finish (stop 139 137 false 139 0))))) (fork (fork (fork
    (finish (stop 270 266 true 139 537898902747577021767688439411087232729119))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 272 270 true 140 967218933373600504776813789926762718691423))
    (finish (stop 139 137 false 139 0)))) (fork (fork
    (finish (stop 272 270 true 140 1029024563691165398109601534193333390278719))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 270 266 true 139 127))
    (finish (stop 139 137 false 139 0)))))))))).

Theorem result : confirms 445546581992395530695971504563591004024918 0 data=true.
Proof. vm_compute;reflexivity. Qed.
