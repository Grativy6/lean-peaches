(* The input tree is proposed. The bounds and all equations are checked. *)
From Stdlib Require Import ZArith.
Require Import MixedTail BranchModel AllDigits.
Open Scope Z_scope.

Definition data : plan :=
  bundle 150 150 145 (fork (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 131 128 false 139 0))
    (finish (stop 263 259 true 139 128))) (fork
    (finish (stop 270 266 true 142 3185981318123024499173317062697601673986112))
    (finish (stop 133 130 false 139 0)))) (fork (fork
    (finish (stop 265 262 true 139 487855501506082743539222170943838819975200))
    (finish (stop 134 131 false 139 0))) (fork
    (finish (stop 269 265 true 141 1643531272145829290770107656110849973551200))
    (finish (stop 134 131 false 139 0))))) (fork (fork (fork (fork
    (finish (stop 273 275 true 143 5983885971415416678863326774200974179303440))
    (finish (stop 135 132 false 139 0)))
    (finish (stop 135 131 false 139 0))) (fork
    (finish (stop 266 263 true 139 550575518256943543180194467270363638136912))
    (finish (stop 135 131 false 139 0)))) (fork (fork
    (finish (stop 268 265 true 140 872126214892654106302947216924361902522416))
    (finish (stop 135 131 false 139 0))) (fork
    (finish (stop 266 263 true 139 511194502618962946401346119242614917038192))
    (finish (stop 135 131 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 266 269 true 139 590642757273011742092054766177410414290952))
    (finish (stop 136 139 false 139 0)))
    (finish (stop 267 267 true 139 136))) (fork
    (finish (stop 267 266 true 139 681096217484140864366673867156952551784520))
    (finish (stop 136 137 false 139 0)))) (fork (fork
    (finish (stop 269 267 true 140 1102015012775757688520678457284669791535144))
    (finish (stop 136 136 false 139 0))) (fork
    (finish (stop 267 265 true 139 620299125355827552906544933082302341185640))
    (finish (stop 136 136 false 139 0))))) (fork (fork (fork
    (finish (stop 269 266 true 140 1084804106721508327890787888519837336469528))
    (finish (stop 136 135 false 139 0))) (fork
    (finish (stop 267 264 true 139 534009488391496088735189560795093801107544))
    (finish (stop 136 135 false 139 0)))) (fork (fork
    (finish (stop 267 264 true 139 626889575539969683626837740922411100930104))
    (finish (stop 136 135 false 139 0))) (fork
    (finish (stop 271 267 true 141 1510173144395124900850456507782187322441848))
    (finish (stop 136 135 false 139 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 136 138 false 139 0)) (fork
    (finish (stop 268 272 true 139 132))
    (finish (stop 277 280 true 143 5591813861109002840977077825671064799449476)))) (fork
    (finish (stop 274 273 true 142 3026662806637554623077240509697551518138436))
    (finish (stop 137 137 false 139 0)))) (fork (fork
    (finish (stop 268 268 true 139 630105578825400918602035317088486950961188))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 272 271 true 141 1836938474351210130451797205715485261299812))
    (finish (stop 137 136 false 139 0))))) (fork (fork (fork
    (finish (stop 268 267 true 139 634301064698429670516918337697837731545108))
    (finish (stop 137 135 false 139 0))) (fork
    (finish (stop 270 268 true 140 769844211256067415946450497009064437874772))
    (finish (stop 137 135 false 139 0)))) (fork (fork
    (finish (stop 268 267 true 139 681760291213137389821874471799479561355316))
    (finish (stop 137 135 false 139 0))) (fork
    (finish (stop 270 268 true 140 903662360654417207034924191860989456547956))
    (finish (stop 137 135 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 271 273 true 141 1520656909286542729810314942020365850050572))
    (finish (stop 137 135 false 139 0)))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 270 270 true 140 1016825013441757925372186703323081914449996))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 268 268 true 139 671455304330600436081780707780674839380012))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 276 275 true 143 5684285013535695379255287114296955148173420))
    (finish (stop 137 134 false 139 0))))) (fork (fork (fork
    (finish (stop 268 267 true 139 605444262472472263523542545021478457311260))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 268 267 true 139 508828931832466458874629139143872131104860))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 270 268 true 140 943624250660854635166691956009930787389500))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 270 268 true 140 784010573385842219819615095522793959194748))
    (finish (stop 137 134 false 139 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 135 135 false 139 0))
    (finish (stop 267 267 true 139 130))) (fork
    (finish (stop 268 268 true 139 601539556581102622444292282476331532288066))
    (finish (stop 137 136 false 139 0)))) (fork (fork
    (finish (stop 272 272 true 140 736565281072710924908891579800167682932770))
    (finish (stop 139 140 false 139 0))) (fork
    (finish (stop 277 278 true 142 2899161016558744522332551869475524291068002)) (fork
    (finish (stop 141 143 false 139 0))
    (finish (stop 272 275 true 139 509275746889044648908455758126525980017122)))))) (fork (fork (fork
    (finish (stop 271 269 true 140 899418165072792243528380633284429286998034))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 273 270 true 141 1777580471111057352931077503359005528948818))
    (finish (stop 138 138 false 139 0)))) (fork (fork
    (finish (stop 269 267 true 139 655271062340239837860762863265898886594610))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 277 276 true 143 5830132229224202649806879762323860466172018))
    (finish (stop 138 138 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 268 272 true 139 631647061528941265859753174804676864196618))
    (finish (stop 138 142 false 139 0)))
    (finish (stop 269 270 true 139 138))) (fork
    (finish (stop 271 271 true 140 1118121693277233049731597682849513377628234))
    (finish (stop 138 140 false 139 0)))) (fork (fork
    (finish (stop 269 268 true 139 689517329650803881139712315294456645419050))
    (finish (stop 138 139 false 139 0))) (fork
    (finish (stop 273 271 true 141 1808521275735290048027187979540055025778794))
    (finish (stop 138 139 false 139 0))))) (fork (fork (fork
    (finish (stop 273 270 true 141 1765804719388744028661121200463469778829338))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 271 269 true 140 712415733813742122847504290578230589522010))
    (finish (stop 138 138 false 139 0)))) (fork (fork
    (finish (stop 271 269 true 140 817951286035763675802725125665493650243642))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 273 270 true 141 1415574646391104008007638366916155759657082))
    (finish (stop 138 138 false 139 0))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 272 275 true 141 1572987516669963625669263749883640408248838))
    (finish (stop 138 141 false 139 0)))
    (finish (stop 269 269 true 139 134))) (fork
    (finish (stop 269 268 true 139 472777855722451121979539981696551167721542))
    (finish (stop 138 139 false 139 0)))) (fork (fork
    (finish (stop 271 270 true 140 972584559669641670661595800138382456127526))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 269 267 true 139 659043777110926222127016627370381742702694))
    (finish (stop 138 138 false 139 0))))) (fork (fork (fork
    (finish (stop 269 266 true 139 640154578041805484924625927955855349645334))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 271 269 true 140 1016241270447170825488635488220888667521110))
    (finish (stop 138 137 false 139 0)))) (fork (fork
    (finish (stop 271 269 true 140 888622418335527187722570764182826971562038))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 271 269 true 140 774312525928595473610908919210988565168246))
    (finish (stop 138 137 false 139 0)))))) (fork (fork (fork (fork
    (finish (stop 269 265 true 139 648118201913405899622024976647131407056910))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 271 271 true 140 1058424507903495865987747242650799746056270))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 269 265 true 139 663974614960386424675445485745303044751406))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 271 270 true 140 767938877688806802000335164356944312926318))
    (finish (stop 138 136 false 139 0))))) (fork (fork (fork
    (finish (stop 275 272 true 142 3138531063406095449865479263536459942985758))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 275 272 true 142 2891504407744662400893578599072943302508638))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 273 270 true 141 1634755406497809086269030063163541236482110))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 271 269 true 140 1045347431181122959759486794030391945592958))
    (finish (stop 138 136 false 139 0))))))))) (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 135 135 false 139 0))
    (finish (stop 267 267 true 139 129))) (fork
    (finish (stop 272 270 true 141 1472191116043967080360390106564574700372033))
    (finish (stop 137 138 false 139 0)))) (fork (fork
    (finish (stop 269 269 true 139 557193885366669394595562314077869554270241))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 275 275 true 142 2894951375794420398937766680404423480442977))
    (finish (stop 138 138 false 139 0))))) (fork (fork (fork (fork
    (finish (stop 272 272 true 140 784344147359796622817911942899612401532945))
    (finish (stop 140 141 false 139 0)))
    (finish (stop 140 140 false 139 0))) (fork
    (finish (stop 271 271 true 139 594468404757224179636111734897472373260369))
    (finish (stop 140 140 false 139 0)))) (fork (fork
    (finish (stop 284 285 true 145 22615566870051843151253811986977776660906033))
    (finish (stop 141 143 false 139 0))) (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 275 291 true 140 870325229058788063315599397240224488620145))
    (finish (stop 276 291 true 140 891093163984791061391943009127182008049777)))
    (finish (stop 147 161 false 139 0)))
    (finish (stop 146 158 false 139 0)))
    (finish (stop 145 156 false 139 0)))
    (finish (stop 144 149 false 139 0)))
    (finish (stop 143 147 false 139 0)))
    (finish (stop 142 144 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 275 279 true 142 2833337360232940756143864800143395473416201))
    (finish (stop 139 143 false 139 0)))
    (finish (stop 270 272 true 139 137))) (fork
    (finish (stop 270 271 true 139 537634053455031097230399666774930513461321))
    (finish (stop 139 141 false 139 0)))) (fork (fork
    (finish (stop 270 270 true 139 583012616277430999604717172440354391064617))
    (finish (stop 139 140 false 139 0))) (fork
    (finish (stop 270 270 true 139 596089179331630402307135157884922993049705))
    (finish (stop 139 140 false 139 0))))) (fork (fork (fork
    (finish (stop 270 269 true 139 580815816533187736645439170029791077203993))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 270 269 true 139 551476815521891167060428806663793358667865))
    (finish (stop 139 139 false 139 0)))) (fork (fork
    (finish (stop 274 273 true 141 1574098931968480546239993052391885758267449))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 270 269 true 139 468228536883211325725603459826113058963577))
    (finish (stop 139 139 false 139 0))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 138 141 false 139 0)) (fork (fork
    (finish (stop 141 147 false 139 0))
    (finish (stop 270 278 true 139 513796947554100111581140344663030620472581)))
    (finish (stop 140 143 false 139 0))))
    (finish (stop 270 272 true 139 133))) (fork
    (finish (stop 272 272 true 140 1049312109043801824348238254463226761707589))
    (finish (stop 139 140 false 139 0)))) (fork (fork
    (finish (stop 270 270 true 139 558308558691215921445832404077971450626085))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 278 278 true 143 5644400511130058920296300098608586964336741))
    (finish (stop 139 139 false 139 0))))) (fork (fork (fork
    (finish (stop 274 272 true 141 1505553090994624984111214625799219215073301))
    (finish (stop 139 138 false 139 0))) (fork
    (finish (stop 276 273 true 142 2894059698096610917934063305247247260713045))
    (finish (stop 139 138 false 139 0)))) (fork (fork
    (finish (stop 272 270 true 140 742409822284229780827911727969520693805109))
    (finish (stop 139 138 false 139 0))) (fork
    (finish (stop 270 269 true 139 466442054456876398792420743137096275853429))
    (finish (stop 139 138 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 269 274 true 139 479494779506164910386494691525105228316685))
    (finish (stop 139 138 false 139 0)))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 276 275 true 142 2902164152646373015530523965248451110764621))
    (finish (stop 139 137 false 139 0)))) (fork (fork
    (finish (stop 272 271 true 140 762421148001459198969410162295945704767533))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 272 271 true 140 1130009285302653713994412525217297792499821))
    (finish (stop 139 137 false 139 0))))) (fork (fork (fork
    (finish (stop 270 269 true 139 612288485803020002812500881386236679290909))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 280 277 true 144 11581085626263153904314425597369722995736669))
    (finish (stop 139 137 false 139 0)))) (fork (fork
    (finish (stop 270 269 true 139 452367420827445125905023586481015382605885))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 270 269 true 139 522673715590561479879743397015195972796541))
    (finish (stop 139 137 false 139 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 137 138 false 139 0))
    (finish (stop 269 270 true 139 131))) (fork
    (finish (stop 273 274 true 140 861345904924259605087887693378649044549699)) (fork (fork (fork (fork
    (finish (stop 144 149 false 139 0))
    (finish (stop 272 281 true 139 475913475271217630035099951648182702733507)))
    (finish (stop 143 148 false 139 0)))
    (finish (stop 142 145 false 139 0)))
    (finish (stop 141 144 false 139 0))))) (fork (fork
    (finish (stop 270 269 true 139 645737269129812663741779781403793313234979))
    (finish (stop 139 140 false 139 0))) (fork
    (finish (stop 274 272 true 141 1642720842388480768781723640477562282442851))
    (finish (stop 139 140 false 139 0))))) (fork (fork (fork
    (finish (stop 270 268 true 139 646966037948794765609970029209752583536659))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 274 271 true 141 1650309272232527021992772419402537430417491))
    (finish (stop 139 139 false 139 0)))) (fork (fork
    (finish (stop 270 268 true 139 557398402487261206588771478203375386886195))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 270 268 true 139 460933733642343707415107366679294527930483))
    (finish (stop 139 139 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 273 276 true 141 1730251886710290840127733894177123993550859))
    (finish (stop 139 143 false 139 0)))
    (finish (stop 270 271 true 139 139))) (fork
    (finish (stop 272 272 true 140 726172137497510213940254964582056498036811))
    (finish (stop 139 141 false 139 0)))) (fork (fork
    (finish (stop 270 269 true 139 566643863366932683400755523749575636549675))
    (finish (stop 139 140 false 139 0))) (fork
    (finish (stop 272 271 true 140 885347426560995270565634973305034193764459))
    (finish (stop 139 140 false 139 0))))) (fork (fork (fork
    (finish (stop 270 268 true 139 657539882830512085745748555227082853974043))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 270 268 true 139 524375148108153365520851184872564312768603))
    (finish (stop 139 139 false 139 0)))) (fork (fork
    (finish (stop 274 271 true 141 1591273011309618534797907242731505658626107))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 272 270 true 140 740454430419962096496303145771527628128379))
    (finish (stop 139 139 false 139 0))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 269 272 true 139 658929946349240327730154002267540513035271))
    (finish (stop 139 142 false 139 0)))
    (finish (stop 270 270 true 139 135))) (fork
    (finish (stop 272 272 true 140 698923854357300696637482249206780202582087))
    (finish (stop 139 140 false 139 0)))) (fork (fork
    (finish (stop 272 271 true 140 942080090025640344237192747509692151889959))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 270 268 true 139 463528350344037853455222198347487456002151))
    (finish (stop 139 139 false 139 0))))) (fork (fork (fork
    (finish (stop 270 267 true 139 676353302386199910572646160152678673416215))
    (finish (stop 139 138 false 139 0))) (fork
    (finish (stop 272 270 true 140 925460504355992648786458972054898643828823))
    (finish (stop 139 138 false 139 0)))) (fork (fork
    (finish (stop 272 270 true 140 1125752155392834223041318329644007127253047))
    (finish (stop 139 138 false 139 0))) (fork
    (finish (stop 274 271 true 141 1495541002617524546921531399662621289349239))
    (finish (stop 139 138 false 139 0)))))) (fork (fork (fork (fork
    (finish (stop 270 266 true 139 522367528858201561172878742936544645480463))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 272 272 true 140 1107809170802755389133478546477596031320143))
    (finish (stop 139 137 false 139 0)))) (fork (fork
    (finish (stop 274 272 true 141 1416029055217780600255385786557281129725999))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 276 274 true 142 3043190401125809365892637843702352646766703))
    (finish (stop 139 137 false 139 0))))) (fork (fork (fork
    (finish (stop 272 270 true 140 831260246760089425298729561258819661594655))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 270 266 true 139 587603307731586384157722419868345196085343))
    (finish (stop 139 137 false 139 0)))) (fork (fork
    (finish (stop 270 266 true 139 682502976169435478170335358170504200454207))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 270 266 true 139 127))
    (finish (stop 139 137 false 139 0)))))))))).

Theorem result : confirms 445546581992395530695971504563591004024888 0 data=true.
Proof. vm_compute;reflexivity. Qed.
