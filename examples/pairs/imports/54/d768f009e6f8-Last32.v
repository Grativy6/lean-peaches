(* The input tree is proposed. The bounds and all equations are checked. *)
From Stdlib Require Import ZArith.
Require Import MixedTail BranchModel AllDigits.
Open Scope Z_scope.

Definition data : plan :=
  bundle 156 156 146 (fork (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 131 128 false 139 0))
    (finish (stop 263 259 true 139 128))) (fork
    (finish (stop 270 266 true 142 3141620966617932531698685710135623384301632))
    (finish (stop 133 130 false 139 0)))) (fork (fork
    (finish (stop 267 263 true 140 743070212994383156013293725402742342549536))
    (finish (stop 134 131 false 139 0))) (fork
    (finish (stop 267 263 true 140 1122999011816669962777291733690420008321120))
    (finish (stop 134 131 false 139 0))))) (fork (fork (fork
    (finish (stop 268 265 true 140 732013202107077146596223199130623122866192))
    (finish (stop 135 131 false 139 0))) (fork
    (finish (stop 266 263 true 139 539652479912139057480230388891908516610128))
    (finish (stop 135 131 false 139 0)))) (fork (fork
    (finish (stop 268 265 true 140 1068243690479363241597714026469624387731504))
    (finish (stop 135 131 false 139 0))) (fork
    (finish (stop 268 265 true 140 962382336596211650636322772555933958537328))
    (finish (stop 135 131 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 272 275 true 142 3048016367392612483675890706207363460868104))
    (finish (stop 136 139 false 139 0)))
    (finish (stop 267 267 true 139 136))) (fork
    (finish (stop 267 266 true 139 507537775151155183210458058699651311206472))
    (finish (stop 136 137 false 139 0)))) (fork (fork
    (finish (stop 267 265 true 139 467302552144696728705309615832271998156840))
    (finish (stop 136 136 false 139 0))) (fork
    (finish (stop 267 265 true 139 535499997289950854898776112633444573380712))
    (finish (stop 136 136 false 139 0))))) (fork (fork (fork
    (finish (stop 269 266 true 140 1039072003084226458574946346464982142550040))
    (finish (stop 136 135 false 139 0))) (fork
    (finish (stop 267 264 true 139 661520775384725269298084050761027556474968))
    (finish (stop 136 135 false 139 0)))) (fork (fork
    (finish (stop 269 266 true 140 962330618359784850497051106560567962239032))
    (finish (stop 136 135 false 139 0))) (fork
    (finish (stop 267 264 true 139 579841153233279141741590331063733032321144))
    (finish (stop 136 135 false 139 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 135 135 false 139 0))
    (finish (stop 267 266 true 139 132))) (fork
    (finish (stop 271 271 true 140 966133282425421070477585611217873366155332)) (fork (fork
    (finish (stop 140 144 false 139 0))
    (finish (stop 270 275 true 139 569882198967365728125203714034495553907396)))
    (finish (stop 139 140 false 139 0))))) (fork (fork
    (finish (stop 268 268 true 139 510546843491867698925132706791787604213796))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 268 268 true 139 531052737266313223834982375125695898583140))
    (finish (stop 137 136 false 139 0))))) (fork (fork (fork
    (finish (stop 274 271 true 142 3172812898952257224141432530460838199296020))
    (finish (stop 137 135 false 139 0))) (fork
    (finish (stop 270 268 true 140 849664645675373794401395754444467063488596))
    (finish (stop 137 135 false 139 0)))) (fork (fork
    (finish (stop 270 268 true 140 727703645343069681733079330947465207611444))
    (finish (stop 137 135 false 139 0))) (fork
    (finish (stop 272 270 true 141 1753900389702247075306098570355191303897204))
    (finish (stop 137 135 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 267 264 true 139 639817535191051645563754151178238697062412))
    (finish (stop 137 135 false 139 0)))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 272 272 true 141 1785150998507002244331252506856788737392716))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 270 269 true 140 1068343433753487228901522067868880625205292))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 268 268 true 139 477413668487584567521852879588532775026796))
    (finish (stop 137 134 false 139 0))))) (fork (fork (fork
    (finish (stop 276 274 true 143 5585536561747765868517605694326388278951964))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 268 267 true 139 642997001766604306199246064231861995962460))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 272 270 true 141 1404250939716034191492980237738742409855036))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 268 267 true 139 544451787073501541541399371890829138329724))
    (finish (stop 137 134 false 139 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 133 131 false 139 0))
    (finish (stop 265 262 true 139 130))) (fork
    (finish (stop 272 269 true 142 2791764866779231258330275192753853841801282))
    (finish (stop 135 133 false 139 0)))) (fork (fork
    (finish (stop 269 266 true 140 1049938081725838422754932298266309440831522))
    (finish (stop 136 134 false 139 0))) (fork
    (finish (stop 271 268 true 141 1422022675256946851999271001479584151502946))
    (finish (stop 136 134 false 139 0))))) (fork (fork (fork
    (finish (stop 268 266 true 139 591544339660213676652433457411352493555730))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 272 269 true 141 1661079553506948449545641182127005502537810))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 270 268 true 140 1094815562712856131331619226386267046412338))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 270 268 true 140 1067912405637567691617901822685711075115122))
    (finish (stop 137 134 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 271 275 true 140 833342878574699020752851959524717920093194))
    (finish (stop 139 143 false 139 0)))
    (finish (stop 270 273 true 139 138))) (fork
    (finish (stop 270 272 true 139 593492627993989206120666702285539031121994))
    (finish (stop 139 141 false 139 0)))) (fork (fork
    (finish (stop 270 271 true 139 689089497658486346560869213055611914158122))
    (finish (stop 139 140 false 139 0))) (fork
    (finish (stop 270 271 true 139 684061195392633128642835879908655260237930))
    (finish (stop 139 140 false 139 0))))) (fork (fork (fork
    (finish (stop 273 272 true 140 954334337541800668762467924135833640108058))
    (finish (stop 140 141 false 139 0))) (fork
    (finish (stop 277 276 true 142 3164415520884511082034695009818807753506906))
    (finish (stop 140 141 false 139 0)))) (fork (fork
    (finish (stop 272 273 true 139 605529043087455577631790560923758509424698))
    (finish (stop 141 142 false 139 0))) (fork (fork
    (finish (stop 273 276 true 139 550832081453269137731337645780174792294522))
    (finish (stop 278 282 true 141 1700432271586703533179288323712804785110394)))
    (finish (stop 142 145 false 139 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 137 138 false 139 0)) (fork
    (finish (stop 269 271 true 139 134))
    (finish (stop 274 277 true 141 1738242947706042076928842286188374701717894)))) (fork
    (finish (stop 271 271 true 140 1119967776441892181125785187870779658731590))
    (finish (stop 138 139 false 139 0)))) (fork (fork
    (finish (stop 271 270 true 140 727515756785746725619826778161665022099494))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 269 267 true 139 468850570152641154174380691888481379549286))
    (finish (stop 138 138 false 139 0))))) (fork (fork (fork
    (finish (stop 269 266 true 139 681515375237880223683905569115342226063382))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 271 269 true 140 1066820582948335241574933541018805066530902))
    (finish (stop 138 137 false 139 0)))) (fork (fork
    (finish (stop 269 266 true 139 612787885758654014126077705304411436220470))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 271 269 true 140 872654129968746689551824180758769578279030))
    (finish (stop 138 137 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 270 274 true 140 1125641599390437024049730562067555846750222))
    (finish (stop 138 137 false 139 0)))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 271 271 true 140 965795460330362431986181312683027594215502))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 271 270 true 140 1047499078354077713775383597490440824160302))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 271 270 true 140 775977716300315026970689163505754766835822))
    (finish (stop 138 136 false 139 0))))) (fork (fork (fork
    (finish (stop 269 265 true 139 603961782560628240990306274538161805721630))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 269 265 true 139 473887087142777546200327409184335552577630))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 269 265 true 139 577017188908620772092078598157727076188222))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 271 269 true 140 1001791288215242836436174844279125614526590))
    (finish (stop 138 136 false 139 0))))))))) (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 132 129 false 139 0))
    (finish (stop 264 260 true 139 129))) (fork
    (finish (stop 267 264 true 140 788343290393454636646745994315983419867201))
    (finish (stop 134 131 false 139 0)))) (fork (fork
    (finish (stop 272 267 true 142 2873370131576153665119686861772333451837473))
    (finish (stop 135 132 false 139 0))) (fork
    (finish (stop 268 264 true 140 843821977591227418332345502558728998617185))
    (finish (stop 135 132 false 139 0))))) (fork (fork (fork
    (finish (stop 267 264 true 139 621949262126730173793810994458115035889681))
    (finish (stop 136 132 false 139 0))) (fork
    (finish (stop 281 280 true 146 44656241950533460648375810587282023760527441))
    (finish (stop 136 132 false 139 0)))) (fork (fork
    (finish (stop 277 275 true 144 11204946886597309744015446996066580853424177))
    (finish (stop 136 132 false 139 0))) (fork
    (finish (stop 269 266 true 140 728778491704987395468716104554025081372785))
    (finish (stop 136 132 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 267 270 true 139 574218815565613528947243569241806163314697))
    (finish (stop 137 140 false 139 0)))
    (finish (stop 268 268 true 139 137))) (fork
    (finish (stop 268 267 true 139 499996626281965652327191949462469565481033))
    (finish (stop 137 138 false 139 0)))) (fork (fork
    (finish (stop 268 266 true 139 679726919284306996411973149726578585894953))
    (finish (stop 137 137 false 139 0))) (fork
    (finish (stop 268 266 true 139 679006525554630625155427212915137472102505))
    (finish (stop 137 137 false 139 0))))) (fork (fork (fork
    (finish (stop 268 265 true 139 629519237537900263802893366193263531261977))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 270 267 true 140 786299633374173230746418741537867611242585))
    (finish (stop 137 136 false 139 0)))) (fork (fork
    (finish (stop 270 267 true 140 866969100724484220540379484220881882841145))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 274 271 true 142 3029874195064036078677887504572464154804345))
    (finish (stop 137 136 false 139 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 136 136 false 139 0))
    (finish (stop 268 267 true 139 133))) (fork (fork (fork (fork
    (finish (stop 270 277 true 139 481020830822946670825291954776092235006021))
    (finish (stop 281 288 true 144 11535898206486916168362298843564486253245509)))
    (finish (stop 141 147 false 139 0)))
    (finish (stop 140 142 false 139 0)))
    (finish (stop 139 140 false 139 0)))) (fork (fork
    (finish (stop 273 272 true 141 1587894005013387658994044014947873591394341))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 271 270 true 140 951277333108244829501967141220111836250213))
    (finish (stop 138 137 false 139 0))))) (fork (fork (fork
    (finish (stop 269 268 true 139 640801162003242608665534323068291763929109))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 271 269 true 140 980953277785701168765651145848507500331093))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 271 269 true 140 1005929114736901716776603980393368648679477))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 271 269 true 140 891114448374207601194712253211943003750517))
    (finish (stop 138 136 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 270 273 true 140 751834600341430423060333385366104843829261))
    (finish (stop 138 136 false 139 0)))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 269 270 true 139 630515783297412925393017728998340137320525))
    (finish (stop 138 135 false 139 0)))) (fork (fork
    (finish (stop 273 272 true 141 1519144289578251132724632348165803635376173))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 271 270 true 140 787687051868683824009582912875646857248877))
    (finish (stop 138 135 false 139 0))))) (fork (fork (fork
    (finish (stop 277 275 true 143 6004364977718088288206651274349534966186013))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 273 271 true 141 1626330848626047304180156637763435480744029))
    (finish (stop 138 135 false 139 0)))) (fork (fork
    (finish (stop 271 269 true 140 709710894212472486556123903157244948119613))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 269 268 true 139 675120215971141911511335221144628131528829))
    (finish (stop 138 135 false 139 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 134 132 false 139 0))
    (finish (stop 266 263 true 139 131))) (fork
    (finish (stop 271 269 true 141 1594513046264140050605570343771346384715843))
    (finish (stop 136 134 false 139 0)))) (fork (fork
    (finish (stop 270 267 true 140 699160957096378641197700179278760853372963))
    (finish (stop 137 135 false 139 0))) (fork
    (finish (stop 272 269 true 141 1652692193530284676128045508693088628899939))
    (finish (stop 137 135 false 139 0))))) (fork (fork (fork
    (finish (stop 269 267 true 139 623214829069040395700684527609257845063699))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 269 267 true 139 476132034969410235365955122916335604990035))
    (finish (stop 138 135 false 139 0)))) (fork (fork
    (finish (stop 271 269 true 140 871986279963874416179884486572364789710899))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 271 269 true 140 958639230560081327538225651874184508211315))
    (finish (stop 138 135 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 269 273 true 139 638211729342954210431842932357940098402315))
    (finish (stop 139 143 false 139 0)))
    (finish (stop 270 271 true 139 139))) (fork
    (finish (stop 272 272 true 140 1022742052285027017005143260843065093390411))
    (finish (stop 139 141 false 139 0)))) (fork (fork
    (finish (stop 270 269 true 139 447221234287735747344517509542237647667243))
    (finish (stop 139 140 false 139 0))) (fork
    (finish (stop 272 271 true 140 764306741421137085238314997442742954492011))
    (finish (stop 139 140 false 139 0))))) (fork (fork (fork
    (finish (stop 274 271 true 141 1695868595111096512904695537521026343632923))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 270 268 true 139 622041127771468871702901712538784105496667))
    (finish (stop 139 139 false 139 0)))) (fork (fork
    (finish (stop 270 268 true 139 619066664175052459510943313394797188743227))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 278 275 true 143 5621464701533903416414948514772810853253243))
    (finish (stop 139 139 false 139 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 138 139 false 139 0))
    (finish (stop 270 270 true 139 135))) (fork
    (finish (stop 273 274 true 140 1029383245384511770013201663634646585311303))
    (finish (stop 140 141 false 139 0)))) (fork (fork
    (finish (stop 276 276 true 141 1728530048688267816995392357454615681171495))
    (finish (stop 141 142 false 139 0))) (fork
    (finish (stop 274 274 true 140 799114174744641875121930592359585115275367))
    (finish (stop 141 142 false 139 0))))) (fork (fork (fork (fork
    (finish (stop 278 280 true 141 1410906338356153301595759088625111396253719))
    (finish (stop 144 148 false 139 0)))
    (finish (stop 144 147 false 139 0))) (fork
    (finish (stop 276 279 true 139 562826270724578839795921335210553651494999)) (fork (fork (fork (fork
    (finish (stop 149 156 false 139 0))
    (finish (stop 283 297 true 142 2872208745326772418661126991211247024888023)))
    (finish (stop 148 154 false 139 0)))
    (finish (stop 147 153 false 139 0)))
    (finish (stop 146 150 false 139 0))))) (fork (fork
    (finish (stop 276 277 true 140 974594025862189953355919638223882022813751))
    (finish (stop 143 146 false 139 0))) (fork
    (finish (stop 274 275 true 139 468834664849289247363647595845600896090231))
    (finish (stop 143 146 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 274 281 true 139 487522729225936434361130577688019910497295))
    (finish (stop 144 151 false 139 0)))
    (finish (stop 275 281 true 139 143))) (fork
    (finish (stop 275 280 true 139 504915172186803212659631650077328313155663))
    (finish (stop 144 149 false 139 0)))) (fork (fork
    (finish (stop 279 283 true 141 1413440922547146695401637722997750509862959))
    (finish (stop 144 148 false 139 0))) (fork
    (finish (stop 279 283 true 141 1601288431589972572857295993429732217585775))
    (finish (stop 144 148 false 139 0))))) (fork (fork (fork
    (finish (stop 285 290 true 142 2834096609472910796695865335304309438414879)) (fork (fork (fork (fork (fork (fork
    (finish (stop 154 165 false 139 0))
    (finish (stop 282 299 true 140 891093163984791061391943009127182008049823)))
    (finish (stop 153 164 false 139 0)))
    (finish (stop 152 162 false 139 0)))
    (finish (stop 151 161 false 139 0)))
    (finish (stop 150 157 false 139 0)))
    (finish (stop 149 156 false 139 0)))) (fork
    (finish (stop 278 282 true 139 495326052071319651674529073392133626396767))
    (finish (stop 147 153 false 139 0)))) (fork (fork
    (finish (stop 280 285 true 140 916535571005412387101975880115230611603519))
    (finish (stop 147 153 false 139 0))) (fork
    (finish (stop 279 286 true 139 679458816149383876920493247389383176224895)) (fork
    (finish (stop 149 156 false 139 0))
    (finish (stop 280 288 true 139 696898287454081973172991196020261297061887))))))))))).

Theorem result : confirms 445546581992395530695971504563591004024911 0 data=true.
Proof. vm_compute;reflexivity. Qed.
