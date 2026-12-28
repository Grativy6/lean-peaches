(* The input tree is proposed. The bounds and all equations are checked. *)
From Stdlib Require Import ZArith.
Require Import MixedTail BranchModel AllDigits.
Open Scope Z_scope.

Definition data : plan :=
  bundle 149 149 144 (fork (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 131 128 false 139 0))
    (finish (stop 263 259 true 139 128))) (fork
    (finish (stop 266 263 true 140 1117828139867659416453067417002861528088640))
    (finish (stop 133 130 false 139 0)))) (fork (fork
    (finish (stop 269 265 true 141 1542849220260300095836464595795483775991840))
    (finish (stop 134 131 false 139 0))) (fork
    (finish (stop 265 262 true 139 604466222417760490834620939093165465403488))
    (finish (stop 134 131 false 139 0))))) (fork (fork (fork
    (finish (stop 266 263 true 139 447315745795714931677282101224003660152848))
    (finish (stop 135 131 false 139 0))) (fork
    (finish (stop 266 263 true 139 473638248138192558243819250233950381015120))
    (finish (stop 135 131 false 139 0)))) (fork (fork
    (finish (stop 266 263 true 139 502319585629694105314867653013080335450160))
    (finish (stop 135 131 false 139 0))) (fork
    (finish (stop 266 263 true 139 573556563269208059494501131282727563165808))
    (finish (stop 135 131 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 268 271 true 140 1089603430299591195592242172179726153027592))
    (finish (stop 136 139 false 139 0)))
    (finish (stop 267 267 true 139 136))) (fork
    (finish (stop 269 268 true 140 882087822265674320691802825880194946957384))
    (finish (stop 136 137 false 139 0)))) (fork (fork
    (finish (stop 269 267 true 140 1041323208672700242576489706669024313606184))
    (finish (stop 136 136 false 139 0))) (fork
    (finish (stop 269 267 true 140 1081798310510659420120054527872841596010600))
    (finish (stop 136 136 false 139 0))))) (fork (fork (fork
    (finish (stop 271 267 true 141 1836622500157125745996579367025865245327384))
    (finish (stop 136 135 false 139 0))) (fork
    (finish (stop 271 267 true 141 1614440328922358787922649784579869244391512))
    (finish (stop 136 135 false 139 0)))) (fork (fork
    (finish (stop 277 273 true 144 11350199675923590310269372971839101077553208))
    (finish (stop 136 135 false 139 0))) (fork
    (finish (stop 273 270 true 142 3021707418257933555554766513994101717729400))
    (finish (stop 136 135 false 139 0))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 136 139 false 139 0)) (fork (fork
    (finish (stop 139 142 false 139 0))
    (finish (stop 270 277 true 140 782354041607982046748850135358885989874948)))
    (finish (stop 138 141 false 139 0))))
    (finish (stop 268 270 true 139 132))) (fork
    (finish (stop 272 272 true 141 1612001186093123183462166716337163627135044))
    (finish (stop 137 137 false 139 0)))) (fork (fork
    (finish (stop 268 268 true 139 448685932462650841247212574808242628067364))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 272 271 true 141 1713499457556838098490057190104046642397284))
    (finish (stop 137 136 false 139 0))))) (fork (fork (fork
    (finish (stop 268 267 true 139 550815819039586190518846154157143229464596))
    (finish (stop 137 135 false 139 0))) (fork
    (finish (stop 268 267 true 139 508867174008289645381353597485627843018836))
    (finish (stop 137 135 false 139 0)))) (fork (fork
    (finish (stop 268 267 true 139 494183039787695959578374150030732828868660))
    (finish (stop 137 135 false 139 0))) (fork
    (finish (stop 268 267 true 139 631223790638340849724559896785930032250996))
    (finish (stop 137 135 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 267 264 true 139 454574214162195633803240241140197142495244))
    (finish (stop 137 135 false 139 0)))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 272 272 true 141 1575311395015602857258561949719740750495820))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 268 268 true 139 554140768482957058795319122899380226490412))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 272 271 true 141 1828095902584967401957779724749449717612652))
    (finish (stop 137 134 false 139 0))))) (fork (fork (fork
    (finish (stop 272 270 true 141 1634406557122296423573305126317154965127196))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 270 268 true 140 1092170044875804216163291681614757684576348))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 276 274 true 143 5992817067785197073172091919730018650947644))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 272 270 true 141 1480908860839924192992606291543055256256636))
    (finish (stop 137 134 false 139 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 136 137 false 139 0))
    (finish (stop 268 269 true 139 130))) (fork (fork
    (finish (stop 276 280 true 142 2800764055195036808988827000482760874786882))
    (finish (stop 277 280 true 142 2857683131068755227411017952348086982518082)))
    (finish (stop 139 141 false 139 0)))) (fork (fork
    (finish (stop 269 268 true 139 461502998810049232149936374309408861061154))
    (finish (stop 138 139 false 139 0))) (fork
    (finish (stop 273 271 true 141 1666545491752660466887971222712739709321314))
    (finish (stop 138 139 false 139 0))))) (fork (fork (fork
    (finish (stop 273 270 true 141 1633543971819591611415917508600252776579090))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 271 269 true 140 846042102476147658093681211920188107128914))
    (finish (stop 138 138 false 139 0)))) (fork (fork
    (finish (stop 269 267 true 139 570236533402617224161798913789170238357554))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 269 267 true 139 565804505597790430123726128507172593598578))
    (finish (stop 138 138 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 268 272 true 139 511315031718885768676842566447629370114058))
    (finish (stop 138 142 false 139 0)))
    (finish (stop 269 270 true 139 138))) (fork
    (finish (stop 273 272 true 141 1637779961918135331560973946831505171939402))
    (finish (stop 138 140 false 139 0)))) (fork (fork
    (finish (stop 277 275 true 143 5866255825902542840204441259855985109893162))
    (finish (stop 138 139 false 139 0))) (fork
    (finish (stop 269 268 true 139 497623915549496320911418814036565274132586))
    (finish (stop 138 139 false 139 0))))) (fork (fork (fork
    (finish (stop 271 269 true 140 869946380138524774554662705095152593010714))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 269 267 true 139 455868277542854945955673480447740644163674))
    (finish (stop 138 138 false 139 0)))) (fork (fork
    (finish (stop 273 270 true 141 1458160104157736487626580518380411386069050))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 271 269 true 140 718676358937022034834647170895894462595194))
    (finish (stop 138 138 false 139 0))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 274 277 true 142 3153435638874606082851316475292890636772358))
    (finish (stop 138 141 false 139 0)))
    (finish (stop 269 269 true 139 134))) (fork
    (finish (stop 269 268 true 139 667147311787028654548946069133835651514438))
    (finish (stop 138 139 false 139 0)))) (fork (fork
    (finish (stop 271 270 true 140 800258369860769652155261491597578386538534))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 269 267 true 139 475740616978421192433043040122324134133862))
    (finish (stop 138 138 false 139 0))))) (fork (fork (fork
    (finish (stop 269 266 true 139 543412402235740851377806956415822782791702))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 269 266 true 139 585648765394597301057770364864945551573078))
    (finish (stop 138 137 false 139 0)))) (fork (fork
    (finish (stop 275 272 true 142 3193380375291786391486891694875911772962870))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 269 266 true 139 504979032510672679779647917428744025800822))
    (finish (stop 138 137 false 139 0)))))) (fork (fork (fork (fork
    (finish (stop 269 265 true 139 583178428149964874294102455303674740342798))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 275 274 true 142 3173063393938199331285555931410092087312462))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 269 265 true 139 532177599754239328951385752360664898207790))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 271 270 true 140 1088076794333624865409852575790163902333038))
    (finish (stop 138 136 false 139 0))))) (fork (fork (fork
    (finish (stop 273 270 true 141 1533115221441470440154943231957412152868894))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 269 265 true 139 517890036025476745020421866501917454106718))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 271 269 true 140 1079099344012634936477780892867385012256830))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 273 270 true 141 1742245718635204932932477990050653242654846))
    (finish (stop 138 136 false 139 0))))))))) (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 136 136 false 139 0))
    (finish (stop 268 268 true 139 129))) (fork
    (finish (stop 271 271 true 140 845525537406602488452642665910529393950785))
    (finish (stop 138 139 false 139 0)))) (fork (fork
    (finish (stop 274 277 true 140 1094198025703848571287618332783012380409889)) (fork (fork (fork (fork (fork (fork
    (finish (stop 147 156 false 139 0))
    (finish (stop 275 290 true 140 891093163984791061391943009127182008049825)))
    (finish (stop 146 154 false 139 0)))
    (finish (stop 145 153 false 139 0)))
    (finish (stop 144 148 false 139 0)))
    (finish (stop 143 147 false 139 0)))
    (finish (stop 142 145 false 139 0)))) (fork
    (finish (stop 273 276 true 140 979300377167966075846693264798180511318113))
    (finish (stop 140 141 false 139 0))))) (fork (fork (fork (fork
    (finish (stop 277 282 true 143 5938140216495005982621846533132631133913105))
    (finish (stop 139 140 false 139 0)))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 270 269 true 139 450611147666035534129655554522503792558161))
    (finish (stop 139 139 false 139 0)))) (fork (fork
    (finish (stop 272 270 true 140 1086216417505203721206248895807634095996977))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 270 269 true 139 590942865454074759112082927631194470219889))
    (finish (stop 139 139 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 275 279 true 142 3102210537729481127688643599910418017837065))
    (finish (stop 139 143 false 139 0)))
    (finish (stop 270 272 true 139 137))) (fork
    (finish (stop 270 271 true 139 570552363886664055639607143643156431503433))
    (finish (stop 139 141 false 139 0)))) (fork (fork
    (finish (stop 270 270 true 139 659641512849784064799289932139849773482025))
    (finish (stop 139 140 false 139 0))) (fork
    (finish (stop 276 275 true 142 3083213539155642919383013530775335089471593))
    (finish (stop 139 140 false 139 0))))) (fork (fork (fork
    (finish (stop 272 270 true 140 970658084044944355647943509661690691059737))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 270 269 true 139 657251447968180994943689775117992776958041))
    (finish (stop 139 139 false 139 0)))) (fork (fork
    (finish (stop 272 270 true 140 801525865428089790211480489484809087746105))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 272 270 true 140 925568038024952620620378932214409535160441))
    (finish (stop 139 139 false 139 0))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 273 277 true 141 1548618253662623990847264314912846650786309))
    (finish (stop 139 142 false 139 0)))
    (finish (stop 270 272 true 139 133))) (fork
    (finish (stop 272 272 true 140 1003180335866540728062688976981796434477125))
    (finish (stop 139 140 false 139 0)))) (fork (fork
    (finish (stop 270 270 true 139 471858278837094148280513243336167714193445))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 270 270 true 139 459843449955691705774840904529588562952293))
    (finish (stop 139 139 false 139 0))))) (fork (fork (fork
    (finish (stop 272 270 true 140 730741605310998665296224480911322440007701))
    (finish (stop 139 138 false 139 0))) (fork
    (finish (stop 270 269 true 139 569993926098289296411891135326926592278613))
    (finish (stop 139 138 false 139 0)))) (fork (fork
    (finish (stop 270 269 true 139 494380279595847155007926958367606185132085))
    (finish (stop 139 138 false 139 0))) (fork
    (finish (stop 272 270 true 140 704384499526342619369185437383760197714037))
    (finish (stop 139 138 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 269 274 true 139 690761390258639274257627033630608764305421))
    (finish (stop 139 138 false 139 0)))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 270 271 true 139 675664017530699766196553923718913785331789))
    (finish (stop 139 137 false 139 0)))) (fork (fork
    (finish (stop 270 270 true 139 637182379692716384835466025714170126663725))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 276 274 true 142 3051993878141892863718879757862589368893549))
    (finish (stop 139 137 false 139 0))))) (fork (fork (fork
    (finish (stop 276 273 true 142 2836431864323822330918992755760732582182941))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 274 272 true 141 1789764299870382042603807969599612390473821))
    (finish (stop 139 137 false 139 0)))) (fork (fork
    (finish (stop 274 272 true 141 1429254664490500529200145977743991831003197))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 272 270 true 140 871122859317602466466238995025326621327485))
    (finish (stop 139 137 false 139 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 138 139 false 139 0)) (fork (fork
    (finish (stop 272 277 true 140 1045347431181122959759486794030391945592963))
    (finish (stop 273 278 true 140 713496458323631573821078735648423537098371)))
    (finish (stop 140 144 false 139 0)))) (fork
    (finish (stop 278 278 true 143 5877451362296127180068853762103231056445507))
    (finish (stop 139 141 false 139 0)))) (fork (fork
    (finish (stop 270 269 true 139 497524286499650630047417035406002882609187))
    (finish (stop 139 140 false 139 0))) (fork
    (finish (stop 270 269 true 139 541316131741073851828684755372507393949795))
    (finish (stop 139 140 false 139 0))))) (fork (fork (fork
    (finish (stop 270 268 true 139 482414642176296197228058169669270707896339))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 272 270 true 140 1129931967977599860605138224206126256226387))
    (finish (stop 139 139 false 139 0)))) (fork (fork
    (finish (stop 270 268 true 139 659590006481750030728226334228094333747251))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 270 268 true 139 515697927068682241378744217562844724461683))
    (finish (stop 139 139 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 273 276 true 141 1418506266713625014756652300541420665012235))
    (finish (stop 139 143 false 139 0)))
    (finish (stop 270 271 true 139 139))) (fork
    (finish (stop 270 270 true 139 654739569622227322786323735751771574763595))
    (finish (stop 139 141 false 139 0)))) (fork (fork
    (finish (stop 272 271 true 140 808293427184758963610929758129732139876395))
    (finish (stop 139 140 false 139 0))) (fork
    (finish (stop 270 269 true 139 551939660680756918882434743013153389412459))
    (finish (stop 139 140 false 139 0))))) (fork (fork (fork
    (finish (stop 270 268 true 139 563888165131967613516107425331602146721819))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 270 268 true 139 447384417313877105136026262038165191655515))
    (finish (stop 139 139 false 139 0)))) (fork (fork
    (finish (stop 272 270 true 140 787258471800310809816398208278543833497659))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 274 271 true 141 1437352717874044069669294341791788925190267))
    (finish (stop 139 139 false 139 0))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 271 275 true 140 972357194071713925988654242443646057580551))
    (finish (stop 139 142 false 139 0)))
    (finish (stop 270 270 true 139 135))) (fork
    (finish (stop 272 272 true 140 788701977694657270799635289912471095083079))
    (finish (stop 139 140 false 139 0)))) (fork (fork
    (finish (stop 272 271 true 140 840533337159275097544396177902291411533863))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 270 268 true 139 657654554721089365588278964690265424527463))
    (finish (stop 139 139 false 139 0))))) (fork (fork (fork
    (finish (stop 274 271 true 141 1674401125210491890360317604396897153318935))
    (finish (stop 139 138 false 139 0))) (fork
    (finish (stop 274 271 true 141 1659677859526695140081928483287219467976791))
    (finish (stop 139 138 false 139 0)))) (fork (fork
    (finish (stop 270 267 true 139 479565856701961736132942696018778668400695))
    (finish (stop 139 138 false 139 0))) (fork
    (finish (stop 272 270 true 140 813955421674884804604392060976789561802871))
    (finish (stop 139 138 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 271 275 true 140 724272069656788691734581094056693971025935))
    (finish (stop 139 138 false 139 0)))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 270 266 true 139 550285747612376012124245553291438143307855))
    (finish (stop 139 137 false 139 0)))) (fork (fork
    (finish (stop 270 266 true 139 539929806947861570105019368311084021710895))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 270 266 true 139 665172273650687601118523129105490032722031))
    (finish (stop 139 137 false 139 0))))) (fork (fork (fork
    (finish (stop 274 271 true 141 1721207081702505275397825825794462412963871))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 272 270 true 140 873987905929801851446090490359100288794719))
    (finish (stop 139 137 false 139 0)))) (fork (fork
    (finish (stop 278 274 true 143 6018917649322147365871669333618443113463871))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 270 266 true 139 127))
    (finish (stop 139 137 false 139 0)))))))))).

Theorem result : confirms 445546581992395530695971504563591004024912 0 data=true.
Proof. vm_compute;reflexivity. Qed.
