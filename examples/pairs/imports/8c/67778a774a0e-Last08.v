(* The input tree is proposed. The bounds and all equations are checked. *)
From Stdlib Require Import ZArith.
Require Import MixedTail BranchModel AllDigits.
Open Scope Z_scope.

Definition data : plan :=
  bundle 155 155 146 (fork (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 131 128 false 139 0))
    (finish (stop 263 259 true 139 128))) (fork
    (finish (stop 266 263 true 140 702398799602817352524801894671302774489152))
    (finish (stop 133 130 false 139 0)))) (fork (fork
    (finish (stop 269 265 true 141 1401758775768350084742261060498767854174240))
    (finish (stop 134 131 false 139 0))) (fork
    (finish (stop 265 262 true 139 582718880083444176087364151435854696415328))
    (finish (stop 134 131 false 139 0))))) (fork (fork (fork
    (finish (stop 266 263 true 139 520600799562404190880420836659182470955024))
    (finish (stop 135 131 false 139 0))) (fork
    (finish (stop 266 263 true 139 560828826280715460242333078258768947445840))
    (finish (stop 135 131 false 139 0)))) (fork (fork
    (finish (stop 268 265 true 140 928455520298588301524839188276492965511216))
    (finish (stop 135 131 false 139 0))) (fork
    (finish (stop 266 263 true 139 670265875330535398743490517760484313137264))
    (finish (stop 135 131 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 268 271 true 140 703227353866243614981038161252560783773704))
    (finish (stop 136 139 false 139 0)))
    (finish (stop 267 267 true 139 136))) (fork
    (finish (stop 269 268 true 140 1078440858155729969802302362652389511528520))
    (finish (stop 136 137 false 139 0)))) (fork (fork
    (finish (stop 273 271 true 142 2868518909689767502890276501766093475414056))
    (finish (stop 136 136 false 139 0))) (fork
    (finish (stop 267 265 true 139 687086653310757919075083286570757884215400))
    (finish (stop 136 136 false 139 0))))) (fork (fork (fork
    (finish (stop 267 264 true 139 632172896118430750302132765957884754264088))
    (finish (stop 136 135 false 139 0))) (fork
    (finish (stop 273 270 true 142 2950131222452310743329719173470213847908440))
    (finish (stop 136 135 false 139 0)))) (fork (fork
    (finish (stop 269 266 true 140 1119196727809024557598770722370640488169528))
    (finish (stop 136 135 false 139 0))) (fork
    (finish (stop 269 266 true 140 713231841066287019419233177176986171211896))
    (finish (stop 136 135 false 139 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 135 135 false 139 0))
    (finish (stop 267 266 true 139 132))) (fork (fork (fork (fork
    (finish (stop 269 276 true 139 468059172622231109598300119904557958430788))
    (finish (stop 272 279 true 140 845725512271719206620483677252005104151620)))
    (finish (stop 140 146 false 139 0)))
    (finish (stop 139 141 false 139 0)))
    (finish (stop 138 139 false 139 0)))) (fork (fork
    (finish (stop 268 268 true 139 646600962350863851524417718164715064000548))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 270 269 true 140 908677405154425248326859001588614780944484))
    (finish (stop 137 136 false 139 0))))) (fork (fork (fork
    (finish (stop 274 271 true 142 3148231632301582387796958849676851139313684))
    (finish (stop 137 135 false 139 0))) (fork
    (finish (stop 268 267 true 139 682026883353174649237789858687979209359444))
    (finish (stop 137 135 false 139 0)))) (fork (fork
    (finish (stop 268 267 true 139 469773368225579042658999270212164508450868))
    (finish (stop 137 135 false 139 0))) (fork
    (finish (stop 270 268 true 140 867188344450079115482443726126896801382516))
    (finish (stop 137 135 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 275 276 true 143 5738993395320075502624496819114770302271500))
    (finish (stop 137 135 false 139 0)))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 272 272 true 141 1608247430024947334180730077704736733134924))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 270 269 true 140 899056634633356733474060289785573933056044))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 270 269 true 140 1080812397183160827049949157229849284182124))
    (finish (stop 137 134 false 139 0))))) (fork (fork (fork
    (finish (stop 272 270 true 141 1666467447074939060100023256988624246276124))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 268 267 true 139 597816882194048406494022814092680016953436))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 270 268 true 140 865757035543472761009978921148828287500348))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 272 270 true 141 1785801861601085056255789939801919573721212))
    (finish (stop 137 134 false 139 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 133 131 false 139 0))
    (finish (stop 265 262 true 139 130))) (fork
    (finish (stop 270 268 true 141 1722298016084073089701339626183067277721666))
    (finish (stop 135 133 false 139 0)))) (fork (fork
    (finish (stop 267 265 true 139 626416552377968840002564198946431492423714))
    (finish (stop 136 134 false 139 0))) (fork
    (finish (stop 267 265 true 139 583403106035608427384622468216942374158434))
    (finish (stop 136 134 false 139 0))))) (fork (fork (fork (fork
    (finish (stop 273 270 true 142 2844317096414697844712720929027560701952018))
    (finish (stop 137 135 false 139 0)))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 274 275 true 142 3067918724939475627908291640715741780508754))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 268 266 true 139 480121054421129150239334317186067585826866))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 270 268 true 140 878274105934925313862461477009634875146354))
    (finish (stop 137 134 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 273 276 true 141 1690863027184538510922816078969749037799434))
    (finish (stop 139 143 false 139 0)))
    (finish (stop 270 273 true 139 138))) (fork
    (finish (stop 270 272 true 139 506194841885766400869190401817254761070666))
    (finish (stop 139 141 false 139 0)))) (fork (fork
    (finish (stop 272 272 true 140 859256029556124076833127739970867588759594))
    (finish (stop 139 140 false 139 0))) (fork
    (finish (stop 272 272 true 140 720929265390159145333700782070165086929002))
    (finish (stop 139 140 false 139 0))))) (fork (fork (fork
    (finish (stop 272 273 true 139 515443121367584526470328111869716953301018))
    (finish (stop 141 142 false 139 0))) (fork
    (finish (stop 279 280 true 142 3075354990831722090720557575813792779993178)) (fork (fork (fork (fork (fork (fork
    (finish (stop 148 156 false 139 0))
    (finish (stop 274 289 true 139 669756227211853218987779210469071283871962)))
    (finish (stop 147 154 false 139 0)))
    (finish (stop 146 153 false 139 0)))
    (finish (stop 145 149 false 139 0)))
    (finish (stop 144 148 false 139 0)))
    (finish (stop 143 146 false 139 0))))) (fork (fork
    (finish (stop 271 271 true 139 662562068170289014420916021997330419941434))
    (finish (stop 140 141 false 139 0))) (fork
    (finish (stop 273 272 true 140 1109320516162259390890601220227564369346682))
    (finish (stop 140 141 false 139 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 137 138 false 139 0)) (fork (fork
    (finish (stop 279 284 true 144 11498821742992352557354354734334311401521286))
    (finish (stop 270 276 true 139 624479770142120175360747720056085642518150)))
    (finish (stop 139 142 false 139 0)))) (fork
    (finish (stop 279 279 true 144 11203377831814820174473052055764968931328070))
    (finish (stop 138 139 false 139 0)))) (fork (fork
    (finish (stop 271 270 true 140 697607594580689485919199360900446549966886))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 275 273 true 142 2918787141054877835963900129474351716106342))
    (finish (stop 138 138 false 139 0))))) (fork (fork (fork
    (finish (stop 269 266 true 139 691406109998612634492498850604691371327510))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 271 269 true 140 971891593107463979144508746768547456221270))
    (finish (stop 138 137 false 139 0)))) (fork (fork
    (finish (stop 271 269 true 140 824413105247739992615433171222791310016566))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 275 272 true 142 2790783297006211690786933921025718015230070))
    (finish (stop 138 137 false 139 0)))))) (fork (fork (fork (fork
    (finish (stop 269 265 true 139 481872556714402519064586187972910761574414))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 273 272 true 141 1393830330780859729583476594486462996545614))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 271 270 true 140 778967150665657043650136505841466000539694))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 271 270 true 140 1004633509977229932801411409725770061316206))
    (finish (stop 138 136 false 139 0))))) (fork (fork (fork
    (finish (stop 277 273 true 143 5761946021220417237727679337515679259557918))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 271 269 true 140 1054177178430479323311424389209307469578334))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 269 265 true 139 610240021142361499270508516849602206367806))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 277 273 true 143 5836523157427936525323801266669688362893438))
    (finish (stop 138 136 false 139 0))))))))) (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 132 129 false 139 0))
    (finish (stop 264 260 true 139 129))) (fork
    (finish (stop 267 264 true 140 736267937707486279779683339212257778204737))
    (finish (stop 134 131 false 139 0)))) (fork (fork
    (finish (stop 268 264 true 140 1116407891139248845938215960343626901356577))
    (finish (stop 135 132 false 139 0))) (fork
    (finish (stop 268 264 true 140 1007629218792763024767974514300732429041761))
    (finish (stop 135 132 false 139 0))))) (fork (fork (fork
    (finish (stop 271 267 true 141 1788817637637229273712736501663093102739473))
    (finish (stop 136 132 false 139 0))) (fork
    (finish (stop 267 264 true 139 602533105676551313481037011077190199017553))
    (finish (stop 136 132 false 139 0)))) (fork (fork
    (finish (stop 271 267 true 141 1726912563649244146059621972898652379676721))
    (finish (stop 136 132 false 139 0))) (fork
    (finish (stop 281 279 true 146 44965799889233992885853420369150118731972721))
    (finish (stop 136 132 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 273 276 true 142 3139136573252975220998346485631624300351497))
    (finish (stop 137 140 false 139 0)))
    (finish (stop 268 268 true 139 137))) (fork
    (finish (stop 270 269 true 140 810743073078109175239606198100064708067401))
    (finish (stop 137 138 false 139 0)))) (fork (fork
    (finish (stop 268 266 true 139 683578023404936401259608780787420929982505))
    (finish (stop 137 137 false 139 0))) (fork
    (finish (stop 268 266 true 139 536177155877053532978778545842716141420649))
    (finish (stop 137 137 false 139 0))))) (fork (fork (fork
    (finish (stop 270 267 true 140 708221112909929244722653979951434167222297))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 268 265 true 139 487142450157085383256620587397241519472729))
    (finish (stop 137 136 false 139 0)))) (fork (fork
    (finish (stop 270 267 true 140 806827639274983606813499159714699346444345))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 270 267 true 140 1039902913310387944344072800311483654209657))
    (finish (stop 137 136 false 139 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 136 136 false 139 0))
    (finish (stop 268 267 true 139 133))) (fork
    (finish (stop 270 271 true 139 629952517910659187251633395596065251524677)) (fork (fork (fork
    (finish (stop 142 146 false 139 0))
    (finish (stop 277 285 true 142 2999695364674542654734543914155587654139077)))
    (finish (stop 141 145 false 139 0)))
    (finish (stop 140 141 false 139 0))))) (fork (fork
    (finish (stop 271 270 true 140 836749768774065976224093836213636311285797))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 275 273 true 142 3176216893793232876616600844790485814870117))
    (finish (stop 138 137 false 139 0))))) (fork (fork (fork
    (finish (stop 273 271 true 141 1406399279959912607310634187498315742969877))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 273 271 true 141 1481146541769444097973389777053295166095445))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 279 278 true 144 11268354812751739017344609447559611765751861))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 273 271 true 141 1631420005258641787113250172592719233286261))
    (finish (stop 138 136 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 268 265 true 139 552625660484973852403617088949491949338637))
    (finish (stop 138 136 false 139 0)))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 269 270 true 139 503704433414496021053212216829762139586637))
    (finish (stop 138 135 false 139 0)))) (fork (fork
    (finish (stop 269 269 true 139 503489192395067956247433441860606312316973))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 271 270 true 140 923246042869815845704900094255982308229229))
    (finish (stop 138 135 false 139 0))))) (fork (fork (fork
    (finish (stop 269 268 true 139 479261796611851322984875102073718904455197))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 271 269 true 140 749480230437273376034092920219580160278621))
    (finish (stop 138 135 false 139 0)))) (fork (fork
    (finish (stop 271 269 true 140 718664020233481579257178354165965997998141))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 269 268 true 139 653342144488201849849679246268994965995645))
    (finish (stop 138 135 false 139 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 134 132 false 139 0))
    (finish (stop 266 263 true 139 131))) (fork
    (finish (stop 269 267 true 140 715169824006635901004308822167080381972547))
    (finish (stop 136 134 false 139 0)))) (fork (fork
    (finish (stop 268 266 true 139 447927891970054584726421778746443363778595))
    (finish (stop 137 135 false 139 0))) (fork
    (finish (stop 268 266 true 139 552900791337609002049482500988744344010851))
    (finish (stop 137 135 false 139 0))))) (fork (fork (fork
    (finish (stop 269 267 true 139 585703261373907936072687397012059582365715))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 269 267 true 139 668344909675338339035086063657157992120403))
    (finish (stop 138 135 false 139 0)))) (fork (fork
    (finish (stop 275 275 true 142 3169903724319080781584325894131025608441907))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 273 270 true 141 1791666415518488105087041536551876453990515))
    (finish (stop 138 135 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 269 273 true 139 518279336404455088452850106295273809891339))
    (finish (stop 139 143 false 139 0)))
    (finish (stop 270 271 true 139 139))) (fork
    (finish (stop 278 277 true 143 5860077083675341723129990731440859046215755))
    (finish (stop 139 141 false 139 0)))) (fork (fork
    (finish (stop 270 269 true 139 537992630606414670240485396809456254189611))
    (finish (stop 139 140 false 139 0))) (fork
    (finish (stop 278 276 true 143 5833197075906296285441517201331116553797739))
    (finish (stop 139 140 false 139 0))))) (fork (fork (fork
    (finish (stop 278 275 true 143 5608746383059314447296364494020533412691995))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 274 271 true 141 1746709433760640723493405579043164768960603))
    (finish (stop 139 139 false 139 0)))) (fork (fork
    (finish (stop 270 268 true 139 480557518197658374440721625211904521666619))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 274 271 true 141 1736801200764469917517063996331744951271547))
    (finish (stop 139 139 false 139 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 138 139 false 139 0))
    (finish (stop 270 270 true 139 135))) (fork
    (finish (stop 277 277 true 142 3154721923798854181108590009958242570993735))
    (finish (stop 140 141 false 139 0)))) (fork (fork
    (finish (stop 276 276 true 141 1397851589838394315070875989130651824554023))
    (finish (stop 141 142 false 139 0))) (fork
    (finish (stop 272 273 true 139 656580816775154915663890905141846550249575))
    (finish (stop 141 142 false 139 0))))) (fork (fork (fork
    (finish (stop 275 278 true 139 649334926272978292069569254937579553030167))
    (finish (stop 144 147 false 139 0))) (fork
    (finish (stop 278 280 true 140 712314072541343573807405462068739092512855)) (fork (fork
    (finish (stop 147 153 false 139 0))
    (finish (stop 283 293 true 142 2944940201697180716360076505977697662347991)))
    (finish (stop 146 150 false 139 0))))) (fork (fork
    (finish (stop 274 275 true 139 592967500400376921050608945506693356191799))
    (finish (stop 143 146 false 139 0))) (fork
    (finish (stop 276 277 true 140 952644412299091356951429482032320154173559))
    (finish (stop 143 146 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 275 284 true 139 506117693032271085247470171514362411803663))
    (finish (stop 145 153 false 139 0)))
    (finish (stop 276 282 true 139 143))) (fork
    (finish (stop 276 281 true 139 582535622244409708553958267473541235474511))
    (finish (stop 145 151 false 139 0)))) (fork (fork
    (finish (stop 279 285 true 140 1042735492012644084676099102917255944470575))
    (finish (stop 146 151 false 139 0))) (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 280 298 true 140 912093871036005373922491610095461704138863))
    (finish (stop 281 299 true 140 891093163984791061391943009127182008049775)))
    (finish (stop 152 168 false 139 0)))
    (finish (stop 151 166 false 139 0)))
    (finish (stop 150 161 false 139 0)))
    (finish (stop 149 159 false 139 0)))
    (finish (stop 148 156 false 139 0)))
    (finish (stop 147 154 false 139 0))))) (fork (fork (fork
    (finish (stop 276 279 true 139 621748201179576327956515329795761377378335))
    (finish (stop 145 149 false 139 0))) (fork
    (finish (stop 276 279 true 139 607633468423791175346770862249293417283679))
    (finish (stop 145 149 false 139 0)))) (fork (fork
    (finish (stop 277 281 true 139 662378301418784985120150474343910914129983))
    (finish (stop 146 150 false 139 0))) (fork
    (finish (stop 280 285 true 140 1051132231418778913638364162356732005187711)) (fork
    (finish (stop 148 154 false 139 0))
    (finish (stop 279 287 true 139 696898287454081973172991196020261297061887))))))))))).

Theorem result : confirms 445546581992395530695971504563591004024887 0 data=true.
Proof. vm_compute;reflexivity. Qed.
