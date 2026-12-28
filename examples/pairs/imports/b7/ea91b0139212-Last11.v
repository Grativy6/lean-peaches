(* The input tree is proposed. The bounds and all equations are checked. *)
From Stdlib Require Import ZArith.
Require Import MixedTail BranchModel AllDigits.
Open Scope Z_scope.

Definition data : plan :=
  bundle 152 152 150 (fork (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 131 128 false 139 0))
    (finish (stop 263 259 true 139 128))) (fork
    (finish (stop 264 262 true 139 513558020945231381737941996435159669276736))
    (finish (stop 133 130 false 139 0)))) (fork (fork
    (finish (stop 271 266 true 142 3224638434862629529683906945883058856788000))
    (finish (stop 134 131 false 139 0))) (fork
    (finish (stop 267 263 true 140 731440518211943854054585150348702160781408))
    (finish (stop 134 131 false 139 0))))) (fork (fork (fork
    (finish (stop 268 265 true 140 699531654162097770728726911498272057065488))
    (finish (stop 135 131 false 139 0))) (fork
    (finish (stop 270 266 true 141 1570361861649225249183417974750260011991120))
    (finish (stop 135 131 false 139 0)))) (fork (fork
    (finish (stop 268 265 true 140 1063069540865902780362211301032084495138864))
    (finish (stop 135 131 false 139 0))) (fork
    (finish (stop 266 263 true 139 581845629050922794877929272110635791941744))
    (finish (stop 135 131 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 268 271 true 140 1049492305730315324682544329869125357504520))
    (finish (stop 136 139 false 139 0)))
    (finish (stop 267 267 true 139 136))) (fork
    (finish (stop 267 266 true 139 528073960785790394355252231750351599960136))
    (finish (stop 136 137 false 139 0)))) (fork (fork
    (finish (stop 289 286 true 150 713803090915939564546773968653935771442479144))
    (finish (stop 136 136 false 139 0))) (fork
    (finish (stop 267 265 true 139 618862022200509717454830776430286119895144))
    (finish (stop 136 136 false 139 0))))) (fork (fork (fork
    (finish (stop 271 267 true 141 1764479130682353968616431320675152442687512))
    (finish (stop 136 135 false 139 0))) (fork
    (finish (stop 275 271 true 143 5686130449021203609596068111886457927368792))
    (finish (stop 136 135 false 139 0)))) (fork (fork
    (finish (stop 267 264 true 139 619441204147752275183053804396814201258040))
    (finish (stop 136 135 false 139 0))) (fork
    (finish (stop 269 266 true 140 952110062644785820770522151594087455654008))
    (finish (stop 136 135 false 139 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 136 138 false 139 0)) (fork (fork (fork (fork (fork (fork
    (finish (stop 270 283 true 140 892900930800542528127894969900959786860676))
    (finish (stop 271 283 true 140 798782895554874385608872331224632343158916)))
    (finish (stop 142 153 false 139 0)))
    (finish (stop 141 150 false 139 0)))
    (finish (stop 140 148 false 139 0)))
    (finish (stop 139 143 false 139 0)))
    (finish (stop 138 141 false 139 0)))) (fork
    (finish (stop 268 269 true 139 506799420061419445143202712464622895497284))
    (finish (stop 137 137 false 139 0)))) (fork (fork
    (finish (stop 268 268 true 139 492306928602324854184618723359417140510756))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 270 269 true 140 989459116518542460000781801318870297870436))
    (finish (stop 137 136 false 139 0))))) (fork (fork (fork
    (finish (stop 270 268 true 140 884376027580433346021188674500604616245268))
    (finish (stop 137 135 false 139 0))) (fork
    (finish (stop 278 278 true 144 11333725175943203192867609124148543777407060))
    (finish (stop 137 135 false 139 0)))) (fork (fork
    (finish (stop 270 268 true 140 756371429016345002586515792313717153071156))
    (finish (stop 137 135 false 139 0))) (fork
    (finish (stop 268 267 true 139 559041393555236778162391558184466200395892))
    (finish (stop 137 135 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 271 273 true 141 1646307723891668845621354559431465703243788))
    (finish (stop 137 135 false 139 0)))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 278 277 true 144 11453681126214809858298378480529124836245580))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 268 268 true 139 526148765518767735117505275126741068677164))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 268 268 true 139 686186371343050282382227640873227070210156))
    (finish (stop 137 134 false 139 0))))) (fork (fork (fork
    (finish (stop 270 268 true 140 719040442440159932153099569223362953609244))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 268 267 true 139 565796574942387691878596155256526371553372))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 268 267 true 139 689963967128072057733553964919021606273084))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 268 267 true 139 609786001522321726526367296517728634929276))
    (finish (stop 137 134 false 139 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 133 131 false 139 0))
    (finish (stop 265 262 true 139 130))) (fork
    (finish (stop 270 268 true 141 1466488436084497931304126929378452644560962))
    (finish (stop 135 133 false 139 0)))) (fork (fork
    (finish (stop 275 273 true 143 5830836440077114454716299988555995639971874))
    (finish (stop 136 134 false 139 0))) (fork
    (finish (stop 269 266 true 140 783256983053166971272427149666510199324770))
    (finish (stop 136 134 false 139 0))))) (fork (fork (fork
    (finish (stop 270 268 true 140 1057867351173350235557069401626971605041170))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 270 268 true 140 780332851481133817386440726441538659287122))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 270 268 true 140 849056845664125379949187337797596474245170))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 270 268 true 140 945639380761304850301226418824642738258034))
    (finish (stop 137 134 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 269 273 true 139 597707297917534874401759167730354633786378))
    (finish (stop 139 143 false 139 0)))
    (finish (stop 270 273 true 139 138))) (fork
    (finish (stop 278 279 true 143 5741646206994991617636363126561162525671498))
    (finish (stop 139 141 false 139 0)))) (fork (fork
    (finish (stop 270 271 true 139 577499620274929330994860185750632463859754))
    (finish (stop 139 140 false 139 0))) (fork
    (finish (stop 272 272 true 140 925385575521046848242684742042904411766890))
    (finish (stop 139 140 false 139 0))))) (fork (fork (fork
    (finish (stop 277 276 true 142 3175259510512114298293938576706734718451738))
    (finish (stop 140 141 false 139 0))) (fork
    (finish (stop 271 271 true 139 575248845152580433900215040065623082139738))
    (finish (stop 140 141 false 139 0)))) (fork (fork
    (finish (stop 275 277 true 140 1094025706584494816434384113344885389525050)) (fork (fork (fork
    (finish (stop 145 149 false 139 0))
    (finish (stop 278 286 true 141 1720016066789184843422540019444827760393402)))
    (finish (stop 144 148 false 139 0)))
    (finish (stop 143 146 false 139 0)))) (fork
    (finish (stop 274 276 true 140 1006300029576945271077064557827596543328378))
    (finish (stop 141 142 false 139 0))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 137 139 false 139 0)) (fork (fork
    (finish (stop 140 144 false 139 0))
    (finish (stop 269 275 true 139 643698448059163689792736997362901635593478)))
    (finish (stop 139 142 false 139 0))))
    (finish (stop 269 269 true 139 134))) (fork
    (finish (stop 271 271 true 140 973109178861747820037230078014750235557958))
    (finish (stop 138 139 false 139 0)))) (fork (fork
    (finish (stop 281 279 true 145 22308751517934737364125256014419796831502374))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 269 267 true 139 563751316949094217868283221476333173342310))
    (finish (stop 138 138 false 139 0))))) (fork (fork (fork
    (finish (stop 269 266 true 139 463816178658785247384961665171374261403670))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 275 272 true 142 2838732704164347813600065691633602967634006))
    (finish (stop 138 137 false 139 0)))) (fork (fork
    (finish (stop 273 270 true 141 1537478538115441426492315150803177375268918))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 269 266 true 139 539602763344878168437046283734926441316470))
    (finish (stop 138 137 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 270 274 true 140 807337865122966610045180194414960551002126))
    (finish (stop 138 137 false 139 0)))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 269 265 true 139 638260956606070891815031485560263526056014))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 273 271 true 141 1684710488687544653445044269689899206049838))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 271 270 true 140 937426745589347747580490246902700629295214))
    (finish (stop 138 136 false 139 0))))) (fork (fork (fork
    (finish (stop 269 265 true 139 618321231870611091209341481398290490589214))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 273 270 true 141 1743526771588027930510319122088364775309406))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 269 265 true 139 664042738426909428058150310976076394790974))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 271 269 true 140 871122859317602466466238995025326621327486))
    (finish (stop 138 136 false 139 0))))))))) (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 133 132 false 139 0))
    (finish (stop 265 264 true 139 129))) (fork
    (finish (stop 270 267 true 141 1571323977124643057426452434969357268811841))
    (finish (stop 135 133 false 139 0)))) (fork (fork
    (finish (stop 275 273 true 143 5988527646021191858249027508631836446162977))
    (finish (stop 136 133 false 139 0))) (fork
    (finish (stop 269 267 true 140 930335121630073625122286090433006778974305))
    (finish (stop 136 133 false 139 0))))) (fork (fork (fork
    (finish (stop 268 265 true 139 550758072540387789655802391053077295661073))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 268 265 true 139 592478435400027838731878409088323670769745))
    (finish (stop 137 136 false 139 0)))) (fork (fork
    (finish (stop 268 265 true 139 577621794255697313391198994848902274875441))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 268 265 true 139 556345719179784968772142637466217661595761))
    (finish (stop 137 136 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 270 273 true 140 1097245499830390503317650978128129424906249))
    (finish (stop 138 141 false 139 0)))
    (finish (stop 269 271 true 139 137))) (fork
    (finish (stop 273 274 true 141 1430831396181225787527144440295615019089993))
    (finish (stop 138 139 false 139 0)))) (fork (fork
    (finish (stop 269 269 true 139 689470717396805888253298584992177117462569))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 275 274 true 142 2967243121513550276165298327517534615502953))
    (finish (stop 138 138 false 139 0))))) (fork (fork (fork
    (finish (stop 269 268 true 139 473490520721975576185514200972752588898329))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 271 269 true 140 938631321675050428542405906043810638463065))
    (finish (stop 138 137 false 139 0)))) (fork (fork
    (finish (stop 269 268 true 139 642042981343245722359834732329675117297721))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 271 269 true 140 833691798956299235485267788207832118067321))
    (finish (stop 138 137 false 139 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 138 140 false 139 0))
    (finish (stop 270 272 true 139 133))) (fork
    (finish (stop 273 275 true 140 952133648754424116325891710094738712428613))
    (finish (stop 140 141 false 139 0)))) (fork (fork
    (finish (stop 276 278 true 140 778595832895718960577797743541203106791461)) (fork
    (finish (stop 144 148 false 139 0))
    (finish (stop 277 284 true 140 953459740954994401386124316002543781430693)))) (fork
    (finish (stop 277 281 true 141 1417947903713921244227980097636428289146981))
    (finish (stop 142 145 false 139 0))))) (fork (fork (fork (fork
    (finish (stop 290 295 true 148 178710936558839751597594132809723085363085333))
    (finish (stop 142 145 false 139 0)))
    (finish (stop 142 144 false 139 0))) (fork
    (finish (stop 275 276 true 140 913979839285403733085380118907896828264533))
    (finish (stop 142 144 false 139 0)))) (fork (fork
    (finish (stop 284 286 true 144 11214698440296696607339410302688467064193077))
    (finish (stop 143 146 false 139 0))) (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 277 295 true 140 1126775128204596974700463963785738495983733))
    (finish (stop 278 295 true 140 891093163984791061391943009127182008049781)))
    (finish (stop 149 165 false 139 0)))
    (finish (stop 148 158 false 139 0)))
    (finish (stop 147 156 false 139 0)))
    (finish (stop 146 153 false 139 0)))
    (finish (stop 145 151 false 139 0)))
    (finish (stop 144 147 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 272 276 true 140 990303228202090100846548521049005824049165))
    (finish (stop 140 139 false 139 0)))
    (finish (stop 140 138 false 139 0))) (fork
    (finish (stop 275 276 true 141 1600642348429583941635319644862336204800077))
    (finish (stop 140 138 false 139 0)))) (fork (fork
    (finish (stop 271 272 true 139 508598496313250484641043773645489363222573))
    (finish (stop 140 138 false 139 0))) (fork
    (finish (stop 271 272 true 139 456714597830222911320026570094082179203181))
    (finish (stop 140 138 false 139 0))))) (fork (fork (fork
    (finish (stop 271 271 true 139 675163006571935024601514157729341379706909))
    (finish (stop 140 138 false 139 0))) (fork
    (finish (stop 271 271 true 139 687107215257601330673741934269047936909405))
    (finish (stop 140 138 false 139 0)))) (fork (fork
    (finish (stop 273 273 true 140 804357340686003226305971758191364907466813))
    (finish (stop 140 138 false 139 0))) (fork
    (finish (stop 271 271 true 139 479117572624681356556431447263929641730173))
    (finish (stop 140 138 false 139 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 137 138 false 139 0))
    (finish (stop 269 270 true 139 131))) (fork (fork
    (finish (stop 275 280 true 141 1791273919055794506047553524084648324366403))
    (finish (stop 280 283 true 143 5781805048180063889452065772770529553227587)))
    (finish (stop 140 142 false 139 0)))) (fork (fork
    (finish (stop 274 272 true 141 1650392856851657325794071384091402814095395))
    (finish (stop 139 140 false 139 0))) (fork
    (finish (stop 274 272 true 141 1814731583077910162738089788124794569359459))
    (finish (stop 139 140 false 139 0))))) (fork (fork (fork
    (finish (stop 274 271 true 141 1708242339886229673218429475675152695951379))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 270 268 true 139 625456161894011385573625500936597546205267))
    (finish (stop 139 139 false 139 0)))) (fork (fork
    (finish (stop 272 270 true 140 1026804216181985656518570158690350110081075))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 272 270 true 140 1107087413129340732224122824366293390458995))
    (finish (stop 139 139 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 271 275 true 140 905990620979837216774416309351192130191371))
    (finish (stop 139 143 false 139 0)))
    (finish (stop 270 271 true 139 139))) (fork
    (finish (stop 270 270 true 139 530840202782111886499512838916621557825611))
    (finish (stop 139 141 false 139 0)))) (fork (fork
    (finish (stop 270 269 true 139 607577839658910909264554926875616217137195))
    (finish (stop 139 140 false 139 0))) (fork
    (finish (stop 270 269 true 139 562742130449001457067039870016169214738539))
    (finish (stop 139 140 false 139 0))))) (fork (fork (fork
    (finish (stop 272 270 true 140 788299134966265815949502944026386799525915))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 270 268 true 139 525970792723914040975639033943839807111259))
    (finish (stop 139 139 false 139 0)))) (fork (fork
    (finish (stop 272 270 true 140 904707779053090392989223495005283547086907))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 270 268 true 139 479117572624681356556431447263929641730171))
    (finish (stop 139 139 false 139 0))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 273 276 true 141 1706491849732042168821169907253775957713927))
    (finish (stop 139 142 false 139 0)))
    (finish (stop 270 270 true 139 135))) (fork
    (finish (stop 276 275 true 142 3226801521042107733234151541273594135838791))
    (finish (stop 139 140 false 139 0)))) (fork (fork
    (finish (stop 272 271 true 140 845178038629599688593599366963637260386343))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 270 268 true 139 562036544036598300805771232339495166672999))
    (finish (stop 139 139 false 139 0))))) (fork (fork (fork
    (finish (stop 270 267 true 139 568660857925189705838425703437225542287383))
    (finish (stop 139 138 false 139 0))) (fork
    (finish (stop 276 273 true 142 3172393756035071897119548581290696306065495))
    (finish (stop 139 138 false 139 0)))) (fork (fork
    (finish (stop 270 267 true 139 455744502383629750330397029195808887537719))
    (finish (stop 139 138 false 139 0))) (fork
    (finish (stop 272 270 true 140 772781255277451250525323733477545608216695))
    (finish (stop 139 138 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 271 275 true 140 837707403067612021613143067979482450624527))
    (finish (stop 139 138 false 139 0)))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 270 266 true 139 614985861625354273736943487801222458507343))
    (finish (stop 139 137 false 139 0)))) (fork (fork
    (finish (stop 274 272 true 141 1539865060284258048761521086186827607441455))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 270 266 true 139 510702688260522527528371710630311189545071))
    (finish (stop 139 137 false 139 0))))) (fork (fork (fork
    (finish (stop 272 270 true 140 980514812183967546950871601345568857653279))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 274 271 true 141 1633331950857691897793161387276108069601375))
    (finish (stop 139 137 false 139 0)))) (fork (fork
    (finish (stop 272 270 true 140 916059361929968922626214848214913781858367))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 270 266 true 139 127))
    (finish (stop 139 137 false 139 0)))))))))).

Theorem result : confirms 445546581992395530695971504563591004024890 0 data=true.
Proof. vm_compute;reflexivity. Qed.
