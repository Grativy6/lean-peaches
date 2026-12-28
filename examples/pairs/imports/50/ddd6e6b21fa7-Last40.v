(* The input tree is proposed. The bounds and all equations are checked. *)
From Stdlib Require Import ZArith.
Require Import MixedTail BranchModel AllDigits.
Open Scope Z_scope.

Definition data : plan :=
  bundle 155 155 146 (fork (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 131 128 false 139 0))
    (finish (stop 263 259 true 139 128))) (fork
    (finish (stop 268 265 true 141 1501037557028603966641618179081334956228672))
    (finish (stop 133 130 false 139 0)))) (fork (fork
    (finish (stop 269 265 true 141 1742829853715388830353323441655238503694368))
    (finish (stop 134 131 false 139 0))) (fork
    (finish (stop 269 265 true 141 1481248381561799695128541906083306731995232))
    (finish (stop 134 131 false 139 0))))) (fork (fork (fork
    (finish (stop 268 265 true 140 898687228861743284513496589751180768313360))
    (finish (stop 135 131 false 139 0))) (fork
    (finish (stop 268 265 true 140 874308829689156433948748499640295324909648))
    (finish (stop 135 131 false 139 0)))) (fork (fork
    (finish (stop 268 265 true 140 853467184962984584620252526648033091256368))
    (finish (stop 135 131 false 139 0))) (fork
    (finish (stop 268 265 true 140 1129195133155235453022258943392876081447024))
    (finish (stop 135 131 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 270 272 true 141 1537406029157918230635681255486000022384648))
    (finish (stop 136 139 false 139 0)))
    (finish (stop 267 267 true 139 136))) (fork
    (finish (stop 269 268 true 140 799453797686202689958576732535368674443336))
    (finish (stop 136 137 false 139 0)))) (fork (fork
    (finish (stop 267 265 true 139 693193063895105110009602378154490646757416))
    (finish (stop 136 136 false 139 0))) (fork
    (finish (stop 267 265 true 139 514849754992246860215968503926473963339880))
    (finish (stop 136 136 false 139 0))))) (fork (fork (fork
    (finish (stop 267 264 true 139 516095884101159729933648845672351252086808))
    (finish (stop 136 135 false 139 0))) (fork
    (finish (stop 275 271 true 143 5790591361869062263532705429125058332196952))
    (finish (stop 136 135 false 139 0)))) (fork (fork
    (finish (stop 267 264 true 139 538026328859516905789142411024090198442040))
    (finish (stop 136 135 false 139 0))) (fork
    (finish (stop 269 266 true 140 1137904234983618221821524687251832899108984))
    (finish (stop 136 135 false 139 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 135 135 false 139 0))
    (finish (stop 267 266 true 139 132))) (fork (fork (fork
    (finish (stop 271 275 true 140 772795494555223760082982489803987947094084))
    (finish (stop 270 275 true 139 593393440941781193422733969803747767968324)))
    (finish (stop 139 141 false 139 0)))
    (finish (stop 138 139 false 139 0)))) (fork (fork
    (finish (stop 270 269 true 140 982473656783852729598415785629646457929764))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 270 269 true 140 918144265269527177676978130768205629620324))
    (finish (stop 137 136 false 139 0))))) (fork (fork (fork
    (finish (stop 272 270 true 141 1778545046709020388873635610273266163253268))
    (finish (stop 137 135 false 139 0))) (fork
    (finish (stop 268 267 true 139 560439666152463189649801362113290076946516))
    (finish (stop 137 135 false 139 0)))) (fork (fork
    (finish (stop 268 267 true 139 628760534677794029107851176931677932879924))
    (finish (stop 137 135 false 139 0))) (fork
    (finish (stop 270 268 true 140 713784799912533544422361160914062794555508))
    (finish (stop 137 135 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 267 264 true 139 657692207153631562583339506204789431042060))
    (finish (stop 137 135 false 139 0)))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 276 276 true 143 5839669574924245666993869128756017217142860))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 268 268 true 139 455055856897222417035955498690862181777452))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 272 271 true 141 1783281977628075801989732547567393110491244))
    (finish (stop 137 134 false 139 0))))) (fork (fork (fork
    (finish (stop 272 270 true 141 1626420571105667290807213719705933909590044))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 268 267 true 139 615803296009326513361041314229393479958620))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 268 267 true 139 587629750452541541582078741193786377895996))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 268 267 true 139 479117572624681356556431447263929641730172))
    (finish (stop 137 134 false 139 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 133 131 false 139 0))
    (finish (stop 265 262 true 139 130))) (fork
    (finish (stop 268 266 true 140 1093006119082212251350173447618974866997314))
    (finish (stop 135 133 false 139 0)))) (fork (fork
    (finish (stop 277 274 true 144 11327687285332982658995804482981026403975202))
    (finish (stop 136 134 false 139 0))) (fork
    (finish (stop 267 265 true 139 531125988567800664891032049452128432816226))
    (finish (stop 136 134 false 139 0))))) (fork (fork (fork
    (finish (stop 268 266 true 139 478059048401129379020211257032787866157074))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 270 268 true 140 698989131740604773402387924622659043721298))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 268 266 true 139 522341299695314990135342734933410661269554))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 270 268 true 140 757160167870986919186958192905130998759538))
    (finish (stop 137 134 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 271 275 true 140 826174444424575593726086106881478665758730))
    (finish (stop 139 143 false 139 0)))
    (finish (stop 270 273 true 139 138))) (fork
    (finish (stop 272 273 true 140 741401081503376336424928217234578232836170))
    (finish (stop 139 141 false 139 0)))) (fork (fork
    (finish (stop 270 271 true 139 625687407157210298477159669662127795208234))
    (finish (stop 139 140 false 139 0))) (fork
    (finish (stop 270 271 true 139 556578770231983445975421600263458376384618))
    (finish (stop 139 140 false 139 0))))) (fork (fork (fork
    (finish (stop 272 273 true 139 488376953048901916004202425431952092823578))
    (finish (stop 141 142 false 139 0))) (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 279 292 true 142 2886818672968806543440473383182053484265562))
    (finish (stop 274 289 true 139 696078077827271401413587031889062931079258)))
    (finish (stop 147 159 false 139 0)))
    (finish (stop 146 157 false 139 0)))
    (finish (stop 145 152 false 139 0)))
    (finish (stop 144 150 false 139 0)))
    (finish (stop 143 147 false 139 0)))
    (finish (stop 142 145 false 139 0)))) (fork (fork
    (finish (stop 275 275 true 141 1736649183830636150932469625354667002167354))
    (finish (stop 140 141 false 139 0))) (fork
    (finish (stop 271 271 true 139 589369059507065418718564820071822542241914))
    (finish (stop 140 141 false 139 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 137 138 false 139 0)) (fork (fork
    (finish (stop 277 280 true 143 5923635443359696771970425166172221025026182))
    (finish (stop 276 280 true 142 3187412701104497145810215919452330194035334)))
    (finish (stop 139 142 false 139 0)))) (fork
    (finish (stop 269 268 true 139 488205646408392403774202007122933220114502))
    (finish (stop 138 139 false 139 0)))) (fork (fork
    (finish (stop 273 271 true 141 1755392338181194807383938620378145873723430))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 275 273 true 142 2908283449677652645414963172122672079306854))
    (finish (stop 138 138 false 139 0))))) (fork (fork (fork
    (finish (stop 271 269 true 140 952571864440738667691892539360140242976790))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 277 273 true 143 5707139934451479382455030928023396001251414))
    (finish (stop 138 137 false 139 0)))) (fork (fork
    (finish (stop 273 270 true 141 1517328022895468120902926551517698669412406))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 271 269 true 140 983501110993242394025018459129668073160822))
    (finish (stop 138 137 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 272 275 true 141 1419889805135373191920819245399411272515598))
    (finish (stop 138 137 false 139 0)))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 273 272 true 141 1732918380164534062454161886260492809273422))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 273 271 true 141 1449352848640226389445979785869237606678574))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 275 273 true 142 3088380829912507043281685024234233661489262))
    (finish (stop 138 136 false 139 0))))) (fork (fork (fork
    (finish (stop 279 276 true 144 11332439707000987122804785726738880587104286))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 275 272 true 142 2826486678778070610751154051494328471126110))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 271 269 true 140 705852820594487455447736590503130834141246))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 271 269 true 140 784010573385842219819615095522793959194750))
    (finish (stop 138 136 false 139 0))))))))) (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 132 129 false 139 0))
    (finish (stop 264 260 true 139 129))) (fork
    (finish (stop 269 266 true 141 1406124656177689643626914463589956367417409))
    (finish (stop 134 131 false 139 0)))) (fork (fork
    (finish (stop 268 264 true 140 1113612799056766321839448813033277796384801))
    (finish (stop 135 132 false 139 0))) (fork
    (finish (stop 266 263 true 139 613498485014173179503244978247908448010337))
    (finish (stop 135 132 false 139 0))))) (fork (fork (fork
    (finish (stop 269 266 true 140 827485198882495898291434253296447213535249))
    (finish (stop 136 132 false 139 0))) (fork
    (finish (stop 269 266 true 140 1115359377995696935581728896879791783805009))
    (finish (stop 136 132 false 139 0)))) (fork (fork
    (finish (stop 267 264 true 139 562457905593551604967991495688255719866417))
    (finish (stop 136 132 false 139 0))) (fork
    (finish (stop 273 272 true 142 3172675817107201160735689304672502133293169))
    (finish (stop 136 132 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 273 276 true 142 3163653119110196401079998346724576811069449))
    (finish (stop 137 140 false 139 0)))
    (finish (stop 268 268 true 139 137))) (fork
    (finish (stop 268 267 true 139 549496971591900155221663902594251096064073))
    (finish (stop 137 138 false 139 0)))) (fork (fork
    (finish (stop 268 266 true 139 558824497164620260069361075086196918452265))
    (finish (stop 137 137 false 139 0))) (fork
    (finish (stop 268 266 true 139 601057335119375998496597249748603315945577))
    (finish (stop 137 137 false 139 0))))) (fork (fork (fork
    (finish (stop 278 274 true 144 11364404539603699259827982205690860145737753))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 268 265 true 139 589995454271629850216387823910696421163097))
    (finish (stop 137 136 false 139 0)))) (fork (fork
    (finish (stop 272 268 true 141 1594526428406474099842704043455315697467449))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 270 267 true 140 898345448671277543543308963619868078243961))
    (finish (stop 137 136 false 139 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 136 136 false 139 0))
    (finish (stop 268 267 true 139 133))) (fork
    (finish (stop 278 279 true 143 5948303153785991249137975202782660630937669)) (fork (fork
    (finish (stop 141 145 false 139 0))
    (finish (stop 273 278 true 140 1061516828631153965293461718721007292157637)))
    (finish (stop 140 141 false 139 0))))) (fork (fork
    (finish (stop 275 273 true 142 3067051558451849253863997387899779493658661))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 275 273 true 142 3189089522258900087165472550402125054607461))
    (finish (stop 138 137 false 139 0))))) (fork (fork (fork
    (finish (stop 271 269 true 140 996474097778135289755575295632669646258197))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 269 268 true 139 516572692139276568494030250876936887730261))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 269 268 true 139 673919534667632185148082712172204774129717))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 269 268 true 139 447428777205168962146404686946846227038325))
    (finish (stop 138 136 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 274 276 true 142 2830063817854472537392068816371583164645389))
    (finish (stop 138 136 false 139 0)))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 269 270 true 139 517555888075827337091186770515823297560653))
    (finish (stop 138 135 false 139 0)))) (fork (fork
    (finish (stop 273 272 true 141 1736175086007211651138717937704175677734957))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 273 272 true 141 1521885969186982633293516629645612648759405))
    (finish (stop 138 135 false 139 0))))) (fork (fork (fork
    (finish (stop 275 272 true 142 2852001030761965607000867451191101476569117))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 271 269 true 140 841946729939570060396838351198533638422621))
    (finish (stop 138 135 false 139 0)))) (fork (fork
    (finish (stop 271 269 true 140 796946497203890621088299219772231435419709))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 269 268 true 139 566229858556441603203055346766462303862909))
    (finish (stop 138 135 false 139 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 134 132 false 139 0))
    (finish (stop 266 263 true 139 131))) (fork
    (finish (stop 267 266 true 139 539291562826024396181671136177214717952067))
    (finish (stop 136 134 false 139 0)))) (fork (fork
    (finish (stop 268 266 true 139 550774104714230440207205796361945221169187))
    (finish (stop 137 135 false 139 0))) (fork
    (finish (stop 274 270 true 142 3098374834720986184422523444222088374648931))
    (finish (stop 137 135 false 139 0))))) (fork (fork (fork
    (finish (stop 271 269 true 140 1054006084857940521689856317411167858327571))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 269 267 true 139 513586132580866630917365227295716036051027))
    (finish (stop 138 135 false 139 0)))) (fork (fork
    (finish (stop 269 267 true 139 502787128565593683137479726807647835390003))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 283 282 true 146 45037530348798530086018801413351087246671987))
    (finish (stop 138 135 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 271 275 true 140 1100141096636545678723795412864031104118795))
    (finish (stop 139 143 false 139 0)))
    (finish (stop 270 271 true 139 139))) (fork
    (finish (stop 278 277 true 143 5622708946587280919584305181976399569748043))
    (finish (stop 139 141 false 139 0)))) (fork (fork
    (finish (stop 272 271 true 140 1018672544430848114558589823837755685208107))
    (finish (stop 139 140 false 139 0))) (fork
    (finish (stop 274 272 true 141 1622671732742758231574354794669454779220075))
    (finish (stop 139 140 false 139 0))))) (fork (fork (fork
    (finish (stop 272 270 true 140 895653246274489690238335827664538079068187))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 276 274 true 142 2803376992106638355623429858822316615532635))
    (finish (stop 139 139 false 139 0)))) (fork (fork
    (finish (stop 270 268 true 139 479230310843061818296540546870785672740923))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 272 270 true 140 1072570020534798036836556762624933402509435))
    (finish (stop 139 139 false 139 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 138 139 false 139 0))
    (finish (stop 270 270 true 139 135))) (fork
    (finish (stop 271 273 true 139 664021627858553185546713406350270243274823))
    (finish (stop 140 141 false 139 0)))) (fork (fork
    (finish (stop 272 273 true 139 640457778775688127549988265061335831674919))
    (finish (stop 141 142 false 139 0))) (fork
    (finish (stop 282 282 true 144 11288540848920760253058776878589201512136807))
    (finish (stop 141 142 false 139 0))))) (fork (fork (fork (fork
    (finish (stop 282 289 true 143 6005006703422362170004881600023048921284631))
    (finish (stop 144 148 false 139 0)))
    (finish (stop 144 147 false 139 0))) (fork
    (finish (stop 282 287 true 142 3038138472685531133451357913357958021906519)) (fork (fork
    (finish (stop 147 153 false 139 0))
    (finish (stop 277 284 true 139 512260541993169120608981704182896422760151)))
    (finish (stop 146 150 false 139 0))))) (fork (fork
    (finish (stop 274 275 true 139 482784283599321218159952206609369507299383))
    (finish (stop 143 146 false 139 0))) (fork
    (finish (stop 280 283 true 142 3125381885017173853977771849467727473279095))
    (finish (stop 143 146 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 275 284 true 139 593777708991732212375301309381078981731343))
    (finish (stop 145 153 false 139 0)))
    (finish (stop 276 282 true 139 143))) (fork
    (finish (stop 278 282 true 140 746290913187169748121845726950960022945871))
    (finish (stop 145 151 false 139 0)))) (fork (fork
    (finish (stop 280 286 true 140 893561765639541525930297358686595235971119)) (fork (fork (fork (fork (fork (fork
    (finish (stop 153 165 false 139 0))
    (finish (stop 281 299 true 140 891093163984791061391943009127182008049839)))
    (finish (stop 152 163 false 139 0)))
    (finish (stop 151 162 false 139 0)))
    (finish (stop 150 158 false 139 0)))
    (finish (stop 149 157 false 139 0)))
    (finish (stop 148 155 false 139 0)))) (fork
    (finish (stop 281 286 true 141 1492510596440493572798554003437516918620271))
    (finish (stop 146 151 false 139 0))))) (fork (fork (fork
    (finish (stop 276 279 true 139 607920447472880885844078684651603995131935))
    (finish (stop 145 149 false 139 0))) (fork
    (finish (stop 278 280 true 140 906527772255866400677897285184156059304031))
    (finish (stop 145 149 false 139 0)))) (fork (fork
    (finish (stop 277 281 true 139 601222585059271271497996019209180083650623))
    (finish (stop 146 150 false 139 0))) (fork
    (finish (stop 280 285 true 140 908894202045826635910673576450252892799103)) (fork
    (finish (stop 148 154 false 139 0))
    (finish (stop 279 287 true 139 696898287454081973172991196020261297061887))))))))))).

Theorem result : confirms 445546581992395530695971504563591004024919 0 data=true.
Proof. vm_compute;reflexivity. Qed.
