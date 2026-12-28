(* The input tree is proposed. The bounds and all equations are checked. *)
From Stdlib Require Import ZArith.
Require Import MixedTail BranchModel AllDigits.
Open Scope Z_scope.

Definition data : plan :=
  bundle 151 151 146 (fork (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 131 128 false 139 0))
    (finish (stop 263 259 true 139 128))) (fork
    (finish (stop 266 263 true 140 879072397413788780902132211006466292711488))
    (finish (stop 133 130 false 139 0)))) (fork (fork
    (finish (stop 269 265 true 141 1770257544191027226342152570018107429486624))
    (finish (stop 134 131 false 139 0))) (fork
    (finish (stop 265 262 true 139 584456272101389362321946289938904878415968))
    (finish (stop 134 131 false 139 0))))) (fork (fork (fork
    (finish (stop 266 263 true 139 595280895847968289238266834682085727272976))
    (finish (stop 135 131 false 139 0))) (fork
    (finish (stop 268 265 true 140 749211189338275319698391163682333210443856))
    (finish (stop 135 131 false 139 0)))) (fork (fork
    (finish (stop 266 263 true 139 514759444758786563924318043011433067708464))
    (finish (stop 135 131 false 139 0))) (fork
    (finish (stop 268 265 true 140 1073707839699189924823762421468533377466480))
    (finish (stop 135 131 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 266 269 true 139 551871395173165767113706879028314828933128))
    (finish (stop 136 139 false 139 0)))
    (finish (stop 267 267 true 139 136))) (fork
    (finish (stop 267 266 true 139 526617839167775775026856534850031881027656))
    (finish (stop 136 137 false 139 0)))) (fork (fork
    (finish (stop 267 265 true 139 457761154447525066553953257067480375885864))
    (finish (stop 136 136 false 139 0))) (fork
    (finish (stop 273 271 true 142 2880206965038329867161363942152180978417768))
    (finish (stop 136 136 false 139 0))))) (fork (fork (fork
    (finish (stop 269 266 true 140 839424267072013615736136087472496875405336))
    (finish (stop 136 135 false 139 0))) (fork
    (finish (stop 267 264 true 139 649500688788978357064844837828408599642200))
    (finish (stop 136 135 false 139 0)))) (fork (fork
    (finish (stop 269 266 true 140 717064277903929740555017074492544972226616))
    (finish (stop 136 135 false 139 0))) (fork
    (finish (stop 267 264 true 139 583924541636330403303150826352914250858616))
    (finish (stop 136 135 false 139 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 136 138 false 139 0)) (fork
    (finish (stop 268 272 true 139 132))
    (finish (stop 271 273 true 140 1045507708730531644095213478786320470203780)))) (fork
    (finish (stop 268 269 true 139 684492512564349165028592456704018165530692))
    (finish (stop 137 137 false 139 0)))) (fork (fork
    (finish (stop 272 271 true 141 1736980968836492101095526166249014510485540))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 270 269 true 140 725592372439391605766279800141879646879844))
    (finish (stop 137 136 false 139 0))))) (fork (fork (fork
    (finish (stop 268 267 true 139 675738670204879487994151602248208214917140))
    (finish (stop 137 135 false 139 0))) (fork
    (finish (stop 274 271 true 142 3055820308288310819454366234688501491695700))
    (finish (stop 137 135 false 139 0)))) (fork (fork
    (finish (stop 268 267 true 139 521873156801829080455946759795352270798900))
    (finish (stop 137 135 false 139 0))) (fork
    (finish (stop 268 267 true 139 655979332831839122941520399476591169634420))
    (finish (stop 137 135 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 267 264 true 139 453068857651695312173130839498461166632972))
    (finish (stop 137 135 false 139 0)))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 268 269 true 139 447305916056819383342693314148478127964236))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 276 275 true 143 5638976121465635850913941249255602860851244))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 272 271 true 141 1613648891568995354350462724100301166477420))
    (finish (stop 137 134 false 139 0))))) (fork (fork (fork
    (finish (stop 270 268 true 140 1107374074953593207752896459062757610749980))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 270 268 true 140 1063038239651457945470026175701588971094108))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 268 267 true 139 567651033658833857465508129247407495970876))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 272 270 true 141 1655133432703444686285854090548120580522108))
    (finish (stop 137 134 false 139 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 135 135 false 139 0))
    (finish (stop 267 267 true 139 130))) (fork
    (finish (stop 270 270 true 140 914211536247494209451442053917361181818946))
    (finish (stop 137 136 false 139 0)))) (fork (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 273 285 true 140 926035503482522540367482828149829134188578))
    (finish (stop 274 289 true 140 1118292927978859467086192377707836833914914)))
    (finish (stop 145 155 false 139 0)))
    (finish (stop 144 153 false 139 0)))
    (finish (stop 143 150 false 139 0)))
    (finish (stop 142 148 false 139 0)))
    (finish (stop 141 144 false 139 0)))
    (finish (stop 140 142 false 139 0))) (fork
    (finish (stop 272 272 true 140 739267981988045216434875667606666290921570))
    (finish (stop 139 140 false 139 0))))) (fork (fork (fork
    (finish (stop 269 267 true 139 636928907492683277853671849058757708349458))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 269 267 true 139 666519531080941337960089172543560455553106))
    (finish (stop 138 138 false 139 0)))) (fork (fork
    (finish (stop 271 269 true 140 944418531672527901586456259659081149579314))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 273 270 true 141 1394626013177533733850674367646137529139314))
    (finish (stop 138 138 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 270 274 true 140 956583443830523069165445786423177902112778))
    (finish (stop 138 142 false 139 0)))
    (finish (stop 269 270 true 139 138))) (fork
    (finish (stop 269 269 true 139 680686603504697273535324103888745774710858))
    (finish (stop 138 140 false 139 0)))) (fork (fork
    (finish (stop 271 270 true 140 933239524784405049189639234567993768804394))
    (finish (stop 138 139 false 139 0))) (fork
    (finish (stop 271 270 true 140 812807467147025056633655510604354949218410))
    (finish (stop 138 139 false 139 0))))) (fork (fork (fork
    (finish (stop 271 269 true 140 1139843111903846390469898341388057906774042))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 269 267 true 139 643382573050447792136025797439846329876570))
    (finish (stop 138 138 false 139 0)))) (fork (fork
    (finish (stop 269 267 true 139 634677751226064875924050850795328603422778))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 271 269 true 140 805788644868782281481271070398427124727930))
    (finish (stop 138 138 false 139 0))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 276 278 true 143 5628282577649754492898574070029317637010950))
    (finish (stop 138 141 false 139 0)))
    (finish (stop 269 269 true 139 134))) (fork
    (finish (stop 273 272 true 141 1601787429903900302829733130557842427740230))
    (finish (stop 138 139 false 139 0)))) (fork (fork
    (finish (stop 271 270 true 140 1059398007186542562044851962816292745904166))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 269 267 true 139 585260099041985873130933812088219914731622))
    (finish (stop 138 138 false 139 0))))) (fork (fork (fork
    (finish (stop 275 272 true 142 3073410506468405149832308451267310493106198))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 269 266 true 139 567542006102541015520389033809442345320534))
    (finish (stop 138 137 false 139 0)))) (fork (fork
    (finish (stop 273 270 true 141 1740195411537395766098488277488326764658742))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 279 278 true 144 11155476834769125647719809755435657276162166))
    (finish (stop 138 137 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 270 274 true 140 760291741799464971400125718046340762304526))
    (finish (stop 138 137 false 139 0)))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 269 265 true 139 483171202375332565683426548585356005998670))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 271 270 true 140 947793815899353195275247386211813196562478))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 269 265 true 139 536564148146513850751588180795125573615726))
    (finish (stop 138 136 false 139 0))))) (fork (fork (fork
    (finish (stop 271 269 true 140 882173482944827336869278096079959168647198))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 277 273 true 143 5998978770821650581396316945702880177815646))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 269 265 true 139 479663680270454922975639434343984593371198))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 271 269 true 140 1045347431181122959759486794030391945592958))
    (finish (stop 138 136 false 139 0))))))))) (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 132 129 false 139 0))
    (finish (stop 264 260 true 139 129))) (fork
    (finish (stop 267 264 true 140 933823479244997133270940651686114017411137))
    (finish (stop 134 131 false 139 0)))) (fork (fork
    (finish (stop 268 264 true 140 1124076557663960318201216807556163037036577))
    (finish (stop 135 132 false 139 0))) (fork
    (finish (stop 266 263 true 139 627982273784005690970874620158980086825057))
    (finish (stop 135 132 false 139 0))))) (fork (fork (fork (fork
    (finish (stop 272 268 true 142 3182034226279286198198662816606089129230353))
    (finish (stop 136 133 false 139 0)))
    (finish (stop 136 132 false 139 0))) (fork
    (finish (stop 269 266 true 140 722597285615414137955782146871891706511441))
    (finish (stop 136 132 false 139 0)))) (fork (fork
    (finish (stop 275 273 true 143 5948389473816700695003232354195293773758513))
    (finish (stop 136 132 false 139 0))) (fork
    (finish (stop 267 264 true 139 564390207010275279634956477795034306969713))
    (finish (stop 136 132 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 267 270 true 139 581594052914051433706805618229667008882697))
    (finish (stop 137 140 false 139 0)))
    (finish (stop 268 268 true 139 137))) (fork
    (finish (stop 270 269 true 140 954378880308194667173885173514031283044425))
    (finish (stop 137 138 false 139 0)))) (fork (fork
    (finish (stop 270 268 true 140 830260805723256979773223026268554768941097))
    (finish (stop 137 137 false 139 0))) (fork
    (finish (stop 268 266 true 139 590393167370255393980705661045812597096553))
    (finish (stop 137 137 false 139 0))))) (fork (fork (fork
    (finish (stop 270 267 true 140 739947329298896683469405766151120147709977))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 268 265 true 139 529236275502745459780085376483573685551193))
    (finish (stop 137 136 false 139 0)))) (fork (fork
    (finish (stop 270 267 true 140 1131024073728719025713320515904124624044089))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 270 267 true 140 1057597596390276744444168279897935601205369))
    (finish (stop 137 136 false 139 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 137 139 false 139 0)) (fork (fork
    (finish (stop 271 276 true 140 1045347431181122959759486794030391945592965))
    (finish (stop 272 276 true 140 886886799022340990004077220597812414930565)))
    (finish (stop 139 142 false 139 0)))) (fork
    (finish (stop 271 271 true 140 801463324454226354723442970727043295084613))
    (finish (stop 138 138 false 139 0)))) (fork (fork
    (finish (stop 269 269 true 139 463185352708440836148494602001946857439269))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 269 269 true 139 595464235779811365087472134479362144600165))
    (finish (stop 138 137 false 139 0))))) (fork (fork (fork
    (finish (stop 271 269 true 140 1029095118442207935793489437548174007861269))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 283 282 true 146 44997404137948762317389871026185952898842709))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 271 269 true 140 963797600463017001491236294339799256399925))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 269 268 true 139 575842835421958114795895679426409755836533))
    (finish (stop 138 136 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 270 273 true 140 765203144840910228267375841836345459277837))
    (finish (stop 138 136 false 139 0)))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 269 270 true 139 484631896448689247250466356704847094349901))
    (finish (stop 138 135 false 139 0)))) (fork (fork
    (finish (stop 269 269 true 139 620832022327834126830467333407423644827693))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 271 270 true 140 739082002514314170857529964981788172353645))
    (finish (stop 138 135 false 139 0))))) (fork (fork (fork
    (finish (stop 273 271 true 141 1733758030234205086393919117786999735451677))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 273 271 true 141 1532033013152556492595843616734635133763677))
    (finish (stop 138 135 false 139 0)))) (fork (fork
    (finish (stop 273 271 true 141 1696414118044512621161274224455709345447997))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 271 269 true 140 784010573385842219819615095522793959194749))
    (finish (stop 138 135 false 139 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 136 136 false 139 0))
    (finish (stop 268 268 true 139 131))) (fork
    (finish (stop 279 279 true 144 11324368082774085776409664004028518648250435))
    (finish (stop 138 137 false 139 0)))) (fork (fork
    (finish (stop 274 272 true 141 1584388166829315155642847634615578742751267))
    (finish (stop 139 140 false 139 0))) (fork
    (finish (stop 272 271 true 140 739765346100531024892518158361655903256675))
    (finish (stop 139 140 false 139 0))))) (fork (fork (fork (fork
    (finish (stop 277 283 true 142 3121641641182447295054464224714789768134675))
    (finish (stop 141 143 false 139 0)))
    (finish (stop 141 142 false 139 0))) (fork
    (finish (stop 278 280 true 142 2991484405808290321294140293855070029611091))
    (finish (stop 141 142 false 139 0)))) (fork (fork
    (finish (stop 276 280 true 140 1074955321015811024651027168321702803275827)) (fork (fork (fork (fork (fork (fork
    (finish (stop 149 159 false 139 0))
    (finish (stop 277 293 true 140 891093163984791061391943009127182008049843)))
    (finish (stop 148 157 false 139 0)))
    (finish (stop 147 156 false 139 0)))
    (finish (stop 146 150 false 139 0)))
    (finish (stop 145 149 false 139 0)))
    (finish (stop 144 147 false 139 0)))) (fork
    (finish (stop 275 279 true 140 825766941645429567051015290514440703705203))
    (finish (stop 142 143 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 272 276 true 140 778645528327966645503847772023714117607435))
    (finish (stop 140 144 false 139 0)))
    (finish (stop 271 274 true 139 139))) (fork
    (finish (stop 273 274 true 140 872438678014946540846279566766712368922699))
    (finish (stop 140 142 false 139 0)))) (fork (fork
    (finish (stop 283 284 true 145 22694705340163674169608371577677889480425515))
    (finish (stop 140 141 false 139 0))) (fork
    (finish (stop 271 272 true 139 600814127934522227170476881300542646648939))
    (finish (stop 140 141 false 139 0))))) (fork (fork (fork
    (finish (stop 271 271 true 139 657330047207450690101600283760079004499995))
    (finish (stop 140 140 false 139 0))) (fork
    (finish (stop 275 275 true 141 1578024337987998013512438918539237943935067))
    (finish (stop 140 140 false 139 0)))) (fork (fork
    (finish (stop 273 272 true 140 1082297095825458030751741651419434449895483))
    (finish (stop 140 140 false 139 0))) (fork
    (finish (stop 271 271 true 139 555340822814971572372227359328645721096315))
    (finish (stop 140 140 false 139 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 140 143 false 139 0)) (fork (fork (fork
    (finish (stop 272 281 true 139 522673715590561479879743397015195972796551))
    (finish (stop 275 284 true 140 749773012951591597824573166256223398321287)))
    (finish (stop 143 151 false 139 0)))
    (finish (stop 142 146 false 139 0)))) (fork
    (finish (stop 274 275 true 140 1018310406358949051373934321260037488508999))
    (finish (stop 141 143 false 139 0)))) (fork (fork
    (finish (stop 274 274 true 140 937656768463513820239321489404316025356327))
    (finish (stop 141 142 false 139 0))) (fork
    (finish (stop 276 276 true 141 1429868770941287959291653046857313646805095))
    (finish (stop 141 142 false 139 0))))) (fork (fork (fork
    (finish (stop 272 272 true 139 470274384336962155458580265299343990325271))
    (finish (stop 141 141 false 139 0))) (fork
    (finish (stop 272 272 true 139 469975600031074527492092263173746285609047))
    (finish (stop 141 141 false 139 0)))) (fork (fork
    (finish (stop 274 273 true 140 1033680025408942869843337780567336367947831))
    (finish (stop 141 141 false 139 0))) (fork
    (finish (stop 272 272 true 139 593707659685307384127722846316577586937975))
    (finish (stop 141 141 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 278 282 true 142 3041677412950102561854723713331320398708751))
    (finish (stop 142 142 false 139 0)))
    (finish (stop 142 141 false 139 0))) (fork
    (finish (stop 273 276 true 139 551317822480676298803704956666600363130959))
    (finish (stop 142 141 false 139 0)))) (fork (fork
    (finish (stop 275 277 true 140 878250277309910696597903810262127744122927))
    (finish (stop 142 141 false 139 0))) (fork
    (finish (stop 277 278 true 141 1718757263028688630771363041440204343738479))
    (finish (stop 142 141 false 139 0))))) (fork (fork (fork
    (finish (stop 280 281 true 142 2947563173620999466762994295579790968619039))
    (finish (stop 143 146 false 139 0))) (fork
    (finish (stop 274 275 true 139 447450087096290122805887723335948328501343))
    (finish (stop 143 146 false 139 0)))) (fork (fork
    (finish (stop 275 278 true 139 483615143680918340255412048049775189164095))
    (finish (stop 144 147 false 139 0))) (fork
    (finish (stop 276 279 true 139 549896304944236556956813365609737429713023)) (fork
    (finish (stop 146 150 false 139 0))
    (finish (stop 277 282 true 139 696898287454081973172991196020261297061887))))))))))).

Theorem result : confirms 445546581992395530695971504563591004024921 0 data=true.
Proof. vm_compute;reflexivity. Qed.
