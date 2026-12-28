(* The input tree is proposed. The bounds and all equations are checked. *)
From Stdlib Require Import ZArith.
Require Import MixedTail BranchModel AllDigits.
Open Scope Z_scope.

Definition data : plan :=
  bundle 152 152 147 (fork (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 131 128 false 139 0))
    (finish (stop 263 259 true 139 128))) (fork
    (finish (stop 268 265 true 141 1474560539494569591948543650506433877770304))
    (finish (stop 133 130 false 139 0)))) (fork (fork
    (finish (stop 269 265 true 141 1523065186731731676964636038778338261598240))
    (finish (stop 134 131 false 139 0))) (fork
    (finish (stop 275 271 true 144 11370744164758591127382369398223086548942944))
    (finish (stop 134 131 false 139 0))))) (fork (fork (fork
    (finish (stop 266 263 true 139 677307177636577591688130344626898773999632))
    (finish (stop 135 131 false 139 0))) (fork
    (finish (stop 268 265 true 140 988097814898455307220362764906192191881296))
    (finish (stop 135 131 false 139 0)))) (fork (fork
    (finish (stop 268 265 true 140 1001852176588354893825116566431141587845168))
    (finish (stop 135 131 false 139 0))) (fork
    (finish (stop 266 263 true 139 601725562955881996673078610504188625420400))
    (finish (stop 135 131 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 270 272 true 141 1665665446507274131270808230729400744525832))
    (finish (stop 136 139 false 139 0)))
    (finish (stop 267 267 true 139 136))) (fork
    (finish (stop 271 269 true 141 1654664243756689559090367251897361438343240))
    (finish (stop 136 137 false 139 0)))) (fork (fork
    (finish (stop 267 265 true 139 506770203808544476966416565083820173295656))
    (finish (stop 136 136 false 139 0))) (fork
    (finish (stop 273 271 true 142 2979751582722228734385188691455471654010984))
    (finish (stop 136 136 false 139 0))))) (fork (fork (fork
    (finish (stop 267 264 true 139 522129785561473957184521074504017299636248))
    (finish (stop 136 135 false 139 0))) (fork
    (finish (stop 275 271 true 143 5877111400436416606022192382904650388471896))
    (finish (stop 136 135 false 139 0)))) (fork (fork
    (finish (stop 277 273 true 144 11480319372914346454628768037420873723936824))
    (finish (stop 136 135 false 139 0))) (fork
    (finish (stop 267 264 true 139 473673054753946341141017453545021350346872))
    (finish (stop 136 135 false 139 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 135 135 false 139 0))
    (finish (stop 267 266 true 139 132))) (fork (fork (fork
    (finish (stop 269 274 true 139 585263247248369012165930889582282679517252))
    (finish (stop 272 277 true 140 939969374854064191435174686561832022684228)))
    (finish (stop 139 141 false 139 0)))
    (finish (stop 138 139 false 139 0)))) (fork (fork
    (finish (stop 268 268 true 139 644238722248099310193973368741218593275940))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 270 269 true 140 983399345220000647987766529233175565041764))
    (finish (stop 137 136 false 139 0))))) (fork (fork (fork
    (finish (stop 274 271 true 142 3167215681760572802903764687314081621737492))
    (finish (stop 137 135 false 139 0))) (fork
    (finish (stop 270 268 true 140 878736389124334294597407682881289273213012))
    (finish (stop 137 135 false 139 0)))) (fork (fork
    (finish (stop 270 268 true 140 1124773496179862144070892563226684066627636))
    (finish (stop 137 135 false 139 0))) (fork
    (finish (stop 270 268 true 140 900131931097612470476491680308884861354100))
    (finish (stop 137 135 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 271 273 true 141 1786970526548483431757017579030725855674380))
    (finish (stop 137 135 false 139 0)))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 268 269 true 139 589440450592055276718599172550884566499404))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 278 276 true 144 11162463880429926463792484694855323255570476))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 270 269 true 140 1122317042891046405837918193759455438438508))
    (finish (stop 137 134 false 139 0))))) (fork (fork (fork
    (finish (stop 268 267 true 139 486647476565405272988126724951520239943708))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 276 274 true 143 5581617656428792861315254564568777042690140))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 270 268 true 140 1099642832217951793908960118373906514968636))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 282 278 true 146 44819271111890646899687996294053054667292796))
    (finish (stop 137 134 false 139 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 133 131 false 139 0))
    (finish (stop 265 262 true 139 130))) (fork
    (finish (stop 268 266 true 140 1122805405321442334939082289543879946403906))
    (finish (stop 135 133 false 139 0)))) (fork (fork
    (finish (stop 267 265 true 139 491523607998160299080447327179482956038178))
    (finish (stop 136 134 false 139 0))) (fork
    (finish (stop 273 269 true 142 3090678613062873916637505297705121714536546))
    (finish (stop 136 134 false 139 0))))) (fork (fork (fork
    (finish (stop 270 268 true 140 915347123588492661110966547432612787388434))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 272 269 true 141 1474017808059576984971405200643534056587346))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 268 266 true 139 508569052444506271837123259896986706378802))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 272 269 true 141 1616490116409985612028794611691650403008626))
    (finish (stop 137 134 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 274 280 true 141 1663666466202985114762783754088323817361418))
    (finish (stop 140 145 false 139 0)))
    (finish (stop 271 274 true 139 138))) (fork
    (finish (stop 271 273 true 139 588399745868027386318475572073536168132682))
    (finish (stop 140 143 false 139 0)))) (fork (fork
    (finish (stop 276 278 true 141 1519746508145604251044450834315861374795818))
    (finish (stop 141 143 false 139 0))) (fork (fork
    (finish (stop 275 280 true 140 1057981055301724829266776699847592999125098))
    (finish (stop 274 280 true 139 539774961401885303415011939042505752451434)))
    (finish (stop 142 146 false 139 0))))) (fork (fork (fork
    (finish (stop 272 271 true 140 861613092721297238171391925507285200142362))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 274 274 true 141 1591039864115032303635208569982908561883226))
    (finish (stop 139 139 false 139 0)))) (fork (fork
    (finish (stop 276 275 true 142 2894251035166183412449274497271446345089082))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 274 274 true 141 1832080263502332687286808886412640050479226))
    (finish (stop 139 139 false 139 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 137 138 false 139 0)) (fork
    (finish (stop 269 271 true 139 134))
    (finish (stop 270 274 true 139 651749648676577213163911943077247123658630)))) (fork
    (finish (stop 269 268 true 139 681744365258859091136101734791335047594054))
    (finish (stop 138 139 false 139 0)))) (fork (fork
    (finish (stop 269 267 true 139 450810537868485084746130831628757519826982))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 271 270 true 140 757940441579477455042542520373628630990950))
    (finish (stop 138 138 false 139 0))))) (fork (fork (fork
    (finish (stop 277 273 true 143 5601162336913025896949195366347805208608790))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 275 272 true 142 3131560013940109020314447743974609952702550))
    (finish (stop 138 137 false 139 0)))) (fork (fork
    (finish (stop 269 266 true 139 576497254717256173507074447603086198308918))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 271 269 true 140 1043135595796136859746974859082085452218486))
    (finish (stop 138 137 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 270 274 true 140 1035010707810111656048038137355850377592846))
    (finish (stop 138 137 false 139 0)))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 273 272 true 141 1415705392674477503815477583162624578682958))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 273 271 true 141 1738889755003650451198288349739002443595822))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 273 271 true 141 1688224563658510166941794367313799758741614))
    (finish (stop 138 136 false 139 0))))) (fork (fork (fork
    (finish (stop 269 265 true 139 574678288589245323621955430371546135265310))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 273 270 true 141 1794866284452660715897026609469088442875998))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 269 265 true 139 472417807482182709587452369216041744597054))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 271 269 true 140 1132459717112883206406110693532924607725694))
    (finish (stop 138 136 false 139 0))))))))) (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 133 132 false 139 0))
    (finish (stop 265 264 true 139 129))) (fork
    (finish (stop 268 265 true 140 793783359603245877113564513829574749978689))
    (finish (stop 135 133 false 139 0)))) (fork (fork
    (finish (stop 267 265 true 139 674421909318621387488847390582685759963169))
    (finish (stop 136 133 false 139 0))) (fork
    (finish (stop 267 265 true 139 578383541478925754696023659300684453380193))
    (finish (stop 136 133 false 139 0))))) (fork (fork (fork
    (finish (stop 268 265 true 139 478176756922490424949722775206634637492241))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 276 275 true 143 5687475216494515503868309134828895652020305))
    (finish (stop 137 136 false 139 0)))) (fork (fork
    (finish (stop 268 265 true 139 571093831119448457798557979735077353947185))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 272 268 true 141 1545924060569755998168077302475487470157937))
    (finish (stop 137 136 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 268 271 true 139 491945992004515579048791520810701900365833))
    (finish (stop 138 141 false 139 0)))
    (finish (stop 269 271 true 139 137))) (fork
    (finish (stop 271 271 true 140 710802174992254549929530147892380343205961))
    (finish (stop 138 139 false 139 0)))) (fork (fork
    (finish (stop 271 270 true 140 718935368740694226967073827971302405701673))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 269 269 true 139 454163393922562974973713881905697860354153))
    (finish (stop 138 138 false 139 0))))) (fork (fork (fork
    (finish (stop 271 269 true 140 1040973529129117633545030759910072534433817))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 271 269 true 140 987551926468886635715938731268165223841881))
    (finish (stop 138 137 false 139 0)))) (fork (fork
    (finish (stop 273 272 true 141 1486442601754914892729849168362989051445305))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 269 268 true 139 593452447910116680280125315361003760779385))
    (finish (stop 138 137 false 139 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 137 139 false 139 0))
    (finish (stop 269 271 true 139 133))) (fork
    (finish (stop 274 274 true 141 1616816156159631273930202748059663216934981))
    (finish (stop 139 140 false 139 0)))) (fork (fork (fork
    (finish (stop 275 279 true 140 978410672348743520985493921806796195889189))
    (finish (stop 278 283 true 141 1610991406526690418120889479957735643457317)))
    (finish (stop 142 145 false 139 0))) (fork
    (finish (stop 278 280 true 142 3189626316349211055445699374963082743775333))
    (finish (stop 141 144 false 139 0))))) (fork (fork (fork
    (finish (stop 271 271 true 139 564215874043466869332660210835710011244565))
    (finish (stop 140 139 false 139 0))) (fork
    (finish (stop 271 271 true 139 455600088587824065606929185343262827741269))
    (finish (stop 140 139 false 139 0)))) (fork (fork
    (finish (stop 273 273 true 140 991460031086265420412286569044309761327157))
    (finish (stop 140 139 false 139 0))) (fork
    (finish (stop 271 271 true 139 678225292569295474990438514437443016458357))
    (finish (stop 140 139 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 278 286 true 141 1462144517086228124686187861855505531465741))
    (finish (stop 144 151 false 139 0))) (fork (fork (fork (fork (fork (fork
    (finish (stop 275 293 true 139 141))
    (finish (stop 278 296 true 140 891093163984791061391943009127182008049805)))
    (finish (stop 149 166 false 139 0)))
    (finish (stop 148 161 false 139 0)))
    (finish (stop 147 159 false 139 0)))
    (finish (stop 146 156 false 139 0)))
    (finish (stop 145 154 false 139 0)))) (fork
    (finish (stop 274 278 true 139 646147482505065919178252172194457227100237))
    (finish (stop 143 148 false 139 0)))) (fork (fork
    (finish (stop 275 277 true 140 1026165185940671967763610069156259304570925))
    (finish (stop 142 145 false 139 0))) (fork
    (finish (stop 273 276 true 139 541766331138267328691923399189356504678509))
    (finish (stop 142 145 false 139 0))))) (fork (fork (fork
    (finish (stop 276 275 true 141 1393979053927121894457533393041424799236125))
    (finish (stop 141 143 false 139 0))) (fork
    (finish (stop 272 272 true 139 670569105804268892337705719544233819373661))
    (finish (stop 141 143 false 139 0)))) (fork (fork
    (finish (stop 274 274 true 140 874093811705156920258208786754365909106749))
    (finish (stop 141 143 false 139 0))) (fork
    (finish (stop 280 279 true 143 5890968336135286679477941203858771276726397))
    (finish (stop 141 143 false 139 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 136 136 false 139 0))
    (finish (stop 268 268 true 139 131))) (fork
    (finish (stop 273 272 true 141 1452409185281940189159910649579923612631107))
    (finish (stop 138 137 false 139 0)))) (fork (fork
    (finish (stop 272 273 true 139 478451394452981205472290224429418464411683)) (fork (fork (fork
    (finish (stop 144 148 false 139 0))
    (finish (stop 275 284 true 140 1000011807266948044876537118644675788248227)))
    (finish (stop 143 147 false 139 0)))
    (finish (stop 142 144 false 139 0)))) (fork
    (finish (stop 273 273 true 140 724817778941405030182907721644788171145315))
    (finish (stop 140 141 false 139 0))))) (fork (fork (fork
    (finish (stop 270 268 true 139 549595902707377594433173170201287559479315))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 280 280 true 144 11501074236417105124933448272345144594792531))
    (finish (stop 139 139 false 139 0)))) (fork (fork
    (finish (stop 272 270 true 140 955274514332645736767094289845627987689523))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 270 268 true 139 607701772024930978437654127047209054634099))
    (finish (stop 139 139 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 273 276 true 141 1460714808178861423052294369177316307173387))
    (finish (stop 139 143 false 139 0)))
    (finish (stop 270 271 true 139 139))) (fork
    (finish (stop 272 272 true 140 1012804739779208197473035506031052384632907))
    (finish (stop 139 141 false 139 0)))) (fork (fork
    (finish (stop 274 272 true 141 1799011343548774248333832435996342211313707))
    (finish (stop 139 140 false 139 0))) (fork
    (finish (stop 272 271 true 140 1138399704719047049213149581333552397549675))
    (finish (stop 139 140 false 139 0))))) (fork (fork (fork
    (finish (stop 270 268 true 139 570941413160688706169508672142493372907547))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 272 270 true 140 707418692343046354443511385258903849664603))
    (finish (stop 139 139 false 139 0)))) (fork (fork
    (finish (stop 278 275 true 143 5880308658197745011085035512023945821814843))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 270 268 true 139 631564073005261788188023271393361800462459))
    (finish (stop 139 139 false 139 0))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 269 272 true 139 497586863552834385241114984827449254469639))
    (finish (stop 139 142 false 139 0)))
    (finish (stop 270 270 true 139 135))) (fork
    (finish (stop 272 272 true 140 788486988970247114330849629951979457347655))
    (finish (stop 139 140 false 139 0)))) (fork (fork
    (finish (stop 276 274 true 142 3045524724158275238590611439673517195395111))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 286 283 true 147 89368382905932614758280069067943694997389415))
    (finish (stop 139 139 false 139 0))))) (fork (fork (fork
    (finish (stop 278 274 true 143 5924603289967432288764899414515335095648279))
    (finish (stop 139 138 false 139 0))) (fork
    (finish (stop 270 267 true 139 474558728965807880335217819501873804083287))
    (finish (stop 139 138 false 139 0)))) (fork (fork
    (finish (stop 270 267 true 139 623279429643902085018034643068795073069111))
    (finish (stop 139 138 false 139 0))) (fork
    (finish (stop 272 270 true 140 1129737458177515698698403696673470462034039))
    (finish (stop 139 138 false 139 0)))))) (fork (fork (fork (fork
    (finish (stop 270 266 true 139 484384271505276392942920303833186117353487))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 270 266 true 139 606887480712381179012770366730958989688911))
    (finish (stop 139 137 false 139 0)))) (fork (fork
    (finish (stop 270 266 true 139 629716823421064243619974247633781583249455))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 274 272 true 141 1750976088111520260385710194822574545829999))
    (finish (stop 139 137 false 139 0))))) (fork (fork (fork
    (finish (stop 274 271 true 141 1499396016335983212681187703255288984371231))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 270 266 true 139 633497076045351325275988673200402794020959))
    (finish (stop 139 137 false 139 0)))) (fork (fork
    (finish (stop 270 266 true 139 575172847571248668672198520318316492357695))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 270 266 true 139 127))
    (finish (stop 139 137 false 139 0)))))))))).

Theorem result : confirms 445546581992395530695971504563591004024902 0 data=true.
Proof. vm_compute;reflexivity. Qed.
