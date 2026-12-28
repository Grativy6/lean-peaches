(* The input tree is proposed. The bounds and all equations are checked. *)
From Stdlib Require Import ZArith.
Require Import MixedTail BranchModel AllDigits.
Open Scope Z_scope.

Definition data : plan :=
  bundle 91 91 86 (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 73 70 false 80 0))
    (finish (stop 149 145 true 81 1284483683340543498125376))) (fork
    (finish (stop 150 146 true 81 1444118472114578107924512))
    (finish (stop 75 71 false 80 0)))) (fork (fork (fork
    (finish (stop 154 154 true 83 4986435446315089377886224))
    (finish (stop 76 74 false 80 0)))
    (finish (stop 76 73 false 80 0))) (fork
    (finish (stop 149 146 true 80 933861298138769730306096))
    (finish (stop 76 73 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 153 154 true 82 3193043310060118493898760))
    (finish (stop 77 77 false 80 0)))
    (finish (stop 150 148 true 80 72))) (fork
    (finish (stop 150 147 true 80 898235752471666377097256))
    (finish (stop 77 75 false 80 0)))) (fork (fork (fork
    (finish (stop 151 147 true 81 1280191801951266055127064))
    (finish (stop 77 75 false 80 0)))
    (finish (stop 77 74 false 80 0))) (fork
    (finish (stop 150 146 true 80 877544473849244665511992))
    (finish (stop 77 74 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 77 78 false 80 0)) (fork
    (finish (stop 79 80 false 80 0))
    (finish (stop 155 157 true 82 3181873436684450420527492))))
    (finish (stop 151 150 true 80 1057810092162800527867972))) (fork
    (finish (stop 157 155 true 83 5048363434907442463375396))
    (finish (stop 78 77 false 80 0)))) (fork (fork (fork
    (finish (stop 152 154 true 81 1542316612449782040887316))
    (finish (stop 78 77 false 80 0)))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 153 151 true 81 1477544964944181432680500))
    (finish (stop 78 76 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 152 153 true 81 1726982366065452440158220))
    (finish (stop 78 79 false 80 0)))
    (finish (stop 151 149 true 80 76))) (fork
    (finish (stop 151 148 true 80 942503137525715733315628))
    (finish (stop 78 77 false 80 0)))) (fork (fork
    (finish (stop 151 147 true 80 1008020985929226214440988))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 151 147 true 80 1034198259748452301799484))
    (finish (stop 78 76 false 80 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 77 76 false 80 0))
    (finish (stop 153 151 true 81 1435599410792372144963650))) (fork
    (finish (stop 161 159 true 84 9850170317644970768465954)) (fork
    (finish (stop 81 81 false 80 0))
    (finish (stop 154 157 true 80 1148322340169277901046242))))) (fork (fork (fork
    (finish (stop 153 154 true 81 1351547723214175409799186))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 154 154 true 81 1601811393346331043954738))
    (finish (stop 79 77 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 151 152 true 80 946145662875420272705546))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 152 151 true 80 74))) (fork
    (finish (stop 156 155 true 82 2772609938714718784978986))
    (finish (stop 79 78 false 80 0)))) (fork (fork
    (finish (stop 152 149 true 80 942683080692877972471834))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 154 154 true 81 1344693855997131474599994))
    (finish (stop 79 77 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 151 153 true 80 1021036626721292893360646))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 154 154 true 81 1813388729421943762059334))) (fork
    (finish (stop 158 157 true 83 5571329851699445838643238))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 157 157 true 83 5388975765355167949520918))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 156 154 true 82 2821269970560675947216950))
    (finish (stop 79 77 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 153 153 true 81 1571320964078905380831246))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 152 151 true 80 78))) (fork
    (finish (stop 162 160 true 85 19348505045644014245642286))
    (finish (stop 79 78 false 80 0)))) (fork (fork
    (finish (stop 154 151 true 81 1519988704824173636091934))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 156 152 true 82 2512298968886651253686334))
    (finish (stop 79 77 false 80 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 77 77 false 80 0))
    (finish (stop 155 154 true 82 2795640957858829966508097))) (fork
    (finish (stop 154 153 true 81 1329966053416738578497569))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 153 158 true 80 932613057893607110344721))
    (finish (stop 81 86 false 80 0)))
    (finish (stop 154 156 true 80 81))) (fork
    (finish (stop 157 159 true 81 1965434593186112585334833)) (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 89 99 false 80 0))
    (finish (stop 158 173 true 81 1724693336747585671520369)))
    (finish (stop 88 95 false 80 0)))
    (finish (stop 87 94 false 80 0)))
    (finish (stop 86 92 false 80 0)))
    (finish (stop 85 91 false 80 0)))
    (finish (stop 84 88 false 80 0)))
    (finish (stop 83 87 false 80 0)))))) (fork (fork (fork (fork
    (finish (stop 154 157 true 81 2034311428138782201831433))
    (finish (stop 80 81 false 80 0)))
    (finish (stop 153 155 true 80 73))) (fork
    (finish (stop 155 155 true 81 1984338304953190585466921))
    (finish (stop 80 79 false 80 0)))) (fork (fork (fork
    (finish (stop 152 150 true 80 1033821024716386151170073))
    (finish (stop 80 79 false 80 0)))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 155 155 true 81 1587305434054559497453625))
    (finish (stop 80 78 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 158 160 true 83 5644265577592306671273221))
    (finish (stop 80 81 false 80 0)))
    (finish (stop 153 154 true 80 906694364710971881029701))) (fork
    (finish (stop 153 153 true 80 1208343273350239522652197))
    (finish (stop 80 79 false 80 0)))) (fork (fork (fork
    (finish (stop 158 160 true 83 5290047391291171170942997))
    (finish (stop 80 79 false 80 0)))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 153 153 true 80 1055877291317921186840629))
    (finish (stop 80 78 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 154 155 true 81 1655864490051723868373005))
    (finish (stop 80 81 false 80 0)))
    (finish (stop 153 153 true 80 77))) (fork
    (finish (stop 153 152 true 80 1025874638800201787113517))
    (finish (stop 80 79 false 80 0)))) (fork (fork
    (finish (stop 155 152 true 81 1243822531156855599661085))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 159 158 true 83 5525168784957484900024381))
    (finish (stop 80 78 false 80 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 79 80 false 80 0)) (fork
    (finish (stop 153 155 true 80 1020031160299843366158403))
    (finish (stop 154 155 true 80 1047941272367055770777795)))) (fork
    (finish (stop 155 155 true 81 1407127974816140301959203))
    (finish (stop 80 79 false 80 0)))) (fork (fork (fork
    (finish (stop 156 158 true 82 3103604040490136885002259))
    (finish (stop 80 79 false 80 0)))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 155 155 true 81 1903485275594522106003507))
    (finish (stop 80 78 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 154 154 true 81 2035968014639318729392139))
    (finish (stop 80 81 false 80 0)))
    (finish (stop 153 152 true 80 75))) (fork
    (finish (stop 153 151 true 80 1035089750250177546944555))
    (finish (stop 80 79 false 80 0)))) (fork (fork
    (finish (stop 153 150 true 80 1085060937091715233218587))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 157 156 true 82 3180513826212706051424315))
    (finish (stop 80 78 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 158 158 true 83 5028613761192069682107399))
    (finish (stop 80 81 false 80 0)))
    (finish (stop 153 153 true 80 71))) (fork
    (finish (stop 155 154 true 81 1653253241555888828842023))
    (finish (stop 80 79 false 80 0)))) (fork (fork (fork
    (finish (stop 158 158 true 83 5551466734567256856985623))
    (finish (stop 80 79 false 80 0)))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 157 155 true 82 2427810863416428445302839))
    (finish (stop 80 78 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 164 164 true 86 39293851274350473185329167))
    (finish (stop 80 81 false 80 0)))
    (finish (stop 153 152 true 80 79))) (fork
    (finish (stop 157 154 true 82 2609374705121168822632495))
    (finish (stop 80 79 false 80 0)))) (fork (fork
    (finish (stop 155 152 true 81 1779656189069721669206047))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 161 159 true 84 10313648398587305146712127))
    (finish (stop 80 78 false 80 0))))))))).

Theorem result : confirms 862346668373792835760184 0 data=true.
Proof. vm_compute;reflexivity. Qed.
