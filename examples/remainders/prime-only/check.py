"""Check a known repeating word and produce either prime tests or two lists it confuses."""
from argparse import ArgumentParser
from collections import Counter
from itertools import product
from math import gcd, prod
import json


def factors(g):
    """Distinct prime divisors of a positive integer."""
    if g<=0:
        raise ValueError("Need a positive gap")
    d=2
    while d*d<=g:
        if g%d==0:
            yield d
            while g%d==0:
                g//=d
        d+=1
    if g>1:
        yield g


def prime_view(xs):
    """Eq. of this description is eq. of every prime verdict, including empty."""
    if not xs:
        return {"state":"empty"}
    u=xs[0]
    g=gcd(*(abs(x-u) for x in xs))
    if not g:
        return {"state":"one value","value":u}
    return {"state":"several values","forced":{p:u%p for p in factors(g)}}


def decision(word,xs):
    if not xs:
        return "empty"
    names={word[x%len(word)] for x in xs}
    return ["forced",next(iter(names))] if len(names)==1 else ["open"]


def audit(word):
    if not word:
        raise ValueError("An empty string has no repeated entry.")
    n=len(word)
    tests={}
    for color in dict.fromkeys(word):
        places=[i for i,x in enumerate(word) if x==color]
        gap,start=min((y-x,x) for x,y in zip(places,places[1:]+[places[0]+n],strict=True))
        primes=list(factors(gap))
        step=prod(primes)
        # The two same-colour entries force exactly the residues at the prime factors of their gap.
        for z in range(start+step,start+n+1,step):
            if word[z%n]!=color:
                pair=[start,start+gap]
                triple=[*pair,z]
                assert prime_view(pair)==prime_view(triple)
                assert decision(word,pair)!=decision(word,triple)
                return {"safe":False,"lists":[pair,triple],"prime_view":prime_view(pair),
                        "before":decision(word,pair),"after":decision(word,triple)}
        # Directly check every positive certificate against the whole period.
        assert gap==step and n%gap==0
        assert places==list(range(start%gap,n,gap))
        tests[color]={p:start%p for p in primes}
    return {"safe":True,"tests":tests}


def read(rule,summary):
    if not rule["safe"]:
        raise ValueError("The rule has no universal decoder")
    if summary["state"]=="empty":
        return "empty"
    for label,needed in rule["tests"].items():
        if all((summary["value"]%p if summary["state"]=="one value"
                else summary["forced"].get(p))==r for p,r in needed.items()):
            return ["forced",label]
    return ["open"]


def finite(word):
    """All subsets of the first block only, without assuming any later input."""
    seen={}
    for mask in product([False,True],repeat=len(word)):
        xs=[i for i,b in enumerate(mask) if b]
        key=json.dumps(prime_view(xs),sort_keys=True)
        value=decision(word,xs)
        if seen.setdefault(key,value)!=value:
            return False
    return True


def sparse(primes):
    m=prod(primes)
    s=[m//p for p in primes]
    assert 2 in primes and 3 in primes and len(set(primes))==len(primes)
    assert all(list(factors(p))==[p] for p in primes)
    assert prime_view(s)==prime_view(s+[1])
    for i,p in enumerate(primes):
        assert all(x%p==0 for j,x in enumerate(s) if j!=i)
        assert s[i]%p!=0 and 1%p!=0
    return s


def census():
    total=Counter()
    for row in product("0123",repeat=6):
        s="".join(row)
        key=(finite(s),audit(s)["safe"])
        total[key]+=1
    assert total=={(True,True):160,(True,False):24,(False,False):3912}
    return {"safe_on_all":total[True,True],"first_six_only":total[True,False],
            "fail_in_six":total[False,False]}


if __name__=="__main__":
    p=ArgumentParser(description=__doc__)
    p.add_argument("word",nargs="?",default="012310",help="One character per input, starting at 0")
    p.add_argument("--census",action="store_true",help="Compare all six-position tables on four labels")
    p.add_argument("--values",type=int,nargs="*")
    args=p.parse_args()
    if not __debug__ or not args.word:
        p.error("Supply a nonempty period and enable assertions.")
    result={"period":args.word,"repeats":audit(args.word)}
    if len(args.word)<=10:
        result["limited_to_one_block"]=finite(args.word)
    if args.values is not None:
        if min(args.values,default=0)<0:
            p.error("Use natural numbers")
        record=prime_view(args.values)
        result.update(observation=record,actual=decision(args.word,args.values))
        if result["repeats"]["safe"]:
            result["from_primes"]=read(result["repeats"],record)
    if args.census:
        result["census_4_by_6"]=census()
    print(json.dumps(result,indent=2))
