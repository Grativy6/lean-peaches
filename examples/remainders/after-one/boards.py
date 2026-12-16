"""Produce only synthetic cases for CLEAN. The input groups are a declared part of the question."""
from argparse import ArgumentParser
import json
from check import encode,decode
from allocate import ratios,realize


def case(xs,reading,i):
    packet=encode(xs)
    output=decode(packet)
    return {"id":"s"+str(i),"reading":reading,
            "answers":{"profile":str(output),"first":str(output[0]),
                       "shared":str(packet["label"])}}


def board(n,D,table):
    states=[]
    for d in ratios(n,D):
        for k in range(D):
            observed=str(d) if table else "same baseline and same combined period"
            states.append(case(realize(d,k),observed,len(states)))
    if not states:
        raise ValueError("No such assignment of named periods")
    return {"questions":["profile","first","shared"],"states":states}


def copies():
    states=[]
    for z in (2,8):
        xs=(5,5,z)
        reading=str((encode(xs)["before"],decode(encode(xs))))
        states.append({"id":"z"+str(z),"reading":reading,
                       "answers":{"after-both":str(z),"side":"left" if z<5 else "right"}})
    return {"questions":["after-both","side"],"states":states}


if __name__=="__main__":
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("--case",choices=("three","four","five","copies"),default="three")
    parser.add_argument("--table",action="store_true",help="Supply all named periods")
    opt=parser.parse_args()
    if not __debug__:
        parser.error("Enable assertions")
    if opt.case=="copies":
        if opt.table:
            parser.error("The copies example already includes each single-removal record")
        result=copies()
    else:
        examples={"three":(3,30),"four":(4,30),"five":(5,2)}
        result=board(*examples[opt.case],opt.table)
    print(json.dumps(result,separators=(",",":")))
