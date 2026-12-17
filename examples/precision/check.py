"""Recompute finite controls without Lean. Optionally exercise the Rust reader."""
import argparse
from itertools import product
import json
from math import gcd
from pathlib import Path
import subprocess
import meter
import replay

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
need=meter.need


def arrows():
    for shift,expected,common in [(1,48,36),(3,16,12)]:
        # Count distinct images of the residue map on integral pairs.
        images={((9*a+3*shift*b)%36,9*b%36) for a,b in product(range(36),repeat=2)}
        need(len(images)==expected,"joint index")
        high=0
        for u,v in product(range(36),range(12)):
            a,b=3*u+shift*v,3*v
            index=next(k for k in range(1,37) if k*a%36==k*b%36==0)
            need(index==36//gcd(36,a,b) and common%index==0,"mixture")
            high=max(high,index)
        need(high==common,"sharp correction")
    print("432 mixtures on each grid. Pair indices 48 and 16.")


def doors():
    events=[(x,y) for x,y in product(range(3),repeat=2) if x!=y]
    def exact(tag):
        return len({(y,tag(x,y)) for x,y in events})==len(events)
    need(exact(lambda x,y: x==(y+1)%3),"after")
    need(not any(exact(lambda x,y:t[x]) for t in product(range(2),repeat=3)),"before")
    need(exact(lambda x,y:x),"two bits")
    # The threshold is strict, including when intervals touch.
    points=[(10,True),(20,True),(30,False)]
    for e in range(13):
        possible=[{a for x,a in points if abs(x-y)<=e} for y in range(-2,43)]
        need((max(map(len,possible))==1)==(2*e<10),"overlap")
        need((len(possible[22])==1)==(e<10),"particular report")
    print("All eight predetermined one-bit door tags fail. The report-aware bit works.")


def instrument(reader):
    info=meter.readings()
    need(info==json.loads((HERE/"checks/intervals.json").read_text()),"intervals")
    page=(HERE/"index.html").read_text(encoding="utf-8")
    literal=json.loads(page.split("const intervals = ",1)[1].split(";",1)[0])
    for name in ("through_square","at_next","alternative"):
        need([int(x) for x in literal[name]]==info[name],"display "+name)
        for decimals in range(12,19):
            meter.rounded(info[name],decimals)
    saved=json.loads((HERE/"checks/reader.json").read_text())
    need(meter.reports(reader,saved)==saved,"receipt exchange")
    print("4,620 positions, 626 earlier hits, interval endpoints and three reader tables matched.")


def index(reader):
    path=HERE/"chapter.json"
    entries=json.loads(path.read_text(encoding="utf-8"))["entries"]
    need(len(set(e["key"] for e in entries))==len(entries)==9,"question list")
    for entry in entries:
        text=(ROOT/entry["source"]).read_text(encoding="utf-8")
        need(entry["declaration"] in replay.claims(text),entry["key"])
        if reader:
            actual=subprocess.check_output([reader,"--index",path,"--json",entry["key"]],text=True)
            need(json.loads(actual)==entry,entry["key"])
    print("Nine questions matched their Lean declarations.")


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--reader",type=Path,help="also run clean-peaches-reader")
    args=p.parse_args()
    exe=args.reader.resolve() if args.reader else None
    doors()
    arrows()
    instrument(exe)
    index(exe)
