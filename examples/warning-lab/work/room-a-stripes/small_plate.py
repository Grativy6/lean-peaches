"""Rebuild the 4,095-swap lower-bound tree from the earlier generator."""
from pathlib import Path
import sys
from compress import find, render, require, sample


if __name__=="__main__":
    address=find(4095)
    # A word ending at the current depth cannot tell which next bit
    # the simple root takes. Read the constant coefficient directly.
    for (a,d),(c,v,code,H,x) in list(address.items()):
        if code:
            value,_=sample(4095,a,c)
            require(value%(1<<v)==0,"bad common order")
            address[a,d]=(c,v,1+((value>>v)&1),H,x)
    src=render(address).replace("Stripes.Tree.Example","Stripes.Tree.Twelve")
    src=src.replace("valid K ","valid 4095 ").replace("by compress.py","by small_plate.py")
    target=Path(__file__).with_name("TwelveTree.lean")
    if sys.argv[1:]==["--write"]:
        with target.open("x") as f:
            f.write(src)
    else:
        require(sys.argv[1:]==[] and target.read_text()==src,"changed tree")
    print("PASS local certificate for 4095,",len(address),"leaves, largest cutoff",
          max(t[0] for t in address.values()))
