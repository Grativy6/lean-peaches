"""Shared-name rows, indexed with PriceLaw at zero, plus incidence witnesses."""
import sys,json
from construct import path,get,need,bind
def census():
    names=get()
    shared=['PriceLaw']+[k for k,ids in names.items() if len(ids)>1 and k!='PriceLaw']
    need(len(shared)==228 and len(names)==1778,'edition')
    holds=[names[k]for k in shared]
    lookup=[[k for k,r in enumerate(holds) if j in r]for j in range(102)]
    return shared,holds,lookup
def source(rocq,holds,lookup):
    lines=['From Stdlib Require Import List.','Import ListNotations.'] if rocq else []
    for key,rows in [('restRows',holds[1:]),('memberships',lookup)]:
        if rocq:lines.append(f'Definition {key} : list (list nat) :=\n  '+str(rows).replace(', ',';')+'.')
        else:lines.append(f'def {key} : List (List Nat) :=\n  '+str(rows).replace(' ',''))
    return '\n'.join(lines)+'\n'
def main():
    shared,holds,lookup=census()
    for kind in ['lean','v']:
        bind(path/('IndexData.'+kind),source(kind=='v',holds,lookup),'--seed' in sys.argv)
    bind(path/'shared.tsv',''.join(str(k)+'\t'+name+'\t'+','.join(map(str,holds[k]))+'\n' for k,name in enumerate(shared)),'--seed' in sys.argv)
    print('PASS 228 shared names with',sum(map(len,holds)),'owner rows. 1550 singleton names have no disputed owner.')
if __name__=='__main__':main()
