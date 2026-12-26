"""One Test, Two Names. Reference adapter for a fixed two-report question.
All callers choose the evidence they accept outside this module.
This compares structured inputs. No identity service or signature verification.
"""
from copy import deepcopy
from pathlib import Path
import json
from corroboration import evaluate, name

ROOT=Path(__file__).resolve().parent
OUT={0:'open',1:'no',2:'yes'}
TRAIL={'open':0,'shared':1,'distinct':2}
Q='Do these matching reports come from separate executions?'
SEMANTICS='one execution of the named test, not a file, report or copy'
VERSION='run-names/1'


def verdict(match,origin,same,different):
    if type(match) is not bool or type(same) is not bool or type(different) is not bool:
        raise ValueError('The input flags must be Boolean')
    if type(origin) is not int or origin not in (0,1,2):
        raise ValueError('Invalid source status')
    if not match or origin==1:
        return 1
    if same:
        return 0 if different else 1
    return 2 if origin==2 and different else 0


def scope(case,revision='P1',registry='Bench-A / executions v1'):
    """An exact copy binds the comparison to these report inputs, in this order."""
    if not isinstance(revision,str) or not revision.strip() or not isinstance(registry,str) or not registry.strip():
        raise ValueError('Missing version or register')
    evaluate(case)
    name(case["id"])
    return dict(profile=VERSION,question=Q,unit=SEMANTICS,revision=revision,
                register=registry,case=deepcopy(case))


def comparison(target,answer):
    """Build a fixture. This step alone gives a comparison no authority."""
    if answer not in ('same','different'):
        raise ValueError('Unknown relation')
    return dict(target=deepcopy(target),relation=answer)


def from_register(target,rows):
    """Project a private register onto the same/different answer for the two roots.

    Only this adapter is limited to the direct two-root layout. A different
    profile is needed for multiple roots or incompatible namespaces.
    """
    case=target['case']
    if (set(case['roots'])!={'S1','S2'} or case['parents']!={'A':['S1'],'B':['S2']}):
        raise ValueError('This local example expects one named root per side')
    if set(rows)!={'S1','S2'}:
        raise ValueError('Missing or additional bindings')
    if not all(isinstance(x,str) and x.strip()==x and x and x.isprintable() for x in rows.values()):
        raise ValueError('Missing or ambiguous run IDs')
    return comparison(target,'same' if rows['S1']==rows['S2'] else 'different')


def read(target,accepted):
    """Human or host selects accepted inputs. Never infer trust from a packet flag."""
    if target!=scope(target['case'],target['revision'],target['register']):
        raise ValueError('Unsupported question or boundary')
    old=evaluate(target['case'])
    flags=set()
    ignored=0
    for e in accepted:
        if not isinstance(e,dict) or set(e)!={'target','relation'} or e.get('relation') not in ('same','different'):
            raise ValueError('Malformed comparison')
        if e['target']!=target:
            ignored+=1
        else:
            flags.add(e['relation'])
    status=verdict(old['match']=='yes',TRAIL[old['overlap']],'same' in flags,'different' in flags)
    return {'declared':old['second'],'trails':old['overlap'],
            'acceptedRelations':sorted(flags),'outOfScope':ignored,
            'conflict':len(flags)>1 or (old['overlap']=='shared' and 'different' in flags),
            'secondMatchingExecution':OUT[status]}


def sample():
    return next(c for c in json.loads((ROOT/'branchline-cases.json').read_bytes())['cases']
                if c['id']=='separate')


if __name__=='__main__':
    target=scope(sample())
    print('Fictional two-alias variant. Raw source paths stay fixed.')
    for label,rows in [('Missing',None),('Same',{'S1':'R017','S2':'R017'}),
                       ('Separate',{'S1':'R017','S2':'R042'})]:
        print(label,read(target,[] if rows is None else [from_register(target,rows)]))
