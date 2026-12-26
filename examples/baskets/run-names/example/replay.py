"""Recompute an exported synthetic receipt. No source-authentication or approval step."""
from pathlib import Path
import re,sys,json
from run_identity import sample,scope,read
from gaps import load

def replay(packet):
    if not isinstance(packet,dict) or set(packet)!={'kind','target','evidence','result'}:
        raise ValueError('Unexpected receipt layout')
    if packet['kind']!='fictional-run-comparison/1' or not isinstance(packet['evidence'],list):
        raise ValueError('Use an exported fictional run comparison')
    revision=packet['target']['revision']
    if not isinstance(revision,str) or not re.fullmatch(r'P[1-9][0-9]*',revision):
        raise ValueError('Invalid revision')
    target=scope(sample(),revision)
    if packet['target']!=target:
        raise ValueError('The original question, format, register or case does not match the sample')
    actual=read(target,packet['evidence'])
    def canonical(x):
        return json.dumps(x,sort_keys=True,ensure_ascii=True,allow_nan=False)
    if canonical(packet['result'])!=canonical(actual):
        raise ValueError('The supplied result does not match its inputs')
    return actual

if __name__=='__main__':
    if len(sys.argv)!=2:raise SystemExit('Usage: python3 -B example/replay.py receipt.json')
    try:
        print(json.dumps(replay(load(sys.argv[1])),indent=2))
        print('The result follows from the stated inputs. Their authenticity remains untested.')
    except (KeyError,TypeError,ValueError,OSError) as err:
        raise SystemExit(f'Receipt rejected: {err}')
