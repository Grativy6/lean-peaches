"""Reuse the original arguments with a wider bound. Read only, no source writes."""
from pathlib import Path
import re
D = Path(__file__).resolve().parent/'lean/pinned'

sources = {
    'DeepFork': 'Live.layer Live.minimum Live.decision',
    'DeepWords': 'lift_word Band.rule',
    'DeepClass': 'Band.pair before Live.band',
    'DeepSlope': 'Live.slope_floor Live.stops_iff',
    'SiblingTest': 'siblings',
    'DeepRoutes': 'Live.classify Rule.live two_children',
    'DeepVerdict': 'Live.agree',
    'DeepCountStep': 'halt_count grow_count',
    'FourSurvivors': 'sustained long_run',
}


def adapt():
    """Change the margin and its consumers, keeping the old definitions in scope."""
    parts = ['''import TenSteps

/- Replayed deductions of Stripes.Deep for the wider budget.
   Derived from Room A's Gen 1 files, 23 December 2026.
   See carry.py for every selection and name change. No original definition
   of a state, verdict, observation, index or sum changes here. -/
noncomputable section
namespace Stripes.Deep''']
    names = [n for group in sources.values() for n in group.split()]
    plain = [n for n in names if '.' not in n]
    methods = [n.split('.')[-1] for n in names if '.' in n and n!='Band.rule']
    for filename,group in sources.items():
        src = (D/(filename+'.lean')).read_text(encoding='utf8')
        header='\n'.join(l for l in src.splitlines() if l.startswith(('open ', 'variable ')))
        parts.append('-- '+filename+'.lean\nsection\n'+header)
        for n in group.split():
            start=src.index('theorem '+n+' ')
            block=src[start:].split('\n\n')[0]
            assert 'Reach d p' in block and ':= by' in block,n
            block=block.replace('Reach d p','Wider a d p').replace('short_index','wide_index')
            block=re.sub(r'\b('+'|'.join(plain)+r')\b',r'\1_wide',block)
            block=re.sub(r'\.('+'|'.join(methods)+r')\b',r'.\1_wide',block)
            block=block.replace('Band.rule ','Band.rule_wide ').replace('b.rule r','b.rule_wide r')
            parts.append(block)
        parts.append('end')
    parts.append('end Stripes.Deep')
    return '\n\n'.join(parts)+'\n'


if __name__=='__main__':
    print(adapt(),end='')
