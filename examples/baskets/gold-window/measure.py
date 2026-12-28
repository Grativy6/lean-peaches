"""Run a named comparison with the orchard reader. The response bytes stay local."""
from pathlib import Path
import sys
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'one-reminder'))
from stream import check,issue,need,invalid
def compare(key,src,inputs,jobs,details,swap):
    malformed=['-1\n','99\n','100\n',jobs[0][0].decode().strip(),jobs[0][0].decode().replace('\n','\r\n'),
            ' '+jobs[0][0].decode(),jobs[0][0].decode()*2,'0'+jobs[0][0].decode()]
    jobs=jobs+invalid(*malformed)
    run=check(key,here/src,[here/p for p in ['measure.py',*inputs]],jobs,details,swap)
    issue(run,str(here/'results'/(key+'.json')))
