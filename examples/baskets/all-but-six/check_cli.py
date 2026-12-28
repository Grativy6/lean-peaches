"""Run the viewer's direct command on a clean temporary folder and compare proof bytes."""
import json,subprocess,sys
from pathlib import Path
from tempfile import TemporaryDirectory
root=Path(__file__).resolve().parent
base=root/'examples/demo'
prior=json.loads((base/'review.json').read_bytes())
cmd=[sys.executable,'-B','certify.py','--case',prior['request']]
def run(args):
    return subprocess.run(args,cwd=root,text=True,capture_output=True,timeout=420)
with TemporaryDirectory() as td:
    dest=Path(td)/'direct'
    p=run(cmd+['--save',dest])
    if p.returncode:raise ValueError(p.stderr[-1200:])
    fresh=json.loads((dest/'review.json').read_bytes())
    if fresh.pop('visible_source') is not None:raise ValueError('expected unbound masks')
    if not prior.pop('visible_source') or prior!=fresh:raise ValueError('other drift')
    for name in ['Invoice.lean','Invoice.v']:
        if (dest/name).read_bytes()!=(base/name).read_bytes():raise ValueError('source diff '+name)
    print('PASS direct flags, identical Lean and Rocq inputs, distinct sheet binding.')
    print('Request',prior['request'])
    for extra,error in [(['--tsv','five.tsv'],'not allowed with argument'),(['--types','4'],'Direct request'),(['--mode','advertised'],'Direct request')]:
        r=run(cmd+extra)
        if r.returncode==0 or 'AttributeError' in r.stderr or error not in r.stderr:
            raise ValueError('mixed-input rejection '+r.stderr[-500:])
        print('REJECT mixed direct case and',extra[0])
