"""Regenerate the second-signal page from saved observations."""
from build import here,put,small,desk,read,need
from capture import inspect
from field import assess
data={}
for name,report in read(here/'results/port.json')['reports'].items():
    tr=read(here/'traces'/(name+'.json'))
    scope=read(here/'examples'/(name.rsplit('-',1)[0]+'.json'))
    need(inspect(scope,tr)==report,'different report '+name)
    data[name]=dict(trace=tr,report=report,windows=assess('GG',42,scope)['windows'])
need(len(data)==12,'coverage')
skin=(desk/'comparisons/desk.html.in').read_text(encoding='utf8')
put('trace.html',(here/'trace.html.in').read_text(encoding='utf8').replace('@@DATA@@',small(data))
    .replace('@@STYLE@@',skin.split('<style>')[1].split('</style>')[0])
    .replace('@@SEAL@@',skin.split('<div class="brand">')[1].split('</div></div>')[0]+'</div>'))
print('PASS 12 traces, reports and rendered page')
