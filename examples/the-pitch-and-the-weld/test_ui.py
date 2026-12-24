from pathlib import Path
from playwright.sync_api import sync_playwright
import os,json,itertools,tempfile
with sync_playwright() as pw, tempfile.TemporaryDirectory() as tf:
    opts={'executable_path':os.environ['CHROMIUM']} if 'CHROMIUM' in os.environ else {}
    browser=pw.chromium.launch(**opts)
    p=browser.new_page(viewport={'width':1200,'height':950},offline=True)
    errors=[]
    p.on('pageerror',lambda msg:errors.append(str(msg)))
    p.set_default_timeout(3000)
    here=Path(__file__).resolve().parent
    p.goto((here/'index.html').as_uri())
    if os.getenv('SNAP'):
        p.screenshot(path="wide.png")
        p.set_viewport_size({'width':375,'height':900})
        p.screenshot(path="small.png",full_page=True)
        p.set_viewport_size({'width':1200,'height':950})
    val=lambda name:p.text_content('#'+name)
    assert [val(k) for k in ['fixed','adaptive','logged','left']]==['12','9','8','1']
    assert val('survivors')=='4 of 4 profiles'
    p.select_option('#silent','0')
    p.select_option('#heard','?')
    assert "supply the vote with the pitch" in val('why')
    p.click('#demo')
    samples={'start':[0,1,2,3], 'wasted-pass':[0,1,2,3], 'both':[3],
             'work-only':[1], 'pitch-only':[2], 'neither':[0]}
    for name, survivors in samples.items():
        p.click('#reset')
        p.set_input_files('#file',here/'receipts'/(name+'.json'))
        p.wait_for_function("document.getElementById('msg').textContent.includes('matches')")
        assert p.evaluate('inspect(current()).profiles')==survivors
    p.click('#demo')
    with p.expect_download() as dl:
        p.click('#save')
    path=Path(tf)/'test.json'
    dl.value.save_as(path)
    for act,expected in [('p','All four jobs met'),('f','Falls short')]:
        for j in range(4):
            p.click('#demo')
            p.click('#'+act+str(j))
            if j==3:
                assert val('work')==expected
                assert val('survivors')=='2 of 4 profiles'
                for z in ['0','1']:
                    p.select_option('#silent',z)
                    assert val('survivors')=='1 of 4 profiles'
            if j!=3 and act=='p': assert val('left')=='1'
            p.click('#undo')
            assert val('logged')=='8'
    p.click('#reset')
    p.set_input_files('#file',path)
    p.wait_for_function("document.getElementById('msg').textContent.includes('matches')")
    data=json.loads(path.read_text())
    assert len(data['results']['work'])==2
    data['results']['left']=42
    path.write_text(json.dumps(data))
    p.set_input_files('#file',path)
    p.wait_for_function("document.getElementById('msg').textContent.includes('mismatch')")
    assert val('logged')=='8'
    p.click('#p3');p.click('#f3')
    assert val('work')=='Inconsistent log' and val('survivors')=='0 of 4 profiles'
    for a,b in itertools.product(range(4),repeat=2):
        p.evaluate("([a,b])=>{$('a').value=a;$('b').value=b;trials=[];render()}",[a,b])
        assert int(val('fixed'))==4*(a+b+1)
        assert int(val('adaptive'))==int(val('left'))==4*(b+1)+a
    p.click('[data-panel=room]')
    for x in range(3):
        p.click(f'[data-swap="{x}"]')
        assert [val(k) for k in ['baseCount','heardCount','gain','loss']]==['2','2',str(x),str(x)]
    counts=p.evaluate("""()=>Array.from({length:256},(_,i)=>{
       votes=[i>>4,i&15];hall();return ['baseCount','heardCount','gain','loss'].map(k=>+$(
          k).textContent)
    })""")
    for i,row in enumerate(counts):
        x,y=i>>4,i&15
        assert row==[k.bit_count() for k in (x,y,y&~x,x&~y)]
    for w in [320,375,768,920,1120]:
        p.set_viewport_size({'width':w,'height':900})
        for which in ['notes','room','shop']:
            p.click('[data-panel='+which+']')
            assert p.evaluate('document.documentElement.scrollWidth<=innerWidth'),(w,which)
    p.click('footer a')
    assert p.url==(here.parent/'index.html').as_uri()
    p.click('a[href="the-pitch-and-the-weld/index.html"]')
    assert val('logged')=='8'
    assert not errors,errors
    browser.close()
    print('Gallery round trip, 6 receipts, missing vote, workbench, nine-trial branches, 16 budget pairs, receipt replay and rejection, 256 paired votes and 5 screen widths passed.')
