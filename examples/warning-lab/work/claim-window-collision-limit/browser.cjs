'use strict'
const assert=require('node:assert/strict')
const path=require('node:path')
const {pathToFileURL}=require('node:url')
const {chromium}=require('playwright')
;(async()=>{
 const browser=await chromium.launch({channel:'chrome',headless:true})
 try{
  const dir=process.argv[3],p=await browser.newPage({offline:true,viewport:{width:1140,height:955}})
  const errors=[]
  p.on('pageerror',err=>errors.push(String(err)))
  p.on('request',r=>{if(!r.url().startsWith('file:'))errors.push(r.url())})
  await p.goto(pathToFileURL(path.resolve(process.argv[2]||'index.html')).href)
  const text=s=>p.locator(s).textContent()
  const shot=async name=>{if(dir)await p.screenshot({path:path.join(dir,'final-'+name+'.png'),fullPage:true})}
  const fit=async()=>assert.equal(await p.evaluate(()=>document.documentElement.scrollWidth>innerWidth),false)
  await fit()
  const tap=async id=>p.locator(id).click({timeout:3500})
  const contents=async sel=>p.locator(sel).allTextContents()
  const w=async (width,height=880)=>{await p.setViewportSize({width,height});await fit()}
  const main=path.resolve(process.argv[2]||'index.html')
  const local=async f=>p.goto(pathToFileURL(path.resolve(path.dirname(main),f)).href)
  assert.equal(await text('#possible'),'0–100')
  await tap('#ask');assert.equal(await text('#possible'),'0–63')
  await tap('#back');assert.equal(await text('#possible'),'0–100')
  await tap('#finish');assert.equal(await text('#possible'),'Only 60')
  assert.match(await text('#kept'),/59 and 60/)
  assert.equal(await p.locator('.keep').count(),2)
  await tap('#again');await tap('#again')
  assert.deepEqual(await contents('#manualStats h2'),['2','1','43–100','57'])
  await tap('#edge');assert.deepEqual(await contents('#manualStats h2'),['2','2','60','0'])
  await shot('sixty')
  await tap('#slow');assert.deepEqual(await contents('#manualStats h2'),['100','100','60','0'])
  await tap('#clear')
  await tap('#hide');assert.equal(await text('#secret'),'?')
  await tap('#witness summary');assert.match(await text('#proof'),/reveal/)
  await tap('#finish');assert.match(await text('#proof'),/modulo 23/)
  await tap('#hide');await tap('#s60')
  await tap('[data-r="6"]');assert.match(await text('#planNote'),/96/)
  await p.selectOption('#round','2');await tap('#finish')
  assert.equal(await text('#possible'),'Only 60');assert.equal(await text('#spent'),'19 / 19')
  console.log('PASS round, undo, reveal, schedule controls, two versus seven, 100 strict gains and repeated draw 42.')
  const runs=await p.evaluate(()=>{
    let cases=0;
    for(let r=1;r<=7;r++){
      changeSchedule(r);
      let peak=0;
      for(let t=0;t<=100;t++){
        choose(t);let live=Array.from({length:101},(_,i)=>i),tot=0,draws=[];
        while(step()){
          const z=history.at(-1);
          if(z.ds.length>plan.b[z.i]||z.ds.some(d=>d<0||d>=100))throw Error('illegal');
          draws.push(...z.ds);
          live=live.filter(n=>z.ds.every((d,i)=>(d<n)===z.answers[i]));
          if(live.length!==z.high-z.low+1||live[0]!==z.low||live.at(-1)!==z.high)throw Error('incorrect band');
          tot+=z.ds.length;
        }
        draw();
        if(tot>plan.t||live.length!==1||live[0]!==t||$('possible').textContent!=='Only '+t)throw Error('not solved');
        const edge=[t-1,t].filter(x=>x>=0&&x<100)
        if(!edge.every(d=>draws.includes(d))||!$('kept').textContent.includes(edge.join(' and ')))throw Error('receipt');
        for(const d of edge)if(!draws.filter(x=>x!==d).every(x=>(x<d)===(x<d+1)))throw Error('neighbour');
        if(!$('proof').textContent.includes(data.rows[t].n))throw Error('row missing');
        $('slow').click();
        if(notebook.length!==100||!notebook.every(q=>q.gain===1))throw Error('slow mode');
        peak=Math.max(peak,tot);cases++
      }
      if(peak!==plan.t)throw Error('optimum');
    }
    return cases
  })
  assert.equal(runs,707)
  console.log('PASS all 707 browser searches. Every reply, interval, final edge certificate, slow path and worst-case count checked.')
  await tap('[data-view="row"]');await tap('#wrong');assert.equal(await text('#val'),'1')
  assert.equal(await text('#depth'),'0');assert.equal(await p.locator('.kept').count(),0)
  await tap('#long');assert.deepEqual(await contents('#levels h2'),['[1, 9]','[43, 52]','[43]','None'])
  await shot('digits');await tap('#tieGame');assert.equal(await text('#secret'),'2')
  await tap('#s60');await tap('#finish');await w(390);await shot('mobile');await w(320);await w(768)
  await tap('[data-view="row"]');await w(320);await w(390);await w(1140)
  console.log('PASS two readings, exponent 91 guard, 72761 control, 320 390 768 1140 layout.')
  if(require('node:fs').existsSync(path.join(path.dirname(main),'draw','index.html'))){
    await local('draw/index.html');await tap('#forty');assert.match(await text('#last'),/miss/)
    await tap('#seventy');assert.match(await text('#last'),/reveals/)
    await tap('#edge');assert.equal(await text('#range'),'Only 60 fits.')
    await tap('#except');assert.match(await text('#unknown'),/70 and 71/)
    await tap('#all');assert.match(await text('#unknown'),/separated/)
    await w(390);await w(1140)
    console.log('PASS Workshop 47, probes 42, 70, 59+60, all except 70, all.')
  }
  if(require('node:fs').existsSync(path.join(path.dirname(main),'bench','Can-You-Break-It.html'))){
    await local('bench/Can-You-Break-It.html')
    await tap('[data-n="49"]')
    const take=async()=>{
      const got=p.waitForEvent('download',{timeout:4000})
      await tap('#save')
      const file=await got
      const s=require('node:fs').readFileSync(await file.path(),'utf8')
      await file.delete()
      return s
    }
    const blank=await take()
    assert.match(blank,/IDK\nAny required test tried\? No/)
    for(const i of [2,3,5])await tap('[data-d="'+i+'"]')
    const worked=await take()
    assert.match(worked,/IDK\nAny required test tried\? Yes/)
    assert.match(worked,/still open · 7/)
    await tap('[data-d="7"]');assert.equal(await text('#cuts'),'1')
    await tap('#undo');assert.equal(await take(),worked)
    await tap('[data-screen="idk"]');await tap('#test235')
    assert.deepEqual(await contents('.verdict'),['no','idk'])
    await tap('#test7');assert.deepEqual(await contents('.verdict'),['no','yes'])
    await tap('[data-screen="fake"]');await tap('#jump');await tap('[data-v="no"]');assert.match(await text('#challengeResult'),/You got it/)
    await tap('[data-screen="tight"]');await p.selectOption('#band','7')
    await p.getByRole('button',{name:'240',exact:true}).click({timeout:3000})
    assert.equal(await text('#routeNum'),'Route 1 of 202')
    const seen=await p.evaluate(()=>{
      const paths=new Set()
      for(let i=0;i<202;i++){
        const s=document.querySelector('#route').textContent
        if(document.querySelectorAll('#route div').length!==6)throw Error('bad route')
        paths.add(s);document.querySelector('#next').click()
      }
      return paths.size
    })
    assert.equal(seen,202)
    await w(390)
    console.log('PASS Workshop 48, blank vs tried records, retry 7, undo, 47 vs 49, counterfeit jump, 202 distinct complete routes for 240.')
  }
  assert.deepEqual(errors,[])
 } finally {await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1})
