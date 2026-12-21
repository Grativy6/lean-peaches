const assert=require('node:assert/strict'),path=require('node:path'),fs=require('node:fs');
const {chromium}=require('playwright'),{pathToFileURL}=require('node:url');
(async()=>{
 const browser=await chromium.launch({channel:process.env.BROWSER_CHANNEL||'chrome',headless:true});
 try{
 const page=await browser.newPage({viewport:{width:1170,height:980}}),errors=[];
 page.on('pageerror',e=>errors.push(e.message));page.on('request',r=>{if(!r.url().startsWith('file:'))errors.push(r.url())});
 const shot=async name=>{
   let f=path.join(__dirname,name+'.png');
   if(process.argv.includes('--pictures')&&!fs.existsSync(f))await page.screenshot({path:f,fullPage:true});
 };
 page.setDefaultTimeout(3500);
 await page.goto(pathToFileURL(path.join(__dirname,'index.html')).href);
 assert.deepEqual(errors,[]);
 const witness=JSON.parse(fs.readFileSync(path.join(__dirname,'witness.json'),'utf8'));
 const rows=fs.readFileSync(path.join(__dirname,'ranges.log'),'utf8').trim().split(/\r?\n/).map(s=>s.split(' ').slice(0,8).map(Number));
 assert.deepEqual(await page.evaluate(()=>data),witness);
 assert.deepEqual(await page.evaluate(()=>cases.map(v=>v.slice(0,8))),rows);
 const tests=await page.evaluate(()=>{
    const close=(x,y)=>{if(Math.abs(x-y)>1e-10)throw Error('Mismatch '+x+' '+y)};
    let checks=0;
    for(let i=0;i<=72;i++){
       const a=i*pi/36,v=arrows(a);
       close(v.length,12);close(len(plus(...planes(a))),0);
       for(let x of v)close(len(x),Math.sqrt((5+Math.sqrt(5))/2));
       close(len(plus(...v.slice(6))),0);
       for(let s of solids){
          s.groups.forEach((g,j)=>g.forEach(id=>{
             close(len(diff(s.points[j],position(id,a))),0);
             if(s.i===0)close(len(plus(s.points[j],position(4095-id,a))),0);
             checks++;
          }));
          for(let [x,y]of s.edges)close(len(diff(s.points[x],s.points[y])),2);
       }
    }
    return checks;
 });
 console.log('Certificate and 32 search rows match. Checked',tests,'groups over 73 rotations, equal arrows, all 90 edges and the mirrored tetrahedron.');
 async function click(id){await page.locator('#'+id).click()}
 const check=async()=>assert.equal(await page.evaluate(()=>document.documentElement.scrollWidth<=innerWidth&&node.toDataURL().length>8000),true);
 for(let w of [1170,910,768,390,320]){
    await page.setViewportSize({width:w,height:960});
    await page.reload();
    if(w===1170)await shot('twelve');
    if(w===390)await shot('phone');
    await click('path');
    if(w===1170)await shot('five');
    await click('path');await click('all');
    for(let j=0;j<5;j++){
        await click('n'+j);
        await check();
        await click('face');
        await page.evaluate(()=>{
            const s=solids[selected],d=diff(s.points[s.edges[0][0]],s.points[s.edges[0][1]]);
            if(Math.abs(dot(d,up))+Math.abs(dot(d,front))>1e-10)throw Error('Edge foreshortened')
        });
        if(w===1170){
           for(let j=0;j<await page.locator('#corner option').count();j++){
              await page.selectOption('#corner',String(j));
              assert.equal(await page.evaluate(()=>idx),j);
           }
        }
        if(j===2||j===4){await click('again');assert.equal(await page.evaluate(()=>readMask()>>6),63);await click('six')}
    }
    await click('n0');await click('home');
    const shifts=new Set([await page.evaluate(()=>readMask()>>6)]);
    for(const i of [7,9,6,10,7,8,6]){
        await click('a'+i);
        const m=await page.evaluate(()=>readMask()>>6);shifts.add(m);
    }
    assert.equal(shifts.size,8);
    await click('play');await page.waitForFunction(()=>play&&spin>209);await click('play');
    const canvas=page.locator('#draw');await canvas.scrollIntoViewIfNeeded();let c=await canvas.boundingBox();
    let x=c.x+c.width/2,y=c.y+c.height/2;
    const before=await page.evaluate(()=>right);
    await page.mouse.move(x,y);await page.mouse.down();await page.mouse.move(x+38,y+23);await page.mouse.up();
    assert.notDeepEqual(await page.evaluate(()=>right),before);
    await page.locator('summary').click();await click('row14');await check();assert((await page.locator('#rowtag').innerText()).includes('15'));
    console.log(w,'px. Five solids, ruler, all eight shifts, spin, drag, search panel and width passed.');
 }
 assert.deepEqual(errors,[]);console.log('Offline, no page errors.');
 } finally{await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1})
