// Local browser regression, no server. Optional --pictures writes new images only.
const assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path');
const {pathToFileURL}=require('node:url'),{chromium}=require('playwright');
(async()=>{
 const b=await chromium.launch({channel:'chrome',headless:true});
 try {
   const page=await b.newPage({offline:true,viewport:{width:1120,height:940}});
   page.setDefaultTimeout(4000);
   const errors=[];
   page.on('pageerror',e=>errors.push(e.message));
   page.on('request',r=>{if(!r.url().startsWith('file:'))errors.push(r.url())});
   await page.goto(pathToFileURL(path.join(__dirname,'index.html')).href);
   const results=await page.evaluate(()=>{
     let total=0,checks=0,maxError=0;const seen=new Set();
     const match=(u,v)=>{
        let d=Math.abs(u-v); maxError=Math.max(d,maxError);
        if(d>1e-9)throw Error('Difference '+d);
     };
     table(1).forEach(v=>match(Math.hypot(...v)**2,L));
     for(let i=0;i<=100;i++)for(let m=0;m<128;m++){
        const p=vertices(m,i/100);
        const q=arrows.reduce((a,x,j)=>(m>>j&1)?plus(a,x):a,[0,0,0]);
        p.forEach((x,j)=>match(x,q[j]));checks++;
     }
     for(const shape of Object.keys(seven.solids)){
        const s=seven.solids[shape],points=s.masks.map(m=>vertices(m,1));
        const lengths=s.edges.map(([i,j])=>Math.hypot(...minus(vertices(i,1),vertices(j,1))));
        lengths.forEach(x=>match(x,lengths[0]));
        for(const x of points.reduce(plus))match(x/points.length,1);
        for(const m of s.masks){
          if(m<=0||m>=128)throw Error('Invalid mask');
          seen.add(key(m));total++;
        }
     }
     return {checks,total,groups:seen.size,maxError};
   });
   assert.equal(results.total,50);assert.equal(results.groups,38);
   console.log('Computed counts and maximum display error',results);
   for(const width of [1120,390,320,874]){
     await page.setViewportSize({width,height:940});
     for(const name of ['icosahedron','dodecahedron','cube','tetrahedron','octahedron']){
        await page.click('[data-key="'+name+'"]');
        await page.locator('#gain').press('Home');
        assert.match(await page.locator('#meter').innerText(),/A pair/);
        await page.click('#gold');
        assert.match(await page.locator('#meter').innerText(),/Nine equal/);
        if(width===1120)for(const v of await page.locator('#pattern option').evaluateAll(xs=>xs.map(x=>x.value))){
           await page.selectOption('#pattern',v);
           assert.equal((await page.locator('.seat.no b').allTextContents()).join(' '),await page.locator('#pattern option:checked').innerText());
        }
        await page.locator('#all').check();
        assert.equal(await page.evaluate(()=>document.documentElement.scrollWidth<=innerWidth),true);
        await page.locator('#all').uncheck();
     }
     await page.selectOption('#pattern','64');
     const dest=path.join(__dirname,'center-'+width+'.png');
     if([390,1120].includes(width)&&process.argv.includes('--pictures')&&!fs.existsSync(dest))await page.screenshot({path:dest,fullPage:true});
     await page.click('[data-key="tetrahedron"]');await page.selectOption('#pattern','26');
     for(const name of ['cube','dodecahedron']){
        await page.click('[data-key="'+name+'"]');
        assert.equal(await page.locator('#pattern option:checked').innerText(),'B D E');
     }
     console.log(width,'px passed');
   }
   assert.deepEqual(errors,[]);console.log('Offline. No errors or external requests.');
 } finally {await b.close()}
})().catch(e=>{console.error(e);process.exitCode=1})
