// Optional local browser replay. Usage: node browser.cjs [--pictures]
const assert = require('node:assert/strict');
const fs = require('node:fs'), path = require('node:path');
const {pathToFileURL} = require('node:url');
const {chromium} = require('playwright');
const file = name => path.join(__dirname,name);
const rows = JSON.parse(fs.readFileSync(file('cases.json'),'utf8'));
const counts = rows[16];
const names = s => Array.from('ABCD').filter((_,i) => s & (1<<i)).join('');
const pairs = [3,5,9,6,10,12];
const words = {1:'One point',2:'A 5-dimensional simplex',3:'An octahedron',4:'One point'};
const bits = n => Math.ceil(Math.log2(n));
(async()=>{
 const browser=await chromium.launch({channel:process.env.CHROME_CHANNEL || "chrome",headless:true});
 try {
   const page=await browser.newPage({offline:true,viewport:{width:1190,height:860}});
   const errors=[], net=[];
   page.on('pageerror',e=>errors.push(e.message));
   page.on('request',q=>{if(!/^(file|data):/.test(q.url()))net.push(q.url())});
   page.setDefaultTimeout(4500);
   await page.goto(pathToFileURL(file("index.html")).href);
   const get=k=>page.locator('#'+k).textContent();
   assert.deepEqual(JSON.parse(await get('cases')),rows);
   async function picture(name) {
     if(process.argv.includes('--pictures') && !fs.existsSync(file(name+'.png')))
       await page.screenshot({path:file(name+'.png'),fullPage:true});
   }
   await picture('octahedron');
   for(let r=1;r<=4;++r) {
     await page.locator('#choices button').nth(r-1).click();
     assert.equal(await get('kind'),words[r]);
     const groups=Array.from({length:16},(_,i)=>i).filter(y=>names(y).length===r)
       .sort((a,b)=>names(a).localeCompare(names(b)));
     assert.deepEqual((await page.locator('#table thead th').allTextContents()).slice(1), groups.map(names));
     for(const s of pairs) {
       await page.locator('[data-pair="'+s+'"]').click();
       const dist=groups.filter(y=>rows[s][4+y]!==rows[3][4+y]).length;
       assert.ok((await get('compare')).endsWith('Distance '+(dist===2?'√2':Math.sqrt(dist))));
       assert.deepEqual(await page.locator('#table .sel td').allTextContents(),
         groups.map(y=>rows[s][4+y]?'✓':'–'));
       assert.equal(await page.locator('#outcome').getAttribute('data-mask'),String(s));
     }
   }
   for(const pair of pairs){
     await page.locator('[data-pair="'+pair+'"]').click();
     const results=await page.evaluate(()=>{
       const inputs=document.querySelectorAll('#batch select');
       return Array.from({length:81},(_,i)=>{
         inputs.forEach((el,j)=>el.value=String(Math.floor(i/3**j)%3));
         inputs[0].dispatchEvent(new Event('change',{bubbles:true}));
         return Number(document.getElementById('outcome').dataset.mask);
       });
     });
     assert.deepEqual(results,rows[pair].slice(20));
   }
   await page.locator('#example').click();
   assert.equal(await page.locator('#outcome').getAttribute('data-mask'),'4');
   for(let k=1;k<=17;++k) {
     await page.locator('.bar').nth(k-1).click();
     const sum=a=>a.reduce((s,v)=>s+v,0);
     const expected=[counts[k],sum(counts.slice(1,k+1)),sum(counts.slice(k)),131071];
     const shown=await page.locator('#rates tr').evaluateAll(rs=>rs.map(r=>
       [1,2].map(i=>Number(r.cells[i].textContent.replaceAll(',','')))));
     assert.deepEqual(shown,expected.map(n=>[n,bits(n)]));
   }
   await page.getByRole('slider').fill("8");
   assert.ok((await get('why')).includes('65,535'));
   await page.locator('[data-pair="5"]').click();
   await page.locator('#choices button').nth(1).click();
   for(const width of [320,375,390,640,860,861,1190]){
     await page.setViewportSize({width,height:805});
     assert.equal(await page.evaluate(()=>document.documentElement.scrollWidth),width);
     if(width===390)await picture('phone');
   }
   assert.deepEqual(errors,[]);assert.deepEqual(net,[]);
   console.log('Offline Chrome passed. Every embedded Lean row matched cases.json.');
   console.log('24 row/size comparisons, 486 mixed batches, swap, 17 prices in four regimes and slider.');
   console.log('No page errors or external requests. Widths from 320 through 1190 checked at 7 sizes.');
 } finally {await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1});
