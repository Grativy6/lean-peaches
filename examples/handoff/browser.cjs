// Optional source argument points to an extracted copy of the exercise.
const {chromium}=require("playwright"), assert=require("node:assert/strict"), path=require("node:path");
const {pathToFileURL}=require("node:url");
const source=process.argv[2]||path.resolve(__dirname,'index.html');
(async()=>{
const b=await chromium.launch({channel:"chrome",headless:true});
try{
const p=await b.newPage({offline:true});const errors=[];
p.on('pageerror',e=>errors.push(String(e)));p.on('request',r=>{if(!r.url().startsWith('file:'))errors.push(r.url())});
await p.goto(pathToFileURL(source).href);
const val=async id=>p.locator('#'+id).textContent();
const box=p.locator('#readings input');
const checked=async()=>p.locator('#readings .hit input').getAttribute('aria-label');
assert.match(await checked(),/^AD /);assert.equal(await val('r'),'-17');assert.equal(await val('s'),'-85');
for(const width of [1120,840,760,390,320]){
 await p.setViewportSize({width,height:810});assert(await p.evaluate(()=>document.documentElement.scrollWidth<=innerWidth));
 if(process.env.SNAPSHOT==='1'&&[1120,390].includes(width))await p.screenshot({path:path.join(__dirname,'view-'+width+'.png'),fullPage:true});
}
await p.setViewportSize({width:1120,height:810});
const read=async()=>box.evaluateAll(els=>els.map(e=>Number(e.value)));
const click=key=>p.locator('[data-k="'+key+'"]').click();
await click('left');assert.match(await checked(),/^AD /);const x=await read();
await click('right');assert.match(await checked(),/^P /);assert.deepEqual(x.slice(0,7),(await read()).slice(0,7));
await p.locator('#apply').click();assert.equal((await read())[6],6);
await click('check');assert.match(await checked(),/^P /);await click('check');assert.match(await checked(),/^Q /);
await click('surprise');await p.locator('#apply').click();
const orig=[4,9,26,13,18,29,33,597];
assert.deepEqual(await read(),orig);
for(let i=0;i<8;i++)for(const a of [0,orig[i]+17,orig[i]-1]){
 await box.nth(i).fill(String(a));assert.equal(await box.nth(i).getAttribute('aria-label'),await checked());
 await p.locator('#apply').click();assert.deepEqual(await read(),orig);
 assert.equal(await val('r'),'0');assert.equal(await val('s'),'0');
}
await box.nth(0).fill('');assert(await p.locator('#apply').isDisabled());
await p.locator('#reset').click();
await box.nth(6).fill('34');await box.nth(7).fill('599');assert(await p.locator('#apply').isDisabled());
assert.match(await val('decision'),/No single/);
assert.deepEqual(errors,[]);
console.log('Offline exercise passed at widths 320/390/760/840/1120. Verified 24 single changes including both checks, clean packets, two competing explanations, blank and incompatible inputs.');
}finally{await b.close()}
})().catch(e=>{console.error(e);process.exitCode=1});
