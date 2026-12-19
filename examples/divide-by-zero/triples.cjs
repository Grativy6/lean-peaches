// Validate both arrangements using the same actual recorded Lean reports.
// The clipboard is replaced before the page loads.
const assert=require('node:assert/strict');
const {chromium}=require('playwright');
const {pathToFileURL}=require('node:url');
const path=require('node:path');
const fs=require('node:fs');
const url=pathToFileURL(path.resolve(process.argv[2]||path.join(__dirname,'triples.html'))).href;
const bin=i=>i.toString(2).padStart(3,'0');
const list=Array.from({length:512},(_,i)=>i);
const entries=list.map(n=>[n>>6,n>>3&7,n&7]);
const mask=i=>entries[i].reduce((a,b)=>a|b);
const count=on=>entries.filter(([x,y,z])=>
  (!(on&1)||(x|y|z)===7)&&(!(on&2)||new Set([x,y,z]).size===3)&&(!(on&4)||(x<=y&&y<=z))).length;
const expected=list.slice(0,8).map(count);
assert.deepEqual(expected,[512,343,336,264,120,71,56,44]);
const graph=full=>{
  const kept=list.filter(i=>!full||mask(i)===7);
  const degree=kept.map(i=>kept.filter(j=>i!==j&&((i^j)&((i^j)-1))===0).length);
  return degree.reduce((a,b)=>a+b)/2;
};
assert.equal(graph(false),2304);assert.equal(graph(true),1323);
async function run(){
  const b=await chromium.launch({channel:'chrome',headless:true});
  const errors=[];
  try{
    const p=await b.newPage({offline:true,reducedMotion:'reduce'});
    p.on('request',r=>{if(!r.url().startsWith('file:'))errors.push(r.url())});
    p.on('pageerror',e=>errors.push(e.message));
    await p.addInitScript(()=>Object.defineProperty(navigator,'clipboard',{value:{
      writeText:async s=>{if(window.deny)throw Error('mock');window.copied=s}
    }}));
    const text=id=>p.locator('#'+id).textContent();
    const press=id=>p.locator('#'+id).click();
    p.setDefaultTimeout(4300);
    for(const width of [320,390,768,821,960,1280]){
      await p.setViewportSize({width,height:950});
      await p.goto(url);
      await press('reset');
      assert.equal(await text('address'),'Triple 42');
      for(let state=0;state<8;state++){
        for(const [bit,key] of ['full','distinct','sort'].entries()){
          await p.locator('#'+key).setChecked(!!(state&(1<<bit)));
        }
        assert.equal(parseInt(await text('total')),expected[state]);
        for(const key of ['byProof','byAxis']){
          const before=await text('proof');
          await press(key);
          assert.equal(await text('proof'),before);
          assert(await p.evaluate(()=>document.documentElement.scrollWidth<=innerWidth));
        }
      }
      await press('reset');
      if(width<=820)await p.locator('.phone button').nth(1).click();
      const board=p.locator(width<=820?'.cube.active':'.cube:first-child');
      assert(await board.locator('.v[data-value="0"]').isDisabled());
      await board.locator('.v[data-value="7"]').click();
      assert.equal(await text('report'),'Report 111');
      await press('reset');
      await press('copy');
      const copy=await p.evaluate(()=>window.copied);
      assert(copy.includes('theorem compare_000_101_010'));
      if(process.env.COPY_DIR)fs.writeFileSync(path.join(process.env.COPY_DIR,'Copied.lean'),copy);
      console.log(width,'px. Eight filter counts, both views, corner selection, copy and page width passed.');
    }
    await press('full');
    const ok=await p.evaluate(()=>{
      const id=s=>document.getElementById(s);
      const sets=[...document.querySelectorAll('.cube')];
      let count=0;
      for(let n=0;n<512;n++){
        id('byProof').click();
        const abc=[n>>6,(n>>3)&7,n&7];
        abc.forEach((x,j)=>sets[j].querySelector('[data-value="'+x+'"]').click());
        const label='Triple '+n;
        if(id('address').textContent!==label)throw Error('address '+n);
        const code=id('proof').textContent;
        id('byAxis').click();
        if(id('proof').textContent!==code)throw Error('transposition '+n);
        const selected=sets.map(s=>s.querySelector('.v[aria-pressed=true]').textContent);
        const rows=abc.map(v=>v.toString(2).padStart(3,'0'));
        if(selected.some((s,k)=>s!==rows.map(x=>x[k]).join('')))throw Error('column '+n);
        if(id('report').textContent!=='Report '+(abc[0]|abc[1]|abc[2]).toString(2).padStart(3,'0'))throw Error('union '+n);
        if(!code.includes('compare_'+rows.join('_')))throw Error('comparison '+n);
        count++;
      }
      return count;
    });
    assert.equal(ok,512);
    await p.evaluate(()=>window.deny=true);
    await press('copy');
    assert((await p.locator('#manual').inputValue()).includes('compare_111_111_111'));
    assert.deepEqual(errors,[]);
    console.log('All 512 transpositions, 2304 edges, 1323 full-report edges and the fallback passed offline.');
  }finally{await b.close()}
}
run().catch(e=>{console.error(e);process.exitCode=1});
